束縛の名前だけが違うプログラムは、同じ結果になる(LangSpec §18.1)。

rename.py は、決まった乱数の種からプログラムを作り、束縛の名前を割り当て直す。
割り当てでは、内側の名前が外側の名前を隠す形、標準環境の名前を隠す形、後ろで宣言する名前と同じ綴りを使う形を許す。
そのうえで、どの出現も元と同じ束縛を指すことを、名前の探索の規則(§15.1、§15.4)で確かめる。
束縛には、値、関数、再帰関数、with、無名関数、末尾ブロック、節の引数、パターンの変数、型パラメータ、リージョン変数がある。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > rename.py <<'PY'
  > # 束縛の名前だけが違うプログラムの組を作る。
  > #   rename.py SEED N K [old]   N 個の例を持つプログラムを K 本、ren0.kel から書く
  > # 1 本目は、どの束縛の名前も異なる。2 本目からは、少ない綴りを使い回す。
  > # 使い回せるのは、LangSpec の探索の規則(§15.1、§15.4)で、どの出現も同じ束縛を指すときだけである。
  > # old を付けると、宣言より前にある参照を調べない。§18.1 の 2 つ目の条件が要ることを確かめるときに使う。
  > # 同じ SEED と N からは、いつも同じプログラムができる(乱数は自前の線形合同法)。
  > import sys
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  > 
  > class Clash(Exception): pass
  > class B:
  >     # 束縛 1 個。sort は v(値)か t(型パラメータ)、sig は完全なシグネチャを持つか
  >     all = []
  >     def __init__(self, sort='v', sig=False, region=False):
  >         self.sort, self.sig, self.region = sort, sig, region
  >         self.name = ('h' if region else 'T' if sort == 't' else 'z') + str(len(B.all))
  >         B.all.append(self)
  > 
  > STD = {'v': {'show', 'echoln', 'id', 'map', 'filter', 'head'}, 't': {'Int32', 'String', 'Option', 'Ref', 'Heap', 'Console', 'Ask', 'Sz'}}
  > POOL = {'v': ['a', 'b', 'x', 'f', 'show', 'id', 'head'], 't': ['A', 'T', 'e', 'Option', 'Console']}
  > 
  > # 見える束縛。local は内側から順に並べる。top はトップレベル、mod はモジュールの、宣言の済んだものと後ろのもの
  > class Env:
  >     def __init__(self, local, top, later, mod=None, modlater=()):
  >         self.local, self.top, self.later, self.mod, self.modlater = local, top, later, mod, modlater
  >     def add(self, *bs):
  >         return Env(list(bs) + self.local, self.top, self.later, self.mod, self.modlater)
  > 
  > def outside(name, env):
  >     for b in reversed(env.top):
  >         if b.name == name: return b
  >     if name in STD['v']: return name
  >     for b in env.later:
  >         if b.name == name and b.sig: return b
  >     return None
  > 
  > def find(name, sort, env):
  >     for b in env.local:
  >         if b.sort == sort and b.name == name: return b
  >     if sort == 't': return name if name in STD['t'] else None
  >     if env.mod is not None:
  >         for b in reversed(env.mod):
  >             if b.name == name: return b
  >         o = outside(name, env)
  >         if isinstance(o, B) and any(b.name == name for b in env.modlater): raise Clash
  >         if o is not None: return o
  >         for b in env.modlater:
  >             if b.name == name and b.sig: return b
  >         return None
  >     return outside(name, env)
  > 
  > def use(b, env):
  >     # 束縛 b(標準環境の名前なら文字列)を、この位置で指せることを確かめて、綴りを返す
  >     name = b.name if isinstance(b, B) else b
  >     sort = b.sort if isinstance(b, B) else 't' if b in STD['t'] else 'v'
  >     got = find(name, sort, env)
  >     # 出現が、その名前を取った束縛のスコープの外(宣言より前)にある
  >     early = isinstance(got, B) and (got in env.later or got in env.modlater)
  >     if got is not b and not (OLD and early): raise Clash
  >     return name
  > 
  > def distinct(bs):
  >     if len({b.name for b in bs}) < len(bs): raise Clash
  > 
  > # ---- 式。どれも Int32 の値を持つ。式は、Env を受け取って綴りを返す関数で表す ----
  > def lit(n): return lambda env: str(n)
  > def var(b): return lambda env: use(b, env)
  > 
  > def expr(r, ints, d):
  >     # ints は、Int32 の変数の束縛である
  >     if d == 0 or r.below(6) == 0:
  >         return var(r.pick(ints)) if ints and r.below(4) else lit(r.below(9))
  >     return r.pick([arith, arith, block, local_fn, local_rec, with_, lam, trailing, tuple_, record_, ctor_, handler, region, cond])(r, ints, d - 1)
  > 
  > def arith(r, ints, d):
  >     x, y, o = expr(r, ints, d), expr(r, ints, d), r.pick('+*-')
  >     return lambda env: f'({x(env)} {o} {y(env)})'
  > def cond(r, ints, d):
  >     c, x, y = expr(r, ints, d), expr(r, ints, d), expr(r, ints, d)
  >     return lambda env: f'(if {c(env)} < 5 then {x(env)} else {y(env)})'
  > def block(r, ints, d):
  >     x, e1, e2 = B(), expr(r, ints, d), None
  >     y = B()
  >     e2 = expr(r, ints + [x], d); e3 = expr(r, ints + [x, y], d)
  >     def out(env):
  >         s1 = e1(env); env = env.add(x); s2 = e2(env); env = env.add(y)
  >         return f'{{ let {x.name} = {s1}; let {y.name}: Int32 = {s2}; {e3(env)} }}'
  >     return out
  > def local_fn(r, ints, d):
  >     f, x, t = B(), B(), B('t')
  >     b, a, k = expr(r, ints + [x], d), expr(r, ints, d), expr(r, ints, d)
  >     g, y, z = B(), B(), B()
  >     def out(env):
  >         i = env.add(x); s = b(i)
  >         j = env.add(f)
  >         inner = j.add(t); distinct([y, z]); p = inner.add(y, z)
  >         ty = use(t, inner)
  >         s2 = f'let {g.name}[{t.name}]({y.name}: {ty}, {z.name}: ({ty}) => Int32 @ {{}}): Int32 @ {{}} = {use(z, p)}({use(y, p)})'
  >         q = j.add(g)
  >         return f'{{ let {f.name}({x.name}: Int32) = {s}; {s2}; {use(f, q)}({a(q)}) + {use(g, q)}({k(q)}, {use(f, q)}) }}'
  >     return out
  > def local_rec(r, ints, d):
  >     f, g, n, m = B(), B(), B(), B()
  >     b, c = expr(r, ints + [n], d), expr(r, ints + [m], d)
  >     def out(env):
  >         distinct([f, g]); e = env.add(f, g); i, j = e.add(n), e.add(m)
  >         return (f'{{ let rec {f.name}({n.name}: Int32): Int32 @ {{}} = if {use(n, i)} <= 0 then 1 else {b(i)} + {use(g, i)}({use(n, i)} - 1)'
  >                 f' and {g.name}({m.name}: Int32): Int32 @ {{}} = if {use(m, j)} <= 0 then 2 else {c(j)} + {use(f, j)}({use(m, j)} - 2); {use(f, e)}(3) }}')
  >     return out
  > def with_(r, ints, d):
  >     x, a, b = B(), expr(r, ints, d), None
  >     b = expr(r, ints + [x], d)
  >     return lambda env: f'{{ with {x.name} = {use(TOP["give"], env)}({a(env)}); {b(env.add(x))} }}'
  > def lam(r, ints, d):
  >     x, y = B(), B()
  >     a, b = expr(r, ints, d), expr(r, ints + [x, y], d)
  >     def out(env):
  >         distinct([x, y])
  >         return f'{use(TOP["two"], env)}({a(env)}, fn({x.name}, {y.name}) => {b(env.add(x, y))})'
  >     return out
  > def trailing(r, ints, d):
  >     x = B()
  >     a, b = expr(r, ints, d), expr(r, ints + [x], d)
  >     return lambda env: f'{use(TOP["give"], env)}({a(env)}) {{ {x.name} => {b(env.add(x))} }}'
  > def tuple_(r, ints, d):
  >     x, y, z = B(), B(), B()
  >     a, b, c, e = expr(r, ints, d), expr(r, ints, d), expr(r, ints + [x, y], d), expr(r, ints + [z], d)
  >     def out(env):
  >         distinct([x, y]); i = env.add(x, y)
  >         return f'(({a(env)}, {b(env)}) match {{ case ({x.name}, {y.name}) if {use(x, i)} < 7 => {c(i)} case ({z.name}, _) => {e(env.add(z))} }})'
  >     return out
  > def record_(r, ints, d):
  >     x, y, z = B(), B(), B()
  >     a, b, c = expr(r, ints, d), expr(r, ints, d), expr(r, ints + [x, y], d)
  >     def out(env):
  >         distinct([x, y, z]); i = env.add(x, y, z)
  >         # ラベルと変数の綴りが同じになったら、省略記法で書く
  >         f = lambda l, v: l if v == l else f'{l} = {v}'
  >         p = f'{{{f("a", x.name)}, {f("b", y.name)}, ...{z.name}}}'
  >         return f'{{ let {p} = {{a = {a(env)}, b = {b(env)}, c = 4}}; {c(i)} + {use(z, i)}.c }}'
  >     return out
  > def ctor_(r, ints, d):
  >     x, y, v = B(), B(), B()
  >     a, b, c = expr(r, ints, d), expr(r, ints + [x, y], d), expr(r, ints + [v], d)
  >     def out(env):
  >         distinct([x, y])
  >         return (f'((Pair(left = {a(env)}, right = 3) match {{ case Pair(left = {x.name}, right = {y.name}) => {b(env.add(x, y))} }})'
  >                 f' + (#V({a(env)}) match {{ case #V({v.name}) => {c(env.add(v))} }}))')
  >     return out
  > def handler(r, ints, d):
  >     x, v = B(), B()
  >     a, b, c = expr(r, ints, d), expr(r, ints + [x], d), expr(r, ints + [v], d)
  >     return lambda env: (f'((perform Ask.ask({a(env)}) + 1) handle {{ case Ask.ask({x.name}) => resume({b(env.add(x))})'
  >                         f' case return({v.name}) => {c(env.add(v))} }})')
  > def region(r, ints, d):
  >     h, c, g, q, k = B('t', region=True), B(), B(), B(), B('t')
  >     a, b = expr(r, ints, d), expr(r, ints + [], d)
  >     def out(env):
  >         s = a(env.add(h)); i = env.add(h).add(c); j = i.add(k, q); e = i.add(g)
  >         use('Ref', i); use('Ref', j); use('Heap', j); use('Int32', j)
  >         return (f'run {h.name} {{ let {c.name}: Ref[{use(h, env.add(h))}, Int32] = Ref.new({s});'
  >                 f' let {g.name}[{k.name}]({q.name}: Ref[{use(k, j)}, Int32]): Int32 @ Heap[{use(k, j)}] = Ref.get({use(q, j)}) + 1;'
  >                 f' Ref.set({use(c, e)}, {use(g, e)}({use(c, e)}) * 2); Ref.get({use(c, e)}) + {b(e)} }}')
  >     return out
  > 
  > # ---- トップレベルの例。(宣言する束縛, 宣言の綴り, 式文の綴り) の列 ----
  > TOP = {}
  > def top_give():
  >     f, g = B(sig=True), B(sig=True)
  >     TOP['give'], TOP['two'] = f, g
  >     def o1(env):
  >         x, k = P1; distinct(P1); i = env.add(*P1)
  >         return f'let {f.name}({x.name}: Int32, {k.name}: (Int32) => Int32 @ {{}}): Int32 @ {{}} = {use(k, i)}({use(x, i)} + 1)'
  >     def o2(env):
  >         x, k = P2; distinct(P2); i = env.add(*P2)
  >         return f'let {g.name}({x.name}: Int32, {k.name}: (Int32, Int32) => Int32 @ {{}}): Int32 @ {{}} = {use(k, i)}({use(x, i)}, 5)'
  >     P1, P2 = [B(), B()], [B(), B()]
  >     return [([f], o1), ([g], o2)]
  > def top_fn(r):
  >     # f は後ろの h を前方参照する。g は、h の宣言より前でだけ使う。
  >     # g と h が同じ名前になると、f の本体の名前は g を指す
  >     f, g, h, x, y, z = B(sig=True), B(sig=True), B(sig=True), B(), B(), B()
  >     a, b, c = expr(r, [x], 2), expr(r, [y], 2), expr(r, [z], 2)
  >     fn = lambda f, x, body: lambda env: f'let {f.name}({x.name}: Int32): Int32 @ {{}} = {body(env.add(x))}'
  >     return [([f], fn(f, x, lambda e: f'{use(h, e)}({a(e)})')), ([g], fn(g, y, b)),
  >             ([], lambda env: f'{use("echoln", env)}({use("show", env)}({use(g, env)}(2)))'), ([h], fn(h, z, c)),
  >             ([], lambda env: f'{use("echoln", env)}({use("show", env)}({use(f, env)}(4) + {use(h, env)}(3)))')]
  > def top_generic(r):
  >     f, x, k, t, e, v = B(sig=True), B(), B(), B('t'), B('t'), B()
  >     a = expr(r, [], 2)
  >     def o(env):
  >         distinct([t, e]); distinct([x, k]); i = env.add(t, e); j = i.add(x, k)
  >         use('Int32', i)
  >         return f'let {f.name}[{t.name}, {e.name}]({x.name}: {use(t, i)}, {k.name}: ({use(t, i)}) => Int32 @ {use(e, i)}): Int32 @ {use(e, i)} = {use(k, j)}({use(x, j)})'
  >     def s(env):
  >         return f'{use("echoln", env)}({use("show", env)}({use(f, env)}({a(env)}, fn({v.name}) => {use(v, env.add(v))} + 1)))'
  >     return [([f], o), ([], s)]
  > def top_decl(r, n):
  >     # 型宣言、型クラス、インスタンスの前提の型パラメータ
  >     t, u, v, m, x, f = B('t'), B('t'), B('t'), B('t'), B(), B(sig=True)
  >     w, p, q = B(), B('t'), B('t')
  >     return [([], lambda env: f'type class Cl{n}[{p.name}] {{ val cm{n}[{q.name}]: ({use(p, env.add(p).add(q))}, {use(q, env.add(p).add(q))}) => Int32 }}'),
  >             ([], lambda env: f'newtype Bx{n}[{t.name}] = Bx{n}({use(t, env.add(t))}, {use("Option", env.add(t))}[{use(t, env.add(t))}])'),
  >             ([], lambda env: f'type Al{n}[{u.name}] = {{v: {use(u, env.add(u))}, w: {use("Int32", env.add(u))}}}'),
  >             ([], lambda env: f'type instance[{v.name}: Sz] Sz[Bx{n}[_]] {{ let sz({x.name}) = {use(x, env.add(x))} match {{ case Bx{n}({w.name}, _) => sz({use(w, env.add(x).add(w))}) + 1 }} }}'),
  >             ([f], lambda env: f'let {f.name}[{m.name}: {use("Sz", env.add(m))}]({w.name}: Al{n}[{use(m, env.add(m))}]): {use("Int32", env.add(m))} @ {{}} = sz({use(w, env.add(w))}.v) + {use(w, env.add(w))}.w'),
  >             ([], lambda env: f'{use("echoln", env)}({use("show", env)}({use(f, env)}({{v = Bx{n}(2, None), w = {n}}})))')]
  > def top_module(r, n):
  >     # モジュールの値。後ろの値への参照と、外側の値への参照を含む
  >     a, b, c, x, y, o, z = B(sig=True), B(sig=True), B(sig=True), B(), B(), B(sig=True), B()
  >     e1, e2 = expr(r, [x], 1), expr(r, [y], 1)
  >     def decl(env):
  >         distinct([a, b, c])
  >         i = Env(env.local, env.top, env.later, [], [a, b, c]); j = Env(env.local, env.top, env.later, [a], [b, c]); k = Env(env.local, env.top, env.later, [a, b], [c])
  >         return (f'module M{n} {{\n  pub let {a.name}({x.name}: Int32): Int32 @ {{}} = {use(c, i.add(x))}({e1(i.add(x))})\n'
  >                 f'  pub let {b.name}({y.name}: Int32): Int32 @ {{}} = {use(a, j.add(y))}({e2(j.add(y))}) + {use(o, j.add(y))}(1)\n'
  >                 f'  let {c.name}({z.name}: Int32): Int32 @ {{}} = {use(z, k.add(z))} + 10\n}}')
  >     return [([o], lambda env: f'let {o.name}({z.name}: Int32): Int32 @ {{}} = {use(z, env.add(z))} * 3'),
  >             ([], decl),
  >             ([], lambda env: f'{use("echoln", env)}({use("show", env)}(M{n}.{a.name}(1) + M{n}.{b.name}(2)))')]
  > def top_value(r):
  >     x, y = B(), B()
  >     a, b = expr(r, [], 3), expr(r, [x], 3)
  >     return [([x], lambda env: f'let {x.name} = {a(env)}'), ([y], lambda env: f'let {y.name} = {b(env)}'),
  >             ([], lambda env: f'{use("echoln", env)}({use("show", env)}({use(x, env)} - {use(y, env)}))')]
  > 
  > PRE = '''effect Ask = { ask: (Int32) => Int32 }
  > newtype Pair(left: Int32, right: Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[Int32] { let sz(x) = x }
  > '''
  > def emit(items):
  >     out, binds = [], [b for bs, _ in items for b in bs]
  >     n = 0
  >     for bs, o in items:
  >         # 関数は完全なシグネチャを持つので、自分の本体からも、後ろの宣言として探される
  >         out.append(o(Env([], binds[:n], binds[n:])))
  >         n += len(bs)
  >     return PRE + '\n'.join(out) + '\n'
  > 
  > def main():
  >     global OLD
  >     seed, n, k = map(int, sys.argv[1:4])
  >     OLD = False
  >     r = Rng(seed)
  >     items = top_give()
  >     for i in range(n):
  >         items += r.pick([lambda: top_fn(r), lambda: top_fn(r), lambda: top_generic(r), lambda: top_decl(r, i), lambda: top_module(r, i), lambda: top_value(r)])()
  >     open('ren0.kel', 'w').write(emit(items))
  >     unique = [b.name for b in B.all]
  >     reused = 0
  >     for j in range(1, k):
  >         OLD = False
  >         q = Rng(seed * 1000 + j)
  >         for b, u in zip(B.all, unique): b.name = u
  >         OLD = len(sys.argv) > 4
  >         order = B.all[:]
  >         for i in range(len(order) - 1, 0, -1):
  >             t = q.below(i + 1); order[i], order[t] = order[t], order[i]
  >         for b in order:
  >             u = b.name
  >             for _ in range(3):
  >                 b.name = q.pick('aeh' if b.region else POOL[b.sort])
  >                 try: emit(items); break
  >                 except Clash: b.name = u
  >             reused += b.name != u
  >         open(f'ren{j}.kel', 'w').write(emit(items))
  >     print(f'束縛 {len(B.all)} 個、使い回した名前 {reused} 個')
  > OLD = False
  > main()
  > PY

名前の違う 4 本のプログラムが、どれも受理され、同じ出力になることを、種ごとに確かめる:

  $ for s in 1 2 3 4; do
  >   python3 rename.py $s 8 4
  >   for j in 0 1 2 3; do
  >     diktor ren$j.kel > ren$j.out 2>&1 || { echo "種 $s: $j 番目の名前で失敗した"; cat ren$j.out; }
  >     cmp ren0.out ren$j.out
  >   done
  >   echo "種 $s: $(grep -c . ren0.out) 行"
  > done
  束縛 135 個、使い回した名前 390 個
  種 1: 10 行
  束縛 185 個、使い回した名前 537 個
  種 2: 12 行
  束縛 117 個、使い回した名前 337 個
  種 3: 10 行
  束縛 151 個、使い回した名前 439 個
  種 4: 12 行
