型注釈のラベルの順序だけが違うプログラムは、同じ結果になる(LangSpec §18.3)。

labels.py は、決まった乱数の種から例を作り、それぞれについて、型注釈、宣言、パターンのラベルの順序を変えたプログラムを書く。
例には、型変数を 2 つ以上のフィールドで共有する型を返す関数の結果を、Eq か Show の制約の付いた関数に渡すもの、
型注釈の付いた値と式の値との比較、エフェクト行を書いたハンドラと newtype がある。
どの例も受理される形に作るので、すべて拒否する誤りも見つかる。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > labels.py <<'PY'
  > # 型注釈のラベルの順序だけが違うプログラムの組を作る。
  > #   labels.py SEED N K   N 個の例を持つプログラムを K 本、lab0.kel から書く
  > # 同じ SEED と N からは、いつも同じプログラムができる(乱数は自前の線形合同法)。
  > import sys
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  >     def shuffle(self, xs):
  >         xs = list(xs)
  >         for i in range(len(xs) - 1, 0, -1):
  >             j = self.below(i + 1)
  >             xs[i], xs[j] = xs[j], xs[i]
  >         return xs
  > 
  > # 共有する型変数の入る型(T を型変数に置き換える)と、その型の値(V を値に置き換える)
  > WRAP = [('T', 'V'), ('T', 'V'), ('Option[T]', 'Some(V)'), ('List[T]', 'Cons(V, Nil)'),
  >         ('(T, Int32)', '(V, 1)'), ('{q: T}', '{q = V}'), ('#P(T) | #Q', '#P(V)')]
  > # 型変数を決める型、その型にする前の値、その型の別の値、使うクラス
  > BASE = [('#A', '#A', '#A', 'Eq'), ('#A | #B', '#A', '#B', 'Eq'), ('{a: Int32}', '{a = 1}', '{a = 2}', 'Eq'),
  >         ('Option[#A]', 'Some(#A)', 'None', 'Eq'), ('Option[Int32]', 'pu(1)', 'None', 'Eq'),
  >         ('Option[Int32]', 'pu(1)', 'None', 'Show'), ('Boolean', 'true', 'false', 'Show')]
  > PRE = '''type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > type instance Pur[Option[_]] { let pu(x) = Some(x) }
  > effect A = { a: () => Int32 }
  > effect B = { b: () => Int32 }
  > effect C = { c: () => Int32 }
  > let id[T](x: T): T = x
  > '''
  > 
  > def record(fs): return '{' + ', '.join(f'{l}: {t}' for l, t in fs) + '}'
  > def variant(cs): return ' | '.join(f'#{l}({t})' for l, t in cs)
  > 
  > # dup の返り値の型は、型変数を 2 つ以上のフィールドで共有する。
  > # use の引数の型は、1 つのフィールドだけが具体的な型で、残りのフィールドが型変数を含む。
  > # dup の型変数は、その具体的な型との単一化で決まる
  > def shared(r, i):
  >     base, first, other, cls = r.pick(BASE)
  >     n = 2 + r.below(3)
  >     ls = r.shuffle('abcdxyz')[:n]
  >     # レコードとヴァリアントには Show のインスタンスがない
  >     ws = [r.pick(WRAP if cls == 'Eq' else WRAP[:4]) for _ in ls]
  >     fixed = r.below(n)
  >     put = lambda w, t: w[0].replace('T', t)
  >     dup = [(l, put(w, 'T')) for l, w in zip(ls, ws)]
  >     use = [(l, put(w, base if j == fixed else 'X')) for j, (l, w) in enumerate(zip(ls, ws))]
  >     o = ls[(fixed + 1) % n]
  >     if r.below(3) == 0:
  >         # ヴァリアント。値は最初のラベルで作る
  >         row = lambda p, fs: variant([(l.upper(), t) for l, t in p(fs)])
  >         v = '#' + ls[0].upper() + '(' + ws[0][1].replace('V', 'v') + ')'
  >         body = ' '.join(f'case #{l.upper()}(_) => "{l}"' for l in ls)
  >         return lambda p: (f'let use{i}[X: {cls}](p: {row(p, use)}): String = p match {{ {body} }}\n'
  >                           f'let dup{i}[T](v: T): {row(p, dup)} = {v}\n'
  >                           f'echoln(use{i}(dup{i}({first})))\n')
  >     vs = ', '.join(f'{l} = {w[1].replace("V", "v")}' for l, w in zip(ls, ws))
  >     body = f'show(p.{o} == q.{o})' if cls == 'Eq' else f'show(p.{o})'
  >     return lambda p: (f'let use{i}[X: {cls}](p: {record(p(use))}, q: {record(p(use))}): String = {body}\n'
  >                       f'let dup{i}[T](v: T): {record(p(dup))} = {{{vs}}}\n'
  >                       f'echoln(use{i}(dup{i}({first}), dup{i}({first})))\n'
  >                       f'echoln(use{i}(dup{i}({first}), dup{i}({other})))\n')
  > 
  > # 比較の相手の型注釈、レコードのパターン、値束縛の注釈
  > def compare(r, i):
  >     ls = r.shuffle('abcd')[:2 + r.below(3)]
  >     ts = [(l, r.pick([('Int32', '1', '2'), ('#A | #B', '#A', '#B'), ('String', '"s"', '"t"')])) for l in ls]
  >     val = lambda k: '{' + ', '.join(f'{l} = {t[k]}' for l, t in ts) + '}'
  >     return lambda p: (f'let eq{i}(p: {record(p([(l, t[0]) for l, t in ts]))}): Boolean = {val(1)} == p\n'
  >                       f'let u{i}: {record(p([(l, t[0]) for l, t in ts]))} = {val(1)}\n'
  >                       f'let w{i} = {{ let u = id({val(2)}); let e = u == u; let t: {record(p([(l, t[0]) for l, t in ts]))} = u; e }}\n'
  >                       f'let m{i} = u{i} match {{ case {{{", ".join(f"{l} = _{l}" for l, _ in p(ts))}}} => _{ls[0]} }}\n'
  >                       f'echoln(show(eq{i}(u{i})) + show(eq{i}({val(2)})) + show(w{i}) + show(m{i} == u{i}.{ls[0]}))\n')
  > 
  > # エフェクト行のラベル
  > def effects(r, i):
  >     es = r.shuffle('ABC')[:2 + r.below(2)]
  >     body = ' * 10 + '.join(f'perform {e}.{e.lower()}()' for e in es)
  >     hs = ''.join(f' handle {{ case {e}.{e.lower()}() => resume({k + 1}) }}' for k, e in enumerate(es))
  >     return lambda p: (f'newtype Cb{i}[E: EffectRow] = Cb{i}(() => Int32 @ {{{", ".join(p(es))} extends E}})\n'
  >                       f'let f{i}(): Int32 @ {{{", ".join(p(es))}}} = {body}\n'
  >                       f'let g{i}[E](h: () => Int32 @ {{{", ".join(p(es))} extends E}}): Int32 @ E = {"(" * (len(es) - 1)}h(){hs.replace(" }} handle", " }}) handle").replace("} handle", "}) handle")}\n'
  >                       f'let k{i} = Cb{i}(f{i}) match {{ case Cb{i}(h) => g{i}(h) }}\n'
  >                       f'echoln(show(k{i}))\n')
  > 
  > seed, n, k = map(int, sys.argv[1:])
  > r = Rng(seed)
  > cases = [r.pick([shared, shared, shared, compare, effects])(r, i) for i in range(n)]
  > for j in range(k):
  >     q = Rng(seed * 1000 + j)
  >     # 1 本目は、作ったときの順序のままにする
  >     p = (lambda xs: list(xs)) if j == 0 else q.shuffle
  >     open(f'lab{j}.kel', 'w').write(PRE + ''.join(c(p) for c in cases))
  > PY

順序を変えた 5 本のプログラムが、どれも受理され、同じ出力になることを、種ごとに確かめる:

  $ for s in 1 2 3 4; do
  >   python3 labels.py $s 40 5
  >   for j in 0 1 2 3 4; do
  >     diktor lab$j.kel > lab$j.out 2>&1 || { echo "種 $s: $j 番目の順序で失敗した"; cat lab$j.out; }
  >     cmp lab0.out lab$j.out
  >   done
  >   echo "種 $s: $(grep -c . lab0.out) 行"
  > done
  種 1: 61 行
  種 2: 53 行
  種 3: 58 行
  種 4: 56 行
