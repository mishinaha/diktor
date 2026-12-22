文と再帰群の束縛を並べ替えても、前と後がどちらも受理されるなら、同じ結果になる(LangSpec §18.2)。

reorder.py は、決まった乱数の種から、並べ替えだけが違うプログラムの組を作る。
どの組も、型が使い方で決まる束縛 r、r2、o を、2 つ以上の文か束縛で共有する。
共有する束縛と、型の決まっていないリテラル、型クラスの制約、エフェクト行のために、型検査の順序が結果に影響しうるからである。
並べ替える場所は、トップレベル、モジュール、ブロック、引数を共有する関数の本体である。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > reorder.py <<'PY'
  > # 隣り合う 2 つの文か、再帰群の束縛を並べ替えたプログラムの組を作る。
  > #   reorder.py KIND SEED N [drop | kind]
  > # KIND は adj(隣り合う文)か rec(再帰群)である。N 組を、gI_0.kel、gI_1.kel、… に書く。
  > # 同じ I のファイルは、並べ替えだけが違う。どのファイルも 1 つの組だけを持つ。片方だけが拒否される組もあるからである。
  > # drop を付けると、§18.2 の条件か除外を外した組だけを作る。条件が要ることを確かめるときに使う。
  > # kind を付けると、型パラメータを値の型と行かリージョンの両方に使う組だけを作る。どの順序でも拒否される。
  > # 同じ引数からは、いつも同じプログラムができる(乱数は自前の線形合同法)。
  > import itertools, re, sys
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  > 
  > PRE = '''effect A = { opa: () => String }
  > effect E = { ope: (Int32) => Int32 }
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > type class Mk[T] { val mk: () => T }
  > type instance Mk[Int32] { let mk() = 32 }
  > type instance Mk[Int64] { let mk() = 64i64 }
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > '''
  > # どの文も、一般化しない束縛 r、r2、o を共有する。型は、使い方で後から決まる
  > WEAK = 'let r = idf(fn(k) => k)\nlet r2 = idf(fn(k) => k)\nlet o = idf(None)\n'
  > OPEN = 'o match { case Some(v) => v case None => 2147483647 }'
  > 
  > # 文。N は束縛する名前、後ろの式は結果を String で見る式。F は初期化で式を評価しない宣言、V は評価する文で、
  > # 評価は終了し、エフェクトを起こさず、実行時エラーにならない
  > F = [
  >     ('let N(x) = r(x)', 'show(N(2147483647) + 1)'),
  >     ('let N(x: Int32): Int32 = r(x)', 'show(N(2147483647) + 1)'),
  >     ('let N(x: Int64): Int64 = r(x)', 'show(N(2147483647) + 1)'),
  >     ('let N(n: Int32): String @ {} = { let a = r(2147483647); show(a + 1) }', 'N(0)'),
  >     ('let N(n: Int32): String @ {} = { let k = fn(y) => r(y); show(k(2147483647) + 1) }', 'N(0)'),
  >     ('let N() = sz(same(r(1), mk()))', 'show(N())'),
  >     ('let N() = { let x = mk(); let y = r(x); sz(y) }', 'show(N())'),
  >     (f'let N() = {OPEN}', 'show(N() + 1)'),
  >     ('let N(x: Int64): Option[Int64] = if x == 0 then o else Some(x)', 'show(N(1) match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N() = same(o, Some(mk()))', 'show(N() match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N[T: Sz](x: T): Int32 = sz(x) + sz(r(1))', 'show(N(1i64))'),
  >     ('let N(n: Int32): Int32 @ E = perform E.ope(r(n))', 'show(N(2) handle { case ope(x) => resume(x * 10) })'),
  >     ('let N(k) = { let u = r2(k); k() }', 'N(fn() => "kk")'),
  >     ('let N(k: () => String @ A): String @ A = r2(k)()', '(N(fn() => perform A.opa()) handle { case opa() => resume("h") })'),
  >     ('let N(x) = x match { case #P => r(1) case _ => r(2) }', 'show(N(#P) + 2147483647)'),
  >     ('let rec N(n, x) = if n == 0 then r(x) else N(n - 1, x)', 'show(N(2, 2147483647) + 1)'),
  >     ('let N(x: Int32): Int32 = x + 1', 'show(N(1))'),
  > ]
  > V = [
  >     ('let N = r(2147483647)', 'show(N + 1)'),
  >     ('let N: Int64 = r(2)', 'show(N)'),
  >     ('let N = fn(y) => r(y)', 'show(N(2147483647) + 1)'),
  >     ('let N = sz(same(r(1), mk()))', 'show(N)'),
  >     ('let N = same(r(mk()), r(1))', 'show(sz(N))'),
  >     (f'let N = {OPEN}', 'show(N + 1)'),
  >     ('let N = same(o, Some(1i64))', 'show(N match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N = (r, 1)', 'show(N match { case (f, n) => f(n) + 2147483647 })'),
  >     ('let N = r2(fn() => "plain")', 'N()'),
  >     ('let N = 2147483647', 'show(N + 1)'),
  >     ('let N: Int32 = 2147483647', 'show(r(N) + 1)'),
  > ]
  > EFFECT = ('N(n: Int32): Int32 @ A = r(n)', 'show(N(2) handle { case opa() => resume("h") })')
  > PURE = ('N(n: Int32): Int32 @ {} = r(n)', 'show(N(2147483647) + 1)')
  > # 再帰群の束縛。完全なシグネチャを持つ C と、持たない I がある。M は群の中の完全な束縛で、(Int32) => Int32 の型を持つ
  > C = [
  >     ('N(n: Int32): Int32 @ {} = if n <= 0 then 0 else 1 + M(n - 1)', 'show(N(3))'),
  >     ('N[T: Sz](x: T, n: Int32): Int32 @ {} = if n <= 0 then sz(x) else N(x, n - 1) + M(1)', 'show(N(1, 2)) + show(N(1i64, 1))'),
  >     ('N(n: Int64): Int64 @ {} = r(n)', 'show(N(5))'),
  >     ('N(n: Int32): String @ {} = { let a = r(2147483647); show(a + 1) }', 'N(0)'),
  >     ('N(n: Int32): String @ {} = show(sz(same(r(1), mk())) + M(1))', 'N(0)'),
  >     ('N[T](x: T, n: Int32): Int32 @ {} = if n <= 0 then 0 else 1 + N(Some(x), n - 1)', 'show(N("s", 3))'),
  >     ('N(n: Int32): Option[Int64] @ {} = if n <= 0 then o else None', 'show(N(1) match { case Some(v) => sz(v) case None => 0 })'),
  >     ('N(n: Int32): String @ {} = (perform A.opa() + show(M(n))) handle { case opa() => resume("h") }', 'N(2)'),
  >     # r の行は使い方で決まる。行の違う 2 つの本体から呼ぶと、順序で受理が変わる(§13.2)
  >     ('N(n: Int32): Int32 @ E = perform E.ope(r(n))', 'show(N(2) handle { case ope(x) => resume(x * 10) })'),
  >     EFFECT,
  >     ('N(k: () => String @ A): String @ A = r2(k)()', '(N(fn() => perform A.opa()) handle { case opa() => resume("h") })'),
  >     ('N(n: Int32): String @ {} = r2(fn() => "plain")()', 'N(0)'),
  >     ('N(k: () => String @ {}): String @ {} = r2(k)()', 'N(fn() => "pure")'),
  > ]
  > I = [
  >     ('N(x, n) = if n == 0 then r(x) else N(x, n - 1)', 'show(N(2147483647, 2) + 1)'),
  >     ('N(n) = { let a = r(n); sz(a) + M(1) }', 'show(N(1))'),
  >     ('N(n) = { let a = 2147483647; let b = r(a); show(b + 1) }', 'N(0)'),
  >     (f'N(n) = if n == 0 then {OPEN} else N(n - 1)', 'show(N(1) + 1)'),
  >     ('N(k) = { let u = r2(k); k() }', 'N(fn() => "kk")'),
  >     ('N(n) = { let z = mk(); let y = r(z); if n == 0 then sz(y) else N(n - 1) }', 'show(N(1))'),
  > ]
  > BASE = ('N(n: Int32): Int32 @ {} = if n <= 0 then 1 else M(n - 1) * 2', 'show(N(3))')
  > 
  > def indent(s, pad): return s.replace('\n', '\n' + pad)
  > # 並べ替える部分 body と、結果を見る式 uses を、4 つの文脈に置く
  > def top(body, uses): return WEAK + body + '\n' + ''.join(f'echoln({u})\n' for u in uses)
  > def block(body, uses):
  >     return WEAK + 'let main() = {\n  ' + indent(body, '  ') + '\n' + ''.join(f'  echoln({u})\n' for u in uses) + '}\nmain()\n'
  > def param(body, uses):
  >     # r、r2、o は、囲む関数の、注釈のない引数である
  >     return 'let outer(r, r2, o) = {\n  ' + indent(body, '  ') + '\n' + ''.join(f'  echoln({u})\n' for u in uses) + '}\nouter(fn(k) => k, fn(k) => k, None)\n'
  > def module(body, uses):
  >     vals = ''.join(f'  let u{i} = {u}\n' for i, u in enumerate(uses))
  >     return WEAK + 'module Q {\n  ' + indent(body, '  ') + '\n' + vals + '  pub let out(): String = ' + ' + "|" + '.join(f'u{i}' for i in range(len(uses))) + '\n}\necholn(Q.out())\n'
  > CTX = [top, block, param, module]
  > 
  > # p と q の行を共有するかどうかが順序で変わる組。tie の型パラメータは、値の型と Heap の引数の両方か、
  > # データの行とエフェクト行の両方に使う。カインドが合わないので、どちらの順序でも tie の宣言が型エラーになる
  > HEAP = '''let tie[H](x: H, f: () => Unit @ Heap[H]): H = x
  > let mk0(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > '''
  > ROW = HEAP.replace('tie[H](x: H, f: () => Unit @ Heap[H]): H', 'tie[E](x: {extends E}, f: () => Unit @ E): {extends E}')
  > SHARE, CLOSE = 'let s1() = same(p, q)', 'let s2() = same(Some(mk0()), Some(p))'
  > 
  > def shares(texts):
  >     # 2 つ以上の文か束縛が、同じ束縛を使うか
  >     return any(sum(bool(re.search(rf'\b{w}\b', t)) for t in texts) > 1 for w in ('r', 'r2', 'o'))
  > 
  > def adjacent(r, i, drop):
  >     ctx = CTX[i % 4]
  >     if drop:
  >         # 順に、条件 1(参照)、2(同じ名前)、3(どちらもエフェクトを起こす)を外す
  >         first = 'let n0(): Int32 = 1\n'
  >         pairs = [(first + 'let n1(): Int32 = n0()\nlet n0(): Int32 = 2', first + 'let n0(): Int32 = 2\nlet n1(): Int32 = n0()', ['show(n1())']),
  >                  ('let n0 = 1\nlet n0 = 2', 'let n0 = 2\nlet n0 = 1', ['show(n0)']),
  >                  ('echoln("a")\necholn("b")', 'echoln("b")\necholn("a")', [])]
  >         if drop == 'kind':
  >             pairs = [(HEAP + SHARE + '\n' + CLOSE, HEAP + CLOSE + '\n' + SHARE, ['show({ let a = tie(1, q); let b = tie(1i64, q); sz(a) })']),
  >                      (ROW + SHARE + '\n' + CLOSE, ROW + CLOSE + '\n' + SHARE, ['show({ let a = tie({x = 1}, q); let b = tie({x = 1i64}, q); sz(a.x) })'])]
  >         a, b, uses = pairs[i % len(pairs)]
  >         return [PRE + top(x, uses) for x in (a, b)]
  >     while True:
  >         # 2 つに 1 つは、評価する文どうしを許す。どちらも純粋なので、条件 3 を満たす
  >         x, y = r.pick(r.pick([F, V])), r.pick(r.pick([F, V]))
  >         if shares([x[0], y[0]]): break
  >     if i == 0: x, y, ctx = V[1], ('let N = r(1)', 'show(N)'), top  # §18.2 の、順序で受理が変わる例
  >     body = [re.sub(r'\bN\b', f'n{j}', t) for j, (t, _) in enumerate((x, y))]
  >     uses = [re.sub(r'\bN\b', f'n{j}', u) for j, (_, u) in enumerate((x, y))]
  >     return [PRE + ctx('\n'.join(b), uses) for b in (body, body[::-1])]
  > 
  > def recursive(r, i, drop):
  >     ctx = CTX[i % 4]
  >     if drop:
  >         # 完全なシグネチャを持たない g を、f が 2 つの型で参照する(除外 4)
  >         ms = [('N[T](x: T): T = x', 'show(N(1))'), ('N(w, v) = { n0(w); n0(v) }', 'show(N(1i64, 2147483647) + 1)')]
  >     else:
  >         # 1 つは必ず完全なシグネチャを持つ (Int32) => Int32 の束縛にし、残りの 2 つ以上は r、r2、o のどれかを共有する
  >         while True:
  >             ms = [BASE] + [r.pick(r.pick([C, I])) for _ in range(2 + r.below(2))]
  >             if shares([t for t, _ in ms]): break
  >         if i == 0: ms = [BASE, PURE, EFFECT]  # 順序で受理が変わる例
  >     body = [re.sub(r'\bM\b', 'n0', re.sub(r'\bN\b', f'n{j}', t)) for j, (t, _) in enumerate(ms)]
  >     uses = [re.sub(r'\bN\b', f'n{j}', u) for j, (_, u) in enumerate(ms)]
  >     orders = list(itertools.permutations(body))
  >     if len(orders) > 4:
  >         # 元の順序と逆の順序のほかに、2 つを選ぶ
  >         k = 1 + r.below(len(orders) - 3)
  >         orders = [orders[0], orders[k], orders[k + 1], orders[-1]]
  >     return [PRE + ctx('let rec ' + '\nand '.join(o), uses) for o in orders]
  > 
  > kind, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
  > r = Rng(seed)
  > for i in range(n):
  >     for j, text in enumerate({'adj': adjacent, 'rec': recursive}[kind](r, i, sys.argv[4] if len(sys.argv) > 4 else '')):
  >         open(f'g{i}_{j}.kel', 'w').write(text)
  > PY

run KIND SEED N は、組ごとに、受理された出力がすべて同じことを確かめる。
すべての順序で受理された組、一部の順序だけで受理された組、どの順序でも拒否された組の数を書く。
型検査の受理の範囲を変えると、この数も変わる:

  $ run() {
  >   python3 reorder.py "$@"
  >   all=0 some=0 none=0 i=0
  >   while [ $i -lt $3 ]; do
  >     yes=0 no=0
  >     rm -f first
  >     for f in g${i}_*.kel; do
  >       if diktor $f > out 2> err; then
  >         yes=$((yes + 1))
  >         [ -f first ] || cp out first
  >         cmp -s first out || { echo "$f の出力が違う"; cat first out; }
  >       else
  >         grep -q 型エラー err || cat err
  >         no=$((no + 1))
  >       fi
  >     done
  >     rm -f g${i}_*.kel
  >     if [ $no = 0 ]; then all=$((all + 1)); elif [ $yes = 0 ]; then none=$((none + 1)); else some=$((some + 1)); fi
  >     i=$((i + 1))
  >   done
  >   echo "$1 $2: すべて $all、一部 $some、なし $none"
  > }

隣り合う文:

  $ run adj 1 14
  adj 1: すべて 10、一部 3、なし 1

再帰群:

  $ run rec 1 10
  rec 1: すべて 7、一部 1、なし 2

型パラメータを、値の型と Heap の引数の両方に使う関数と、データの行とエフェクト行の両方に使う関数は、
カインドが合わないので型エラーになる(§3.2)。この 2 つの形の関数を通すと、行を共有するかどうかが順序で変わる
束縛から、結果の型まで順序で変わりうるが、関数の宣言が拒否されるので、どちらの順序のプログラムも拒否される:

  $ python3 reorder.py adj 1 2 kind
  $ for f in g0_0 g0_1 g1_0 g1_1; do diktor $f.kel 2>&1 | grep 型エラー; done
  ! g0_0.kel:14:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: Type
  ! g0_1.kel:14:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: Type
  ! g1_0.kel:14:44: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  ! g1_1.kel:14:44: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  $ run adj 1 2 kind
  adj 1: すべて 0、一部 0、なし 2
