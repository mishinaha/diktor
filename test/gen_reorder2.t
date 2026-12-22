文と再帰群の束縛を並べ替えても、前と後がどちらも受理されるなら、同じ結果になる(LangSpec §18.2)。
gen_reorder.t の組に加えて、ここでは、エフェクト行、データの行、リージョンの型パラメータを持つ関数と型宣言を通る組を作る。

reorder2.py は、決まった形と、決まった乱数の種から、並べ替えだけが違うプログラムの組を作る。
どの組も、型が使い方で決まる束縛を、2 つ以上の文か束縛で共有する。共有する束縛は、世界ごとに違う。
orig は gen_reorder.t と同じ r、r2、o、rows は関数の値 p、q、u(rowsf はレコードのフィールドに入れた関数、
rowsh は run の中で Heap[h] を起こす関数)、heap は run の中の、中身の型が後から決まる Ref、data は行多相の関数とレコードである。
rows の世界の文は、p と q のエフェクト行を共有するか、閉じるか、tie に渡す。
tie は、値の型と、関数のエフェクト行か Heap のリージョンを、別の型パラメータで受ける関数である。
行とリージョンの型パラメータのカインドは、型宣言では注釈で、関数では注釈か書いた位置で決まる(§3.2)。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > reorder2.py <<'PY'
  > # 文か再帰群の束縛を並べ替えたプログラムの組を作る。行とリージョンの型パラメータを持つ関数と型宣言を通す。
  > #   reorder2.py KIND [SEED N] [kind]
  > # KIND は named(決まった形の組。SEED と N は書かない)、adj(隣り合う文)、rec(再帰群)である。
  > # 組を、gI_0.kel、gI_1.kel、… に書く。同じ I のファイルは、並べ替えだけが違う。
  > # kind を付けると、tie の宣言を、値の型と行かリージョンを 1 つの型パラメータで受ける形にした組だけを作る。
  > # どの順序でも、tie の宣言が拒否される。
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
  > ARGS = sys.argv[1:]
  > TIED = ARGS[-1] == 'kind'
  > if TIED: ARGS.pop()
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
  > 
  > # 世界 orig: gen_reorder.t の reorder.py と同じ文。一般化しない束縛 r、r2、o を共有する
  > OPEN = 'o match { case Some(v) => v case None => 2147483647 }'
  > O_F = [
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
  > O_V = [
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
  > O_C = [
  >     ('N(n: Int32): Int32 @ {} = if n <= 0 then 0 else 1 + M(n - 1)', 'show(N(3))'),
  >     ('N[T: Sz](x: T, n: Int32): Int32 @ {} = if n <= 0 then sz(x) else N(x, n - 1) + M(1)', 'show(N(1, 2)) + show(N(1i64, 1))'),
  >     ('N(n: Int64): Int64 @ {} = r(n)', 'show(N(5))'),
  >     ('N(n: Int32): String @ {} = { let a = r(2147483647); show(a + 1) }', 'N(0)'),
  >     ('N(n: Int32): String @ {} = show(sz(same(r(1), mk())) + M(1))', 'N(0)'),
  >     ('N[T](x: T, n: Int32): Int32 @ {} = if n <= 0 then 0 else 1 + N(Some(x), n - 1)', 'show(N("s", 3))'),
  >     ('N(n: Int32): Option[Int64] @ {} = if n <= 0 then o else None', 'show(N(1) match { case Some(v) => sz(v) case None => 0 })'),
  >     ('N(n: Int32): String @ {} = (perform A.opa() + show(M(n))) handle { case opa() => resume("h") }', 'N(2)'),
  >     ('N(n: Int32): Int32 @ E = perform E.ope(r(n))', 'show(N(2) handle { case ope(x) => resume(x * 10) })'),
  >     EFFECT,
  >     ('N(k: () => String @ A): String @ A = r2(k)()', '(N(fn() => perform A.opa()) handle { case opa() => resume("h") })'),
  >     ('N(n: Int32): String @ {} = r2(fn() => "plain")()', 'N(0)'),
  >     ('N(k: () => String @ {}): String @ {} = r2(k)()', 'N(fn() => "pure")'),
  > ]
  > O_I = [
  >     ('N(x, n) = if n == 0 then r(x) else N(x, n - 1)', 'show(N(2147483647, 2) + 1)'),
  >     ('N(n) = { let a = r(n); sz(a) + M(1) }', 'show(N(1))'),
  >     ('N(n) = { let a = 2147483647; let b = r(a); show(b + 1) }', 'N(0)'),
  >     (f'N(n) = if n == 0 then {OPEN} else N(n - 1)', 'show(N(1) + 1)'),
  >     ('N(k) = { let u = r2(k); k() }', 'N(fn() => "kk")'),
  >     ('N(n) = { let z = mk(); let y = r(z); if n == 0 then sz(y) else N(n - 1) }', 'show(N(1))'),
  > ]
  > BASE = ('N(n: Int32): Int32 @ {} = if n <= 0 then 1 else M(n - 1) * 2', 'show(N(3))')
  > 
  > # 世界 rows: 関数の値 p、q、u のエフェクト行を、共有する文、閉じる文、開く文と、tie で値の型を見る文。
  > # tie は、値の型と、関数のエフェクト行か Heap のリージョンを、別の型パラメータで受ける。
  > # カインドは、tieH と tieR では注釈で、tieC と tieG では書いた位置で決まる
  > TIES_OK = '''let tieH[H: Region, T](x: T, f: () => Unit @ Heap[H]): T = x
  > let tieC[H, T](x: T, r: Option[Ref[H, T]], f: () => Unit @ Heap[H]): T = x
  > let tieR[E2: EffectRow, R: RecordRow](x: {extends R}, f: () => Unit @ E2): {extends R} = x
  > let tieG[H, T](x: T, f: () => Unit @ Heap[H], g: (Ref[H, T]) => T @ Heap[H]): T = x
  > '''
  > # 1 つの型パラメータを、値の型と、リージョンかエフェクト行の両方に使う tie。どれも型エラーになる。
  > # 行を共有するかどうかが順序で変わる束縛を、この形の関数に通すと、結果の型まで順序で変わりうる
  > TIES_KIND = [
  >     'let tieH[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x',
  >     'let tieC[H](x: H, r: Option[Ref[H, H]], f: () => Unit @ Heap[H]): H = x',
  >     'let tieR[E2](x: {extends E2}, f: () => Unit @ E2): {extends E2} = x',
  >     'let tieG[G, H](x: H, f: () => Unit @ Heap[G[H]], g: (Ref[G[H], H]) => H @ Heap[G[H]]): H = x',
  >     'let tieH[H: Region](x: H, f: () => Unit @ Heap[H]): H = x',
  >     'let tieR[E2: EffectRow](x: {extends E2}, f: () => Unit @ E2): {extends E2} = x',
  > ]
  > ROWS_PRE = '''let same2[E2](a: () => Unit @ E2, b: () => Unit @ E2): Unit = ()
  > let mk0(): () => Unit @ {} = fn() => ()
  > let app[E2](f: () => Unit @ E2): Unit @ E2 = f()
  > let inA(f: () => Unit @ A): Unit = ()
  > let inH[h](f: () => Unit @ Heap[h]): Unit = ()
  > let inHH[h](f: () => Unit @ Heap[h], g: () => Unit @ Heap[h]): Unit = ()
  > newtype Cb[E2: EffectRow] = Cb(() => Unit @ E2)
  > newtype Bx[R: RecordRow] = Bx({x: Int32 extends R})
  > let tieN[E2, T](x: T, k: Cb[E2]): T = x
  > let tieF[E2, T](x: T, f: () => Unit @ E2): () => T @ E2 = fn() => x
  > let tieV[E2, R](x: #K(Int32) | R, f: () => Unit @ E2): #K(Int32) | R = x
  > let tieB[E2, R](x: Bx[R], f: () => Unit @ E2, k: Cb[E2]): Bx[R] = x
  > type W2[E2: EffectRow]: EffectRow = {A extends E2}
  > let tieW[E2, T](x: T, f: () => Unit @ W2[E2]): T = x
  > let tieQ[E2, R](x: {f: () => Unit @ E2 extends R}): {f: () => Unit @ E2 extends R} = x
  > let mkh[h](c: Ref[h, Unit]): () => Unit @ Heap[h] = fn() => Ref.set(c, ())
  > let rget[h, T](c: Ref[h, T]): T @ Heap[h] = Ref.get(c)
  > '''
  > def ties(i):
  >     # i 番目の組の tie の宣言。kind では、TIES_KIND の 1 つを先頭に置き、残りの名前も 1 つのパラメータの形にする
  >     if not TIED: return TIES_OK
  >     first = TIES_KIND[i % len(TIES_KIND)]
  >     return '\n'.join([first] + [t for t in TIES_KIND[:4] if t[:8] != first[:8]]) + '\n'
  > # (低い方の呼び出し, 高い方の呼び出し, 結果から Int32 か Int64 を取り出す式(V は結果))
  > TIES = [
  >     ('tieH(2147483647, @Q)', 'tieH(1i64, @Q)', 'V'),
  >     ('tieC(2147483647, None, @Q)', 'tieC(1i64, None, @Q)', 'V'),
  >     ('tieC(2147483647, o, @Q)', 'tieC(1i64, None, @Q)', 'V'),
  >     ('tieR({x = 2147483647}, @Q)', 'tieR({x = 1i64}, @Q)', 'V.x'),
  >     ('tieR({x = 2147483647, y = 1}, @Q)', 'tieR({x = 1i64}, @Q)', 'V.x'),
  >     ('tieG(2147483647, @Q, rget)', 'tieG(1i64, @Q, rget)', 'V'),
  >     ('tieG(2147483647, @Q, fn(c) => Ref.get(c))', 'tieG(1i64, @Q, rget)', 'V'),
  >     ('tieN(2147483647, Cb(@Q))', 'tieN(1i64, Cb(@Q))', 'V'),
  >     ('tieF(2147483647, @Q)', 'tieF(1i64, @Q)', 'V()'),
  >     ('tieV(#J(2147483647), @Q)', 'tieV(#J(1i64), @Q)', '(V match { case #J(n) => n case #K(m) => 0 })'),
  >     ('tieH(2147483647, @Q)', 'tieR({x = 1i64}, @Q)', 'V'),
  >     ('tieW(2147483647, @Q)', 'tieW(1i64, @Q)', 'V'),
  >     ('tieQ({f = @Q, x = 2147483647})', 'tieQ({f = @Q, x = 1i64})', 'V.x'),
  >     ('tieQ({f = @Q, x = 2147483647})', 'tieR({x = 1i64}, @Q)', 'V.x'),
  >     ('tieC(2147483647, None, @Q)', 'tieH(1i64, @P)', 'V'),
  > ]
  > SHARE = ['same(@P, @Q)', 'same2(@P, @Q)', 'if true then @P else @Q', 'same(Some(@P), Some(@Q))', 'inHH(@P, @Q)',
  >          'same(Cb(@P), Cb(@Q))', 'c(@P)', 'c(@Q)', 'same(c, fn(y) => @P)', 'idf(fn(a, b) => same(a, b))(@P, @Q)']
  > CLOSE = ['same(Some(mk0()), Some(@P))', 'same2(mk0(), @P)', 'c(mk0())', 'same(@P, mk0())', 'same(Cb(mk0()), Cb(@P))',
  >          'same(Some(fn() => ()), Some(@P))', 'idf(mk0)() == @P']
  > OTHER = ['@P()', 'app(@P)', 'inA(@P)', 'inH(@P)', 'same2(@P, fn() => { perform A.opa(); () })', 'c(@P)()',
  >          'same(@P, fn() => ())', 'Cb(@P)', 'tieB(Bx({x = 1}), @P, Cb(@Q))', 'idf({ let z: () => Unit @ {} = @P; z })',
  >          'idf({ let z = @P; same2(z, @Q) })', 'same2(@P, @P)']
  > CLOSE = [c for c in CLOSE if '==' not in c]  # 関数どうしの == は型エラーになるので使わない
  > 
  > def rows_exprs(r):
  >     # 行を動かす式を 1 つ選ぶ。共有と閉じる式を多めにする
  >     return r.pick(r.pick([SHARE, SHARE, CLOSE, CLOSE, OTHER]))
  > 
  > def rows_stmt(r, rec=None):
  >     # rows の文を 1 つ作る。(文, 結果を見る式) を返す。rec は再帰群の束縛の種類(C か I)
  >     if r.below(5) < 2:
  >         lo, hi, proj = r.pick(TIES)
  >         pa, pn = proj.replace('V', 'a'), proj.replace('V', 'N')
  >         if rec == 'C':
  >             return r.pick([(f'N(n: Int32): Int32 @ {{}} = {{ let a = {lo}; let b = {hi}; if n <= 0 then sz({pa}) else M(n) }}', 'show(N(0))'),
  >                            (f'N(n: Int32): String @ {{}} = {{ let b = {hi}; let a = {lo}; show({pa} + 1) }}', 'N(0)')])
  >         if rec == 'I':
  >             return r.pick([(f'N(n) = {{ let a = {lo}; let b = {hi}; if n <= 0 then show({pa} + 1) else N(n - 1) }}', 'N(1)'),
  >                            (f'N(n) = {{ let b = {hi}; let a = {lo}; sz({pa}) + M(n) }}', 'show(N(0))')])
  >         return r.pick([
  >             (f'let N() = {{ let a = {lo}; let b = {hi}; {pa} + 1 }}', 'show(N())'),
  >             (f'let N() = {{ let b = {hi}; let a = {lo}; sz({pa}) }}', 'show(N())'),
  >             (f'let N = {lo}', f'show({pn} + 1)'),
  >             (f'let N = {hi}', f'show({pn})'),
  >             (f'let N = {lo}', f'show(sz({pn}))'),
  >             (f'let N(n) = {{ let a = {lo}; if n == 0 then {pa} + 1 else N(n - 1) }}'.replace('let N(n)', 'let rec N(n)'), 'show(N(1))'),
  >         ])
  >     e = rows_exprs(r)
  >     if rec == 'C':
  >         return r.pick([(f'N(n: Int32): Int32 @ {{}} = {{ {e}; M(n) }}', 'show(N(1))'),
  >                        (f'N(n: Int32): Int32 = {{ {e}; M(n) }}', 'show(N(1))')])
  >     if rec == 'I':
  >         return (f'N(n) = {{ {e}; if n <= 0 then 0 else N(n - 1) + M(1) }}', 'show(N(1))')
  >     return r.pick([(f'let N() = {e}', None), (f'let N() = {e}', '{ let z = N; "f" }'), (f'let N = {e}', None), (e, None), (e, None)])
  > 
  > # 世界 heap: run の中で、Ref と Heap を使う関数と、中身の型が後から決まる Ref を共有する
  > HEAP_PRE = '''let rget[h, T](c: Ref[h, T]): T @ Heap[h] = Ref.get(c)
  > let rset[h, T](c: Ref[h, T], v: T): Unit @ Heap[h] = Ref.set(c, v)
  > let rupd[h, T, E2](c: Ref[h, T], f: (T) => T @ {Heap[h] extends E2}): Unit @ {Heap[h] extends E2} = Ref.set(c, f(Ref.get(c)))
  > let fresh[T](x: T): T = run h2 { let t = Ref.new(x); Ref.get(t) }
  > let two[h, T, U](a: Ref[h, T], b: Ref[h, U]): Int32 @ Heap[h] = 2
  > '''
  > H_F = [
  >     ('let N(x) = { Ref.set(cell, Some(x)); x }', 'show(N(2147483647) + 1)'),
  >     ('let N() = Ref.get(cell) match { case Some(v) => v case None => 2147483647 }', 'show(N() + 1)'),
  >     ('let N(x: Int64) = rset(cell, Some(x))', '{ N(1i64); "s" }'),
  >     ('let N() = g(cell) match { case Some(v) => sz(v) case None => 0 }', 'show(N())'),
  >     ('let N(x) = { st(cell2, Some(x)); g(cell2) }', 'show(N(1) match { case Some(v) => v + 2147483647 case None => 0 })'),
  >     ('let N() = sz(same(fresh(r(1)), mk()))', 'show(N())'),
  >     ('let N(x) = { let t = Ref.new(x); rupd(t, r); Ref.get(t) }', 'show(N(2147483647) + 1)'),
  >     ('let N(x: Int64): Int64 = rget(Ref.new(r(x)))', 'show(N(5i64))'),
  >     ('let N() = r(run h2 { let t = Ref.new(1); Ref.get(t) })', 'show(sz(N()))'),
  >     ('let N() = two(cell, cell2)', 'show(N())'),
  >     ('let N(k) = { st(cell2, k); g(cell) }', 'show(N(Some(1i64)) match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N(n: Int32): Int32 @ Heap[h] = { Ref.set(cell, Some(n)); n + 2147483647 }', 'show(N(1))'),
  >     ('let N() = { let a = Ref.new(2147483647); let b = Ref.new(1i64); same(g, fn(c) => Ref.get(c)); Ref.get(a) + 1 }', 'show(N())'),
  > ]
  > H_V = [
  >     ('let N = Ref.get(cell)', 'show(N match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N = Ref.new(2147483647)', 'show(g(N) + 1)'),
  >     ('let N = Ref.new(2147483647)', 'show(rget(N) + 1)'),
  >     ('let N = Ref.set(cell, Some(1i64))', None),
  >     ('let N = Ref.set(cell2, Some(mk()))', None),
  >     ('let N = same(Ref.get(cell), Ref.get(cell2))', 'show(N match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N = r(2147483647)', 'show(N + 1)'),
  >     ('let N: Int64 = r(2)', 'show(N)'),
  >     ('let N = fn(c) => g(c)', 'show(N(Ref.new(2147483647)) + 1)'),
  >     ('Ref.set(cell, Some(1i64))', None),
  >     ('st(cell, None)', None),
  >     ('rset(cell2, Ref.get(cell))', None),
  >     ('rupd(cell, fn(v) => same(v, Some(mk())))', None),
  > ]
  > H_C = [
  >     ('N(n: Int32): Int32 @ Heap[h] = { Ref.set(cell, Some(n)); M(n) }', 'show(N(1))'),
  >     ('N(n: Int64): Int64 @ Heap[h] = { st(cell, Some(n)); r(n) }', 'show(N(5))'),
  >     ('N(n: Int32): String @ Heap[h] = { let a = Ref.new(r(2147483647)); show(g(a) + 1) }', 'N(0)'),
  >     ('N(n: Int32): Int32 @ {} = sz(same(fresh(r(1)), mk())) + M(1)', 'show(N(0))'),
  >     ('N(n: Int32): Int32 @ Heap[h] = g(cell2) match { case Some(v) => sz(v) case None => M(n) }', 'show(N(1))'),
  > ]
  > H_I = [
  >     ('N(n) = { Ref.set(cell, Some(n)); if n <= 0 then 0 else N(n - 1) }', 'show(N(1))'),
  >     ('N(n) = if n == 0 then (Ref.get(cell) match { case Some(v) => v case None => 2147483647 }) else N(n - 1)', 'show(N(1) + 1)'),
  >     ('N(n) = { let z = mk(); st(cell2, Some(z)); if n == 0 then sz(z) else N(n - 1) }', 'show(N(1))'),
  >     ('N(x, n) = if n == 0 then r(x) else N(x, n - 1)', 'show(N(2147483647, 2) + 1)'),
  >     ('N(n) = { let a = g(cell); sz(n) + M(1) }', 'show(N(1))'),
  > ]
  > 
  > # 世界 data: レコードとヴァリアントの行を持つ、一般化しない束縛を共有する
  > DATA_PRE = '''let getx[R, T](t: {x: T extends R}): T = t.x
  > let both[R](a: {extends R}, b: {extends R}): {extends R} = a
  > let isK[R](v: #K | R): Int32 = v match { case #K => 1 case _ => 2 }
  > let cbr[E2, R, T](t: {x: T extends R}, f: () => Unit @ E2): {x: T extends R} @ E2 = { f(); t }
  > '''
  > D_F = [
  >     ('let N() = w({x = 2147483647})', 'show(N() + 1)'),
  >     ('let N() = w({x = 1i64, y = 1})', 'show(N())'),
  >     ('let N(t) = w(t)', 'show(N({x = 2147483647}) + 1)'),
  >     ('let N(t: {x: Int64, y: Int32}): Int64 = w(t)', 'show(N({x = 5, y = 1}))'),
  >     ('let N() = d({x = 2147483647}).x', 'show(N() + 1)'),
  >     ('let N() = getx(d({x = 1i64, z = "s"}))', 'show(N())'),
  >     ('let N() = both(d({x = mk()}), {x = 1}).x', 'show(sz(N()))'),
  >     ('let N() = same(rc.x, Some(mk()))', 'show(N() match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N() = rc.x match { case Some(v) => v case None => 2147483647 }', 'show(N() + 1)'),
  >     ('let N(x: Int64) = same(rc, {x = Some(x)})', 'show(N(1i64).x match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N() = isK(dv(#K))', 'show(N())'),
  >     ('let N() = dv(#J(2147483647)) match { case #J(n) => n + 1 case #K => 0 }', 'show(N())'),
  >     ('let N() = cbr(d({x = 1}), fn() => ()).x', 'show(N() + 2147483647)'),
  >     ('let N() = vv(#K)', 'show(N())'),
  >     ('let N() = vv(#L(1i64))', 'show(N())'),
  >     ('let N(f: () => Unit @ A): Int64 @ A = cbr(d({x = 1}), f).x', 'show(N(fn() => { perform A.opa(); () }) handle { case opa() => resume("h") })'),
  >     ('let N() = getx(cbr({x = w({x = 2147483647})}, fn() => ())) + 1', 'show(N())'),
  > ]
  > D_V = [
  >     ('let N = w({x = 2147483647})', 'show(N + 1)'),
  >     ('let N: Int64 = w({x = 2})', 'show(N)'),
  >     ('let N = d({x = 1, y = 2})', 'show(N.x + 2147483647)'),
  >     ('let N = same(rc.x, Some(1i64))', 'show(N match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N = dv(#J(1))', 'show(N match { case #J(n) => n + 2147483647 case #K => 0 })'),
  >     ('let N = fn(t) => w(t)', 'show(N({x = 2147483647}) + 1)'),
  >     ('let N = (w, {x = 1})', 'show(N match { case (f, t) => f(t) + 2147483647 })'),
  >     ('let N = vv(#K)', 'show(N)'),
  >     ('let N = getx(rc)', 'show(N match { case Some(v) => sz(v) case None => 0 })'),
  >     ('let N = {x = w({x = mk()}), y = 1}', 'show(sz(N.x))'),
  > ]
  > D_C = [
  >     ('N(n: Int32): Int32 @ {} = w({x = n}) + M(n)', 'show(N(1))'),
  >     ('N(n: Int64): Int64 @ {} = w({x = n, y = 1})', 'show(N(5))'),
  >     ('N(n: Int32): String @ {} = { let a = d({x = 2147483647}); show(a.x + 1) }', 'N(0)'),
  >     ('N(n: Int32): Option[Int64] @ {} = if n <= 0 then rc.x else None', 'show(N(1) match { case Some(v) => sz(v) case None => 0 })'),
  >     ('N(n: Int32): Int32 @ {} = vv(#K) + M(1)', 'show(N(0))'),
  > ]
  > D_I = [
  >     ('N(t, n) = if n == 0 then w(t) else N(t, n - 1)', 'show(N({x = 2147483647}, 2) + 1)'),
  >     ('N(n) = { let a = d({x = n}); sz(a.x) + M(1) }', 'show(N(1))'),
  >     ('N(n) = if n == 0 then (rc.x match { case Some(v) => v case None => 2147483647 }) else N(n - 1)', 'show(N(1) + 1)'),
  >     ('N(n) = { let z = mk(); let y = w({x = z}); if n == 0 then sz(y) else N(n - 1) }', 'show(N(1))'),
  >     ('N(v, n) = if n == 0 then vv(v) else N(v, n - 1)', 'show(N(#L(1), 1))'),
  > ]
  > 
  > # 世界ごとの、一般化しない束縛(名前, 初期化の式)
  > WEAK = {
  >     'orig': [('r', 'idf(fn(k) => k)'), ('r2', 'idf(fn(k) => k)'), ('o', 'idf(None)')],
  >     'rows': [('p', 'idf(fn() => ())'), ('q', 'idf(fn() => ())'), ('u', 'idf(fn() => ())'), ('c', 'idf(fn(y) => y)'), ('o', 'idf(None)')],
  >     'rowsf': [('p', 'idf({go = fn() => ()})'), ('q', 'idf({go = fn() => ()})'), ('u', 'idf({go = fn() => ()})'), ('c', 'idf(fn(y) => y)'), ('o', 'idf(None)')],
  >     'rowsh': [('hc', 'Ref.new(())'), ('p', 'idf(fn() => Ref.set(hc, ()))'), ('q', 'idf(fn() => Ref.set(hc, ()))'), ('u', 'idf(fn() => Ref.set(hc, ()))'), ('c', 'idf(fn(y) => y)'), ('o', 'idf(None)')],
  >     'heap': [('cell', 'Ref.new(None)'), ('cell2', 'Ref.new(None)'), ('g', 'idf(fn(c) => Ref.get(c))'), ('st', 'idf(fn(c, v) => Ref.set(c, v))'), ('r', 'idf(fn(k) => k)')],
  >     'data': [('w', 'idf(fn(t) => t.x)'), ('d', 'idf(fn(t) => t)'), ('rc', 'idf({x = None})'), ('dv', 'idf(fn(t) => t)'), ('vv', 'idf(fn(v) => v match { case #K => 1 case _ => 2 })')],
  > }
  > def extra(world, i):
  >     # 世界ごとの、前に置く宣言
  >     return {'orig': '', 'heap': HEAP_PRE, 'data': DATA_PRE}[world] if world not in ROWS else ROWS_PRE + ties(i)
  > 
  > def indent(s, pad): return s.replace('\n', '\n' + pad)
  > def echo(uses, pad=''): return ''.join(f'{pad}echoln({u})\n' for u in uses if u)
  > def lets(weak, pad=''):
  >     return ''.join(f'{pad}let {n}{": " + a if a else ""} = {e}\n' for n, e, a in weak)
  > def params(weak): return ', '.join(f'{n}{": " + a if a else ""}' for n, _, a in weak)
  > def args(weak): return ', '.join(re.sub(r'^idf\((.*)\)$', r'\1', e) for _, e, _ in weak)
  > # 並べ替える部分 body と、結果を見る式 uses を、文脈に置く。weak は (名前, 初期化の式, 注釈)
  > def top(weak, body, uses): return lets(weak) + body + '\n' + echo(uses)
  > def block(weak, body, uses):
  >     return 'let main() = {\n' + lets(weak, '  ') + '  ' + indent(body, '  ') + '\n' + echo(uses, '  ') + '}\nmain()\n'
  > def outerblock(weak, body, uses):
  >     # 束縛はトップレベル、文はブロックの中
  >     return lets(weak) + 'let main() = {\n  ' + indent(body, '  ') + '\n' + echo(uses, '  ') + '}\nmain()\n'
  > def param(weak, body, uses):
  >     return f'let outer({params(weak)}) = {{\n  ' + indent(body, '  ') + '\n' + echo(uses, '  ') + f'}}\nouter({args(weak)})\n'
  > def lam(weak, body, uses):
  >     return (f'let main() = {{\n  let h = fn({params(weak)}) => {{\n    ' + indent(body, '    ') + '\n' + echo(uses, '    ')
  >             + f'  }}\n  h({args(weak)})\n}}\nmain()\n')
  > def pat(weak, body, uses):
  >     return (f'let main() = idf(({args(weak)})) match {{\n  case ({", ".join(n for n, _, _ in weak)}) => {{\n    '
  >             + indent(body, '    ') + '\n' + echo(uses, '    ') + '  }\n}\nmain()\n')
  > def module(weak, body, uses):
  >     us = [u for u in uses if u]
  >     vals = ''.join(f'  let u{i} = {u}\n' for i, u in enumerate(us))
  >     return lets(weak) + 'module Q {\n  ' + indent(body, '  ') + '\n' + vals + '  pub let out(): String = ' + ' + "|" + '.join([f'u{i}' for i in range(len(us))] + ['""']) + '\n}\necholn(Q.out())\n'
  > def runblock(weak, body, uses):
  >     return 'let main() = run h {\n' + lets(weak, '  ') + '  ' + indent(body, '  ') + '\n' + echo(uses, '  ') + '}\nmain()\n'
  > def runlam(weak, body, uses):
  >     return (f'let main() = run h {{\n  let k0 = fn({params(weak)}) => {{\n    ' + indent(body, '    ') + '\n' + echo(uses, '    ')
  >             + f'  }}\n  k0({args(weak)})\n}}\nmain()\n')
  > def runpat(weak, body, uses):
  >     return (f'let main() = run h {{ ({args(weak)}) match {{\n  case ({", ".join(n for n, _, _ in weak)}) => {{\n    '
  >             + indent(body, '    ') + '\n' + echo(uses, '    ') + '  }\n} }\nmain()\n')
  > CTX = {'orig': [top, block, param, module, lam, pat, outerblock], 'rows': [top, block, param, module, lam, pat, outerblock],
  >        'heap': [runblock, runlam, runpat], 'data': [top, block, param, module, lam, pat, outerblock]}
  > CTX['rowsf'] = CTX['rows']
  > CTX['rowsh'] = [runblock]
  > ROWS = ('rows', 'rowsf', 'rowsh')
  > WORLDS = ['rowsh', 'rows', 'rows', 'rowsf', 'rows', 'orig', 'heap', 'data', 'rowsf', 'heap', 'data']
  > if TIED: WORLDS = [w for w in WORLDS if w in ROWS]  # tie を宣言する世界だけ
  > 
  > def shares(world, texts):
  >     # 2 つ以上の文か束縛が、同じ束縛を使うか
  >     return any(sum(bool(re.search(rf'\b{w}\b', t)) for t in texts) > 1 for w, _ in WEAK[world])
  > 
  > def carriers(r, world, text):
  >     # @P、@Q を p、q、u のどれかにする。rowsf ではフィールドの選択にする
  >     names = ['p', 'q', 'u'] if r.below(4) == 0 else ['p', 'q']
  >     a = r.pick(names); b = r.pick([n for n in names if n != a])
  >     f = '.go' if world == 'rowsf' else ''
  >     return text.replace('@P', a + f).replace('@Q', b + f)
  > 
  > def annotate(r, world, ctx):
  >     # rows の世界では、4 つに 1 つ、p か q に閉じた行の注釈を付ける。パターンの変数には書けない
  >     weak = [(n, e, None) for n, e in WEAK[world]]
  >     if world not in ROWS or ctx in (pat,) or r.below(4) != 0: return weak
  >     t = r.pick(['() => Unit @ {}', '() => Unit'])
  >     if world == 'rowsh': t = '() => Unit @ Heap[h]'
  >     if world == 'rowsf': t = '{go: ' + t + '}'
  >     k = r.pick(['p', 'q'])
  >     return [(n, e, t if n == k else None) for n, e, _ in weak]
  > 
  > def heapify(world, text):
  >     # rowsh では、p、q、u が Heap[h] を起こす。閉じた行の関数も、Heap[h] を起こすものにする
  >     return text.replace('mk0()', 'mkh(hc)') if world == 'rowsh' and text else text
  > 
  > def stmt(r, world, rec=None):
  >     if world in ROWS:
  >         t, u = rows_stmt(r, rec)
  >         return heapify(world, carriers(r, world, t)), (carriers(r, world, u) if u else None)
  >     pools = {'orig': (O_F, O_V, O_C, O_I), 'heap': (H_F, H_V, H_C, H_I), 'data': (D_F, D_V, D_C, D_I)}[world]
  >     if rec: return r.pick(pools[2] if rec == 'C' else pools[3])
  >     return r.pick(r.pick(pools[:2]))
  > 
  > def fixed(world, text, P, Q):
  >     f = '.go' if world == 'rowsf' else ''
  >     return text.replace('@P', P + f).replace('@Q', Q + f) if text else None
  > 
  > def wrap(r, e, rec):
  >     # 行を動かす式 e を、文か再帰群の束縛にする
  >     if rec == 'C': return r.pick([(f'N(n: Int32): Int32 @ {{}} = {{ {e}; M(n) }}', 'show(N(1))'), (f'N(n: Int32): Int32 = {{ {e}; M(n) }}', 'show(N(1))')])
  >     if rec == 'I': return (f'N(n) = {{ {e}; if n <= 0 then 0 else N(n - 1) + M(1) }}', 'show(N(1))')
  >     return r.pick([(f'let N() = {e}', None), (f'let N = {e}', None), (e, None)])
  > 
  > def skeleton(r, world, rec=False):
  >     # p と q の行を共有する文、p の行を閉じる文、q を tie に 2 回渡して値の型を見る文の並び。
  >     # 式の形と、p、q、u の割り当てを乱数で選ぶ。(文の並び, 入れ替える位置) を返す
  >     P, Q = r.pick([('p', 'q'), ('q', 'p'), ('p', 'u'), ('u', 'q')])
  >     lo, hi, proj = r.pick(TIES)
  >     pa = proj.replace('V', 'a')
  >     kinds = [r.pick(['C', 'I']) for _ in range(3)] if rec else [None] * 3
  >     sh, cl = wrap(r, r.pick(SHARE), kinds[0]), wrap(r, r.pick(CLOSE), kinds[1])
  >     if rec:
  >         tie = r.pick([(f'N(n: Int32): Int32 @ {{}} = {{ let a = {lo}; let b = {hi}; if n <= 0 then sz({pa}) else M(n) }}', 'show(N(0))'),
  >                       (f'N(n) = {{ let a = {lo}; let b = {hi}; if n <= 0 then show({pa} + 1) else N(n - 1) }}', 'N(1)')])
  >     else:
  >         tie = r.pick([(f'let N() = {{ let a = {lo}; let b = {hi}; {pa} + 1 }}', 'show(N())'),
  >                       (f'let N() = {{ let b = {hi}; let a = {lo}; sz({pa}) }}', 'show(N())')])
  >     core = [tuple(heapify(world, fixed(world, x, P, Q)) for x in st) for st in (sh, cl, tie)]
  >     if rec: return core, 0
  >     pre = [stmt(r, world) for _ in range(r.below(2))]
  >     post = [stmt(r, world) for _ in range(r.below(2))]
  >     # 入れ替えるのは、共有と閉じる文(3 つに 2 つ)か、閉じる文と tie の文
  >     return pre + core + post, len(pre) + (0 if r.below(3) < 2 else 1)
  > 
  > def rename(sts):
  >     body = [re.sub(r'\bM\b', 'n0', re.sub(r'\bN\b', f'n{j}', t)) for j, (t, _) in enumerate(sts)]
  >     uses = [re.sub(r'\bN\b', f'n{j}', u) if u else None for j, (_, u) in enumerate(sts)]
  >     return body, uses
  > 
  > def usable(ctx, body):
  >     # module の中には式文を書けない
  >     return not (ctx is module and any(not b.startswith('let ') for b in body))
  > 
  > # p、q、u を呼ぶ式(OTHER の @P()、app(@P)、c(@P)())
  > CALLS = r'\b[pqu]\(\)|\bapp\([pqu]\)|\bc\([pqu]\)\(\)'
  > 
  > def adjacent(r, i):
  >     world = WORLDS[r.below(len(WORLDS))]
  >     ctx = r.pick(CTX[world])
  >     while True:
  >         # 2〜4 個の文を並べ、隣り合う 2 つを入れ替える
  >         if world in ROWS and r.below(2) == 0: sts, k = skeleton(r, world)
  >         else:
  >             sts = [stmt(r, world) for _ in range(2 + r.below(3))]
  >             k = r.below(len(sts) - 1)
  >         body, uses = rename(sts)
  >         # §18.2 の条件 3: 入れ替える 2 つの文がどちらも評価されるとき、エフェクトを起こす組は使わない。
  >         # heap では、共有する束縛が Ref かそれを読み書きする関数なので、どちらも Ref の cell を読み書きする組である。
  >         # rowsh では、p、q、u を呼ぶと Heap[h] が起きるので、どちらかが p、q、u を呼ぶ組である
  >         ran = [not re.match(r'let (rec )?n\d+[(\[]', body[j]) for j in (k, k + 1)]
  >         evals = [ran[j - k] and 'cell' in body[j] for j in (k, k + 1)]
  >         calls = world == 'rowsh' and all(ran) and any(re.search(CALLS, body[j]) for j in (k, k + 1))
  >         if shares(world, [body[k], body[k + 1]]) and usable(ctx, body) and not all(evals) and not calls: break
  >     if not any(uses): uses[0] = '"end"'
  >     weak = annotate(r, world, ctx)
  >     swapped = body[:k] + [body[k + 1], body[k]] + body[k + 2:]
  >     return [PRE + extra(world, i) + ctx(weak, '\n'.join(b), uses) for b in (body, swapped)]
  > 
  > def recursive(r, i):
  >     world = WORLDS[r.below(len(WORLDS))]
  >     ctx = r.pick(CTX[world])
  >     while True:
  >         # 1 つは必ず完全なシグネチャを持つ (Int32) => Int32 の束縛にし、残りの 2 つ以上は一般化しない束縛を共有する
  >         if world in ROWS and r.below(2) == 0: ms = [BASE] + skeleton(r, world, True)[0]
  >         else: ms = [BASE] + [stmt(r, world, r.pick(['C', 'I'])) for _ in range(2 + r.below(2))]
  >         if shares(world, [t for t, _ in ms]): break
  >     if world == 'orig' and i == 0: ms = [BASE, PURE, EFFECT]  # 順序で受理が変わる例
  >     body, uses = rename(ms)
  >     weak = annotate(r, world, ctx)
  >     orders = list(itertools.permutations(body))
  >     if len(orders) > 4:
  >         k = 1 + r.below(len(orders) - 3)
  >         orders = [orders[0], orders[k], orders[k + 1], orders[-1]]
  >     return [PRE + extra(world, i) + ctx(weak, 'let rec ' + '\nand '.join(o), uses) for o in orders]
  > 
  > # 決まった形の組。形(世界, 文脈, 共有する文, 閉じる文, tie に渡す式)と tie の呼び方の組み合わせを、すべて作る
  > SHAPES = [
  >     ('heap_base', 'rows', top, 'let s1() = same(p, q)', 'let s2() = same(Some(mk0()), Some(p))', 'q'),
  >     ('rec_base', 'rowsf', top, 'let s1() = same2(p.go, q.go)', 'let s2() = same(Some(mk0()), Some(p.go))', 'q.go'),
  >     ('loclet', 'rows', block, 'same(p, q)', 'same(Some(mk0()), Some(p))', 'q'),
  >     ('lamdir', 'rows', lam, 'same(p, q)', 'same(Some(mk0()), Some(p))', 'q'),
  >     ('patdir', 'rows', pat, 'same(p, q)', 'same(Some(mk0()), Some(p))', 'q'),
  >     ('lamrec', 'rowsf', lam, 'same2(p.go, q.go)', 'same(Some(mk0()), Some(p.go))', 'q.go'),
  >     ('param', 'rows', param, 'same(p, q)', 'same(Some(mk0()), Some(p))', 'q'),
  >     ('t2', 'rows', top, 'let s1() = c(mk0())', 'let s2() = c(q)', 'q'),
  >     ('t2blk', 'rows', lam, 'c(mk0())', 'c(q)', 'q'),
  >     ('same2', 'rows', top, 'let s1() = same2(p, q)', 'let s2() = same(Some(mk0()), Some(p))', 'q'),
  >     ('recgrp', 'rows', top, None, None, 'q'),
  >     ('heaprun', 'rowsh', runblock, 'same(p, q)', 'same(Some(mkh(hc)), Some(p))', 'q'),
  > ]
  > def named():
  >     out = []
  >     for name, world, ctx, s1, s2, qe in SHAPES:
  >         for lo, hi, proj in TIES:
  >             lo, hi = (x.replace('@Q', qe).replace('@P', qe.replace('q', 'p')) for x in (lo, hi))
  >             t = f'let t() = {{ let a = {lo}; let b = {hi}; {proj.replace("V", "a")} + 1 }}'
  >             weak = [(n, e, None) for n, e in WEAK[world]]
  >             if name == 'recgrp':
  >                 g = ['s1(n: Int32): Int32 @ {} = { same(p, q); n }', 's2(n: Int32): Int32 @ {} = { same(Some(mk0()), Some(p)); n }']
  >                 bodies = ['let rec ' + '\nand '.join(o) + '\n' + t for o in (g, g[::-1])]
  >             else:
  >                 bodies = [a + '\n' + b + '\n' + t for a, b in ((s1, s2), (s2, s1))]
  >             out.append([PRE + extra(world, len(out)) + ctx(weak, b, ['show(t())']) for b in bodies])
  >     return out
  > 
  > kind = ARGS[0]
  > if kind == 'named': groups = named()
  > else:
  >     r = Rng(int(ARGS[1]))
  >     groups = [{'adj': adjacent, 'rec': recursive}[kind](r, i) for i in range(int(ARGS[2]))]
  > for i, g in enumerate(groups):
  >     for j, text in enumerate(g):
  >         open(f'g{i}_{j}.kel', 'w').write(text)
  > PY

run KIND [SEED N] [kind] は、組ごとに、受理された出力がすべて同じことを確かめる。
作った組、すべての順序で受理された組、一部の順序だけで受理された組、どの順序でも拒否された組の数を書く。
拒否されたプログラムの診断は、位置を除いて errs に集める。
型検査の受理の範囲を変えると、この数も変わる:

  $ run() {
  >   python3 reorder2.py "$@"
  >   n=0 all=0 some=0 none=0
  >   rm -f errs
  >   while [ -f g${n}_0.kel ]; do
  >     yes=0 no=0
  >     rm -f first
  >     for f in g${n}_*.kel; do
  >       if diktor $f > out 2> err; then
  >         yes=$((yes + 1))
  >         [ -f first ] || cp out first
  >         cmp -s first out || { echo "$f の出力が違う"; cat first out; }
  >       else
  >         grep -q 型エラー err || cat err
  >         sed -n '1s/^[^ ]* [^ ]* //p' err >> errs
  >         no=$((no + 1))
  >       fi
  >     done
  >     rm -f g${n}_*.kel
  >     if [ $no = 0 ]; then all=$((all + 1)); elif [ $yes = 0 ]; then none=$((none + 1)); else some=$((some + 1)); fi
  >     n=$((n + 1))
  >   done
  >   echo "$*: 組 $n、すべて $all、一部 $some、なし $none"
  > }

決まった形の組。p と q の行を共有する文と、p の行を閉じる文を入れ替え、q を tie に渡して値の型を見る。
12 の形(トップレベル、ブロック、無名関数の引数、パターンの変数、関数の引数、再帰群、run の中など)と、
tie の 15 の呼び方の、すべての組み合わせである:

  $ run named
  named: 組 180、すべて 180、一部 0、なし 0

隣り合う文と、再帰群:

  $ for s in 1 2; do run adj $s 150; run rec $s 60; done
  adj 1 150: 組 150、すべて 113、一部 3、なし 34
  rec 1 60: 組 60、すべて 48、一部 4、なし 8
  adj 2 150: 組 150、すべて 116、一部 3、なし 31
  rec 2 60: 組 60、すべて 46、一部 7、なし 7

kind を付けると、tie を、1 つの型パラメータを値の型とリージョンかエフェクト行の両方に使う形にする。
この形の関数を通すと、行を共有するかどうかが順序で変わる束縛から、結果の型まで順序で変わりうるが、
カインドが合わないので、tie の宣言が型エラーになり、どの順序のプログラムも拒否される(§3.2)。
先頭に置く tie を 6 つの形から順に選ぶので、診断は形ごとに分かれる:

  $ run named kind
  named kind: 組 180、すべて 0、一部 0、なし 180
  $ LC_ALL=C sort errs | uniq -c | sed 's/^ *//'
  60 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
  60 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  60 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  60 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  120 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E2
  $ run adj 1 12 kind
  adj 1 12 kind: 組 12、すべて 0、一部 0、なし 12
  $ run rec 1 6 kind
  rec 1 6 kind: 組 6、すべて 0、一部 0、なし 6
