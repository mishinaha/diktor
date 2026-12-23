1 個の型パラメータのリストに、同じ名前を 2 回書いた宣言は型エラーになる(LangSpec §3.2)。位置は 2 個目の名前である。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

トップレベルの関数。前後の宣言の本体の型エラーや、同じ宣言のほかの型エラーより先に報告する:

  $ cat > let.kel <<'KEL'
  > let f[A, A](x: A): A = x
  > KEL
  $ diktor let.kel; echo "exit: $?"
  ! let.kel:1:10: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > order.kel <<'KEL'
  > let g(x: Int32): String = x
  > let f[A: Bogus, B, A](x: Missing): A @ {} = 1
  > newtype T = MkT(Missing)
  > KEL
  $ diktor order.kel; echo "exit: $?"
  ! order.kel:2:20: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1

3 個以上の重複では、最初に見つかった 2 個目の名前を指す:

  $ cat > three.kel <<'KEL'
  > let f[A, A, A](x: A): A = x
  > KEL
  $ diktor three.kel; echo "exit: $?"
  ! three.kel:1:10: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > nested.kel <<'KEL'
  > let f[A, B, B, A](x: A): A = x
  > KEL
  $ diktor nested.kel; echo "exit: $?"
  ! nested.kel:1:13: 型エラー: 型パラメータ B が二重に宣言されています
  exit: 1

制約、`[_]`、カインドの注釈が違っても重複である。小文字の名前でも同じである:

  $ cat > cls1.kel <<'KEL'
  > let f[A: Show, A](x: A): String = show(x)
  > KEL
  $ diktor cls1.kel; echo "exit: $?"
  ! cls1.kel:1:16: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > hkt.kel <<'KEL'
  > let f[F[_], F[_]](x: F[Int32]): Int32 = 1
  > KEL
  $ diktor hkt.kel; echo "exit: $?"
  ! hkt.kel:1:13: 型エラー: 型パラメータ F が二重に宣言されています
  exit: 1
  $ cat > hkt2.kel <<'KEL'
  > let f[F, F[_]](x: F[Int32]): Int32 = 1
  > KEL
  $ diktor hkt2.kel; echo "exit: $?"
  ! hkt2.kel:1:10: 型エラー: 型パラメータ F が二重に宣言されています
  exit: 1
  $ cat > kind.kel <<'KEL'
  > let f[E, E: EffectRow](g: () => Int32 @ E): Int32 @ E = g()
  > KEL
  $ diktor kind.kel; echo "exit: $?"
  ! kind.kel:1:10: 型エラー: 型パラメータ E が二重に宣言されています
  exit: 1
  $ cat > region.kel <<'KEL'
  > let f[h, h](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > KEL
  $ diktor region.kel; echo "exit: $?"
  ! region.kel:1:10: 型エラー: 型パラメータ h が二重に宣言されています
  exit: 1

大文字と小文字だけが違う名前は、別の名前である:

  $ cat > case.kel <<'KEL'
  > let f[a, A](x: a, y: A): a = x
  > echoln(show(f(1, "s")))
  > KEL
  $ diktor case.kel; echo "exit: $?"
  1
  exit: 0

トップレベルの再帰群。後ろの束縛のリストも調べる:

  $ cat > rec.kel <<'KEL'
  > let rec f[A](x: A): A @ {} = g(x)
  > and g[B, B](x: B): B @ {} = f(x)
  > KEL
  $ diktor rec.kel; echo "exit: $?"
  ! rec.kel:2:10: 型エラー: 型パラメータ B が二重に宣言されています
  exit: 1

局所の関数と、局所の再帰群。使わない関数でも報告する。再帰群の束縛の名前の重複より先に報告する:

  $ cat > local.kel <<'KEL'
  > let f(n: Int32): Int32 = {
  >   let g[A, A](x: A): A = x
  >   n
  > }
  > KEL
  $ diktor local.kel; echo "exit: $?"
  ! local.kel:2:12: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > localrec.kel <<'KEL'
  > let f(n: Int32): Int32 = {
  >   let rec g(x: Int32): Int32 = x
  >   and g[A, A](x: A): A = x
  >   n
  > }
  > KEL
  $ diktor localrec.kel; echo "exit: $?"
  ! localrec.kel:3:12: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > lambda.kel <<'KEL'
  > let f = fn(n) => { let g[A, A](x: A): A = x; n + 1 }
  > KEL
  $ diktor lambda.kel; echo "exit: $?"
  ! lambda.kel:1:29: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1

モジュールの中の関数と型:

  $ cat > mod.kel <<'KEL'
  > module M {
  >   pub let f[A, A](x: A): A = x
  > }
  > KEL
  $ diktor mod.kel; echo "exit: $?"
  ! mod.kel:2:16: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > modty.kel <<'KEL'
  > module M {
  >   pub newtype T[A, A] = MkT(A)
  > }
  > KEL
  $ diktor modty.kel; echo "exit: $?"
  ! modty.kel:2:20: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1

`extern`:

  $ cat > ext.kel <<'KEL'
  > extern "prim" let __panic[A, A](msg: String): A
  > KEL
  $ diktor --no-prelude ext.kel; echo "exit: $?"
  ! ext.kel:1:30: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1

型クラスのメソッド:

  $ cat > method.kel <<'KEL'
  > type class C[A] { val m[B, B]: (A, B) => B }
  > KEL
  $ diktor method.kel; echo "exit: $?"
  ! method.kel:1:28: 型エラー: 型パラメータ B が二重に宣言されています
  exit: 1

インスタンスの前提と、インスタンスのメソッド。メソッドの本体の中の局所の関数も調べる:

  $ cat > premise.kel <<'KEL'
  > newtype P[A, B] = MkP(A, B)
  > type instance[A, A] Show[P[_, _]] { let show(x) = "p" }
  > KEL
  $ diktor premise.kel; echo "exit: $?"
  ! premise.kel:2:18: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > inst.kel <<'KEL'
  > type class C[A] { val m[B]: (A, B) => B }
  > type instance C[Int32] { let m[B, B](x: Int32, y: B): B = y }
  > KEL
  $ diktor inst.kel; echo "exit: $?"
  ! inst.kel:2:35: 型エラー: 型パラメータ B が二重に宣言されています
  exit: 1
  $ cat > instrec.kel <<'KEL'
  > type class C[A] { val m[B]: (A, B) => B }
  > type instance C[Int32] { let rec m[B, B](x: Int32, y: B): B = y }
  > KEL
  $ diktor instrec.kel; echo "exit: $?"
  ! instrec.kel:2:39: 型エラー: 型パラメータ B が二重に宣言されています
  exit: 1
  $ cat > instlocal.kel <<'KEL'
  > type class C[A] { val m: (A) => A }
  > type instance C[Int32] { let m(x) = { let g[B, B](y: B): B = y; g(x) } }
  > KEL
  $ diktor instlocal.kel; echo "exit: $?"
  ! instlocal.kel:2:48: 型エラー: 型パラメータ B が二重に宣言されています
  exit: 1

`newtype` と型エイリアス。使わなくても報告する:

  $ cat > nt.kel <<'KEL'
  > newtype F[A, A] = Mk(A)
  > KEL
  $ diktor nt.kel; echo "exit: $?"
  ! nt.kel:1:14: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > ntcls.kel <<'KEL'
  > newtype F[A: Show, A] = Mk(A)
  > KEL
  $ diktor ntcls.kel; echo "exit: $?"
  ! ntcls.kel:1:20: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > alias.kel <<'KEL'
  > type X[A, A] = A
  > KEL
  $ diktor alias.kel; echo "exit: $?"
  ! alias.kel:1:11: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1
  $ cat > aliasrow.kel <<'KEL'
  > type X[E: EffectRow, E: EffectRow]: EffectRow = {Console, extends E}
  > KEL
  $ diktor aliasrow.kel; echo "exit: $?"
  ! aliasrow.kel:1:22: 型エラー: 型パラメータ E が二重に宣言されています
  exit: 1

型クラスのパラメータと `effect` の型パラメータは、重複がなくても拒否されるので、その診断のままである:

  $ cat > classparam.kel <<'KEL'
  > type class C[A, A] { val m: (A) => A }
  > KEL
  $ diktor classparam.kel; echo "exit: $?"
  ! classparam.kel:1:1: 型エラー: type class のパラメータは1個です(多パラメータ型クラスは意図的に排除、sample.kel:356)
  exit: 1
  $ cat > effparam.kel <<'KEL'
  > effect E[A, A] = { op: (Int32) => Int32 }
  > KEL
  $ diktor effparam.kel; echo "exit: $?"
  ! effparam.kel:1:1: 型エラー: effect 宣言に型パラメータは書けません(LangSpec §13.1)
  exit: 1

外側と内側の別のリストには、同じ名前を書ける。内側のリストのスコープでは、その名前は内側の型パラメータを指す:

  $ cat > shadow.kel <<'KEL'
  > let f[A: Show](x: A): String = {
  >   let g[A](y: A): A = y
  >   let rec h[A](n: Int32, y: A): A = if n < 1 then y else h(n - 1, y)
  >   g(show(x)) + show(h(2, 3))
  > }
  > echoln(f(true))
  > KEL
  $ diktor shadow.kel; echo "exit: $?"
  true3
  exit: 0
  $ cat > shadow2.kel <<'KEL'
  > let f[A](x: A): A = {
  >   let g[A](y: A): A = x
  >   x
  > }
  > KEL
  $ diktor shadow2.kel; echo "exit: $?"
  ! shadow2.kel:2:7: 型エラー: 注釈された返り値型を満たしません(スコープ付きの型が一致しません: ς1 と ς2)
  exit: 1
  $ cat > shadow3.kel <<'KEL'
  > newtype P[A] = MkP(A)
  > type class C[X] { val m[B]: (X, B) => B }
  > type instance[A: Show] C[P[_]] { let m[A](x, y: A): A = y }
  > echoln(show(m(MkP("p"), 2)))
  > KEL
  $ diktor shadow3.kel; echo "exit: $?"
  2
  exit: 0

同じ再帰群の別の束縛や、別の宣言のリストにも、同じ名前を書ける:

  $ cat > sibling.kel <<'KEL'
  > newtype P[A] = MkP(A)
  > let rec f[A](n: Int32, x: A): A @ {} = if n < 1 then x else g(n - 1, x)
  > and g[A](n: Int32, x: A): A @ {} = f(n, x)
  > echoln(show(f(3, "s")))
  > KEL
  $ diktor sibling.kel; echo "exit: $?"
  s
  exit: 0

メソッドの型パラメータがクラスパラメータを隠すと、メソッドの型にクラスパラメータを書けないので、型エラーになる(§12.1):

  $ cat > classshadow.kel <<'KEL'
  > type class C[A] { val m[A]: (A) => A }
  > KEL
  $ diktor classshadow.kel; echo "exit: $?"
  ! classshadow.kel:1:29: 型エラー: メソッド m の型にクラスパラメータが現れません(どのインスタンスのメソッドかを型から決められません)
  exit: 1

対話的な実行で、重複のある宣言は受理されず、セッションは続く。同じ名前で宣言し直せる:

  $ diktor --repl <<'KEL'
  > let f[A, A](x: A): A @ {} = x
  > f(1)
  > let f[A](x: A): A @ {} = x
  > f(1)
  > newtype F[A, A] = Mk(A)
  > newtype F[A] = Mk(A)
  > Mk(2)
  > { let g[B, B](x: B): B = x; g(1) }
  > KEL
  ! <stdin>:1:10: 型エラー: 型パラメータ A が二重に宣言されています
  ! <stdin>:2:1: 型エラー: 未束縛の変数: f
  f : (A) => A @ {} = <fn>
  _ : Int32 = 1
  ! <stdin>:5:14: 型エラー: 型パラメータ A が二重に宣言されています
  _ : F[Int32] = Mk(2)
  ! <stdin>:8:12: 型エラー: 型パラメータ B が二重に宣言されています

クラスパラメータが 1 個でない型クラスでは、メソッドのリストに重複があっても、クラスパラメータの個数の診断を報告する:

  $ cat > classparam2.kel <<'KEL'
  > type class C[A, A] { val m[B, B]: (A, B) => A }
  > KEL
  $ diktor classparam2.kel; echo "exit: $?"
  ! classparam2.kel:1:1: 型エラー: type class のパラメータは1個です(多パラメータ型クラスは意図的に排除、sample.kel:356)
  exit: 1
