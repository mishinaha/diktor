カインドの循環の検査のテストである。
型パラメータのカインドは、使われた位置から単一化で決める(§3.2)。
カインド変数をリンクする前に、相手のカインドの中にその変数が現れないことを確かめる。
現れるときは、カインドが有限に決まらないので、位置の付いた型エラーにする。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

定義域の側の循環である。型パラメータを自分自身に適用すると、X のカインド k が [k] Type になる。

newtype のフィールド:

  $ cat > kc1.kel <<'KEL'
  > newtype N[X] = MkN(X[X])
  > KEL
  $ diktor --type-check kc1.kel
  ! kc1.kel:1:20: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

let の型パラメータ:

  $ cat > kc2.kel <<'KEL'
  > let f[X](x: X[X]): Int32 = 0
  > KEL
  $ diktor --type-check kc2.kel
  ! kc2.kel:1:13: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

2 つの型パラメータを互いに適用する形:

  $ cat > kc3.kel <<'KEL'
  > newtype M[F, G] = MkM(F[G], G[F])
  > KEL
  $ diktor --type-check kc3.kel
  ! kc3.kel:1:29: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

別の宣言を経由する形。先に宣言した型構成子に、同じ型パラメータを 2 つの位置で渡す:

  $ cat > kc4.kel <<'KEL'
  > newtype B[F, G] = MkB(F[G])
  > newtype C[X] = MkC(B[X, X])
  > KEL
  $ diktor --type-check kc4.kel
  ! kc4.kel:2:20: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

宣言の順を逆にしても拒否する。診断は、後の宣言の適用を指す:

  $ cat > kc5.kel <<'KEL'
  > newtype C[X] = MkC(B[X, X])
  > newtype B[F, G] = MkB(F[G])
  > KEL
  $ diktor --type-check kc5.kel
  ! kc5.kel:2:23: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

型エイリアスの本体の循環は、既定化の後の検査が通常のカインドの不一致として報告する:

  $ cat > kc6.kel <<'KEL'
  > type A[X] = X[X]
  > KEL
  $ diktor --type-check kc6.kel
  ! kc6.kel:1:13: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが ς1 は [_] Type です
  [1]

クラスのメソッドの型パラメータ:

  $ cat > kc7.kel <<'KEL'
  > type class C[T] {
  >   val m[X]: (T, X[X]) => Int32
  > }
  > KEL
  $ diktor --type-check kc7.kel
  ! kc7.kel:2:17: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

インスタンスのメソッドの型パラメータ:

  $ cat > kc8.kel <<'KEL'
  > type class C[T] {
  >   val m[X]: (T, X) => Int32
  > }
  > type instance C[Int32] { let m[Y](a, b: Y[Y]) = 0 }
  > KEL
  $ diktor --type-check kc8.kel
  ! kc8.kel:4:41: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

extern の型パラメータ:

  $ cat > kc9.kel <<'KEL'
  > extern "prim" let foo[X](x: X[X]): Int32
  > KEL
  $ diktor --type-check kc9.kel
  ! kc9.kel:1:29: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

局所の let。エラーの前の行は出力する:

  $ cat > kc10.kel <<'KEL'
  > let y = 1
  > let g(u: Int32): Int32 = {
  >   let f[X](x: X[X]): Int32 = 0
  >   1
  > }
  > KEL
  $ diktor --type-check kc10.kel
  y : Int32
  ! kc10.kel:3:15: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

module の中の宣言:

  $ cat > kc11.kel <<'KEL'
  > module M {
  >   pub newtype N[X] = MkN(X[X])
  > }
  > KEL
  $ diktor --type-check kc11.kel
  ! kc11.kel:2:26: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

値域の側の循環である。適用の結果のカインドが、適用した型構成子のカインド自身になる。

newtype が自分自身を参照する形:

  $ cat > kc12.kel <<'KEL'
  > newtype Q[F, G] = MkQ(Q[F[G], G])
  > KEL
  $ diktor --type-check kc12.kel
  ! kc12.kel:1:23: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

相互に参照する 2 つの newtype:

  $ cat > kc13.kel <<'KEL'
  > newtype Q[F, G] = MkQ(R[F[G], G])
  > newtype R[F, G] = MkR(Q[F, G], F[G])
  > KEL
  $ diktor --type-check kc13.kel
  ! kc13.kel:2:23: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

let の型パラメータ:

  $ cat > kc14.kel <<'KEL'
  > let f[X, Y, Z](p: Z[X], q: Z[X[Y]]): Int32 = 0
  > KEL
  $ diktor --type-check kc14.kel
  ! kc14.kel:1:28: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

型エイリアスでは、通常のカインドの不一致になる:

  $ cat > kc15.kel <<'KEL'
  > type T[F, G] = (T[F[G], G], Int32)
  > KEL
  $ diktor --type-check kc15.kel
  ! kc15.kel:1:17: 型エラー: 型エイリアス T の型引数のカインドが一致しません: [_] Type を期待しましたが ς1[ς2] は Type です
  [1]

実行では、初期化を始める前に型エラーで終了する。before は出力しない:

  $ cat > kc16.kel <<'KEL'
  > echoln("before")
  > newtype N[X] = MkN(X[X])
  > echoln("after")
  > KEL
  $ diktor kc16.kel
  ! kc16.kel:2:20: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

対話的な実行は、循環を拒否した後も、続く入力を処理する:

  $ cat > kc17.txt <<'IN'
  > let y = 1
  > newtype N[X] = MkN(X[X])
  > newtype Q[F, G] = MkQ(Q[F[G], G])
  > echoln(show(y))
  > IN
  $ diktor --repl < kc17.txt
  y : Int32 = 1
  ! <stdin>:2:20: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  ! <stdin>:3:23: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  1

別の宣言が先にカインドを決めると、循環に当たらずに通常の型エラーになる。A が B の F と G のカインドを同じにし、
U が G のカインドを Type に決めるので、B の本体の F[G] が拒否される:

  $ cat > kc18.kel <<'KEL'
  > newtype A[X] = MkA(B[X, X])
  > type U[Y] = B[Y, Int32]
  > newtype B[F, G] = MkB(F[G])
  > KEL
  $ diktor --type-check kc18.kel
  ! kc18.kel:3:23: 型エラー: 型構成子ではない型に型引数が適用されています
  [1]

宣言を前もって読む段階は、循環に当たっても報告せずに先へ進む。次の例では、A の本体がその段階で循環に当たる。
その後で U が G のカインドを Type に決めるので、宣言を順に検査する段階は、A の B[X, X] を通常のカインドの不一致として報告する。
U がなければ、同じ位置で循環を報告する(kc4):

  $ cat > kc23.kel <<'KEL'
  > newtype B[F, G] = MkB(F[G])
  > newtype A[X] = MkA(B[X, X])
  > type U[Y] = B[Y, Int32]
  > KEL
  $ diktor --type-check kc23.kel
  ! kc23.kel:2:20: 型エラー: 型構成子 B の第2引数のカインドが一致しません: Type を期待しましたが F は [_] Type です
  [1]

注釈が完全な let が循環を含むと、そのシグネチャは前もって登録されない。前方から参照する束縛が、先に未束縛の変数を報告する:

  $ cat > kc19.kel <<'KEL'
  > let g(): Int32 = f(1)
  > let f[X](x: X[X]): Int32 @ {} = 0
  > KEL
  $ diktor --type-check kc19.kel
  ! kc19.kel:1:18: 型エラー: 未束縛の変数: f
  [1]

参照がなければ、循環を含む束縛そのものを報告する:

  $ cat > kc20.kel <<'KEL'
  > let g(u: Int32): Int32 @ {} = h(u)
  > let f[X](x: X[X]): Int32 @ {} = 0
  > let h(u: Int32): Int32 @ {} = u
  > KEL
  $ diktor --type-check kc20.kel
  g : (Int32) => Int32 @ {}
  ! kc20.kel:2:13: 型エラー: カインドの occurs check に失敗しました(無限カインドが発生します)
  [1]

循環にならない形は、これまでどおりに扱う。

入れ子の適用は、カインドが有限に決まるので受理する:

  $ cat > kc21.kel <<'KEL'
  > newtype N[X, Y] = MkN(X[Y[X]])
  > newtype P[X, Y] = MkP(X[Y], Y[X[Y]])
  > KEL
  $ diktor --type-check kc21.kel

カインドを注釈した型パラメータの自己適用は、通常のカインドの不一致である:

  $ cat > kc22.kel <<'KEL'
  > newtype H[F[_]] = MkH(F[F])
  > KEL
  $ diktor --type-check kc22.kel
  ! kc22.kel:1:23: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが F は [_] Type です
  [1]
