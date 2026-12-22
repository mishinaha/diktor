同時に束縛する形で、同じ名前を 2 回束縛できないことのテストである。
let rec の再帰群(LangSpec §6.3)と、インスタンスの本体のメソッド(§12.2)を扱う。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

再帰群の中で同じ名前を 2 回束縛すると型エラーになる。位置は 2 回目の束縛の名前である:

  $ cat > dup1.kel <<'KEL'
  > let rec f(): Int32 @ {} = 1
  > and f(): Int32 @ {} = 2
  > echoln(show(f()))
  > KEL
  $ diktor dup1.kel; echo "exit: $?"
  ! dup1.kel:2:5: 型エラー: let rec の再帰群の中で f が二重に束縛されています
  exit: 1

束縛の型が違っても、間に別の束縛を挟んでも同じである:

  $ cat > dup2.kel <<'KEL'
  > let rec f(n: Int32): Int32 @ {} = if n == 0 then 10 else g(n - 1)
  > and g(n: Int32): Int32 @ {} = f(n)
  > and f(n: Int32): String @ {} = "s"
  > KEL
  $ diktor --type-check dup2.kel; echo "exit: $?"
  ! dup2.kel:3:5: 型エラー: let rec の再帰群の中で f が二重に束縛されています
  exit: 1

ブロックの中の再帰群と、module の中の再帰群:

  $ cat > dup3.kel <<'KEL'
  > let g(): Int32 @ {} = {
  >   let rec f(): Int32 @ {} = 1
  >   and f(): Int32 @ {} = 2
  >   f()
  > }
  > KEL
  $ diktor --type-check dup3.kel; echo "exit: $?"
  ! dup3.kel:3:7: 型エラー: let rec の再帰群の中で f が二重に束縛されています
  exit: 1
  $ cat > dup4.kel <<'KEL'
  > module M {
  >   pub let rec f(): Int32 = 1
  >   and f(): Int32 = 2
  > }
  > KEL
  $ diktor --type-check dup4.kel; echo "exit: $?"
  ! dup4.kel:3:7: 型エラー: let rec の再帰群の中で M.f が二重に束縛されています
  exit: 1

インスタンスの本体で同じメソッドを 2 回束縛すると型エラーになる。2 つの let でも、1 つの再帰群でも同じである:

  $ cat > dup5.kel <<'KEL'
  > type class C[A] { val m: (A) => String }
  > type instance C[Int32] {
  >   let m(x) = "a"
  >   let m(x) = "b"
  > }
  > echoln(m(1))
  > KEL
  $ diktor dup5.kel; echo "exit: $?"
  ! dup5.kel:4:7: 型エラー: インスタンスのメソッド m が二重に束縛されています
  exit: 1
  $ cat > dup6.kel <<'KEL'
  > type class C[A] { val m: (A) => String }
  > type instance C[Int32] {
  >   let rec m(x) = "a"
  >   and m(x) = "b"
  > }
  > KEL
  $ diktor --type-check dup6.kel; echo "exit: $?"
  ! dup6.kel:4:7: 型エラー: インスタンスのメソッド m が二重に束縛されています
  exit: 1

値束縛で書いたメソッドの診断は、重複の診断より先に出る:

  $ cat > dup7.kel <<'KEL'
  > type class C[A] { val m: (A) => String; val n: (A) => String }
  > type instance C[Int32] {
  >   let m(x) = "a"
  >   let m(x) = "b"
  >   let n = fn(x) => "v"
  > }
  > KEL
  $ diktor --type-check dup7.kel; echo "exit: $?"
  ! dup7.kel:5:7: 型エラー: インスタンスのメソッド n は関数束縛で書かなければなりません(let n(x) = ... の形)
  exit: 1

順に束縛する形は、後の束縛が前の束縛を隠すだけで、エラーにならない。
トップレベルの let、module の中の let、ブロックの中の let:

  $ cat > dup8.kel <<'KEL'
  > let h(): Int32 @ {} = 1
  > let h(): Int32 @ {} = 2
  > module M {
  >   pub let k(): Int32 = 1
  >   pub let k(): Int32 = 2
  > }
  > let b(): Int32 @ {} = { let x = 1; let x = x + 1; x }
  > echoln(show(h()) + " " + show(M.k()) + " " + show(b()))
  > KEL
  $ diktor dup8.kel; echo "exit: $?"
  2 2 2
  exit: 0

別々の再帰群が同じ名前を束縛する形も、順に束縛する形である:

  $ cat > dup9.kel <<'KEL'
  > let rec f(): Int32 @ {} = 1
  > let rec f(): Int32 @ {} = 2
  > echoln(show(f()))
  > KEL
  $ diktor dup9.kel; echo "exit: $?"
  2
  exit: 0

型パラメータのリストの中の重複も型エラーである(LangSpec §3.2。`test/dup_tparam.t`):

  $ cat > dup10.kel <<'KEL'
  > let f[A, A](x: A): A @ {} = x
  > echoln(show(f(1)))
  > KEL
  $ diktor dup10.kel; echo "exit: $?"
  ! dup10.kel:1:10: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1

対話的な実行と、KIR を経由する実行でも同じである:

  $ diktor --repl <<'KEL'
  > let rec f(): Int32 @ {} = 1 and f(): Int32 @ {} = 2
  > let rec f(): Int32 @ {} = 1 and g(): Int32 @ {} = 2
  > f() + g()
  > KEL
  ! <stdin>:1:33: 型エラー: let rec の再帰群の中で f が二重に束縛されています
  f : () => Int32 @ {} = <fn>
  g : () => Int32 @ {} = <fn>
  _ : Int32 = 3
  $ diktor --via-ir dup1.kel; echo "exit: $?"
  ! dup1.kel:2:5: 型エラー: let rec の再帰群の中で f が二重に束縛されています
  exit: 1
  $ diktor --via-ir dup5.kel; echo "exit: $?"
  ! dup5.kel:4:7: 型エラー: インスタンスのメソッド m が二重に束縛されています
  exit: 1

対話的な実行で、同じメソッドを 2 回束縛したインスタンスは受理されず、セッションは続く。同じインスタンスを 1 回だけ束縛して宣言し直せる:

  $ diktor --repl <<'KEL'
  > type class C[A] { val m: (A) => String }
  > type instance C[Int32] { let m(x) = "a"; let m(x) = "b" }
  > type instance C[Int32] { let m(x) = "a" }
  > m(1)
  > KEL
  ! <stdin>:2:46: 型エラー: インスタンスのメソッド m が二重に束縛されています
  _ : String = "a"
