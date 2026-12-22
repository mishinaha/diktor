module の中で修飾せずに書いた値の名前の探索のテストである(§15.1)。
名前は、次の順に探す。
局所の束縛、その module が前に宣言した値、module の外に書いたときに指すものである。宣言より前では、その宣言の値を指さない。

その module が前に宣言した値は、標準環境の同じ名前の値や型クラスのメソッドより先に指す。
show と eq は標準環境の型クラスのメソッドの名前、neg は Neg のメソッドの名前である:

  $ cat > mvs1.kel <<'KEL'
  > module M {
  >   pub let show(b: Boolean): String = "b"
  >   pub let eq(a: Int32, b: Int32): Boolean = true
  >   pub let t(): String = show(true)
  >   pub let u(): Boolean = eq(1, 2)
  >   pub let rec neg(n: Int32): Int32 = if n > 0 then neg(n - 1) else 7
  > }
  > echoln(M.t() + show(M.u()) + show(M.neg(3)))
  > KEL
  $ diktor mvs1.kel; echo "exit: $?"
  btrue7
  exit: 0

同じ名前のトップレベルの値があっても、宣言より後ろの使用は module の宣言を指す。
トップレベルからは、修飾しない名前がトップレベルの値を、修飾した名前が module の値を指す:

  $ cat > mvs2.kel <<'KEL'
  > let helper(x: Int32): Int32 @ {} = 100
  > module M {
  >   pub let helper(x: Int32): Int32 = x + 1
  >   pub let use(x: Int32): Int32 = helper(x)
  > }
  > echoln(show(M.use(1)) + " " + show(helper(1)) + " " + show(M.helper(5)))
  > KEL
  $ diktor mvs2.kel; echo "exit: $?"
  2 100 6
  exit: 0

外側に同じ名前の値がなければ、宣言より前の使用と、rec のない束縛の自分の本体からの使用は、型エラーになる。宣言を前に移し、let rec で書けば通る:

  $ cat > mvs3.kel <<'KEL'
  > module M {
  >   pub let t(): Int32 = h() + k()
  >   pub let h(): Int32 = 2
  >   pub let k(): Int32 @ {} = 3
  >   pub let down(n: Int32): Int32 = if n == 0 then 0 else down(n - 1)
  > }
  > echoln(show(M.t()) + show(M.down(3)))
  > KEL
  $ diktor mvs3.kel; echo "exit: $?"
  ! mvs3.kel:2:24: 型エラー: 未束縛の変数: h(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1
  $ sed -n '1p; 3,5p' mvs3.kel | sed 's/let down/let rec down/' > mvs3b.kel; sed -n '2p; 6,$p' mvs3.kel >> mvs3b.kel
  $ diktor mvs3b.kel; echo "exit: $?"
  50
  exit: 0

同じ名前の値が module の後ろのトップレベルにあっても、宣言より前の使用はどちらも指さず、型エラーになる。
案内は、同じ module の宣言を先に挙げる:

  $ cat > mvs4.kel <<'KEL'
  > module M {
  >   pub let t(): Int32 = h()
  >   pub let h(): Int32 = 2
  > }
  > let h(): Int32 @ {} = 1
  > echoln(show(M.t()))
  > KEL
  $ diktor mvs4.kel; echo "exit: $?"
  ! mvs4.kel:2:24: 型エラー: 未束縛の変数: h(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

rec のない束縛の自分の本体からの使用も、宣言より前の使用である。前に同じ名前のトップレベルの値があれば、それを指す:

  $ cat > mvs5.kel <<'KEL'
  > let fact(n: Int32): Int32 @ {} = 0
  > module M {
  >   pub let fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  > }
  > echoln(show(M.fact(4)))
  > KEL
  $ diktor mvs5.kel; echo "exit: $?"
  0
  exit: 0
  $ cat > mvs6.kel <<'KEL'
  > module M {
  >   pub let fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  > }
  > let fact(n: Int32): Int32 @ {} = 0
  > echoln(show(M.fact(4)))
  > KEL
  $ diktor mvs6.kel; echo "exit: $?"
  ! mvs6.kel:2:61: 型エラー: 未束縛の変数: fact(自分の本体から参照するには、let rec で宣言してください)
  exit: 1

module の宣言が公開かどうか、注釈があるかどうかによらない。
どの形でも、宣言より前の使用は、前のトップレベルの値を指す:

  $ cat > mvs7.kel <<'KEL'
  > let fact(n: Int32): Int32 @ {} = 0
  > module M {
  >   let fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  >   pub let go(): Int32 = fact(4)
  > }
  > echoln(show(M.go()))
  > KEL
  $ diktor mvs7.kel; echo "exit: $?"
  0
  exit: 0

  $ cat > mvs7b.kel <<'KEL'
  > let x: Int32 = 1
  > module M {
  >   let f() = x
  >   let x = 2
  >   pub let go(): Int32 = f()
  > }
  > echoln(show(M.go()))
  > KEL
  $ diktor mvs7b.kel; echo "exit: $?"
  1
  exit: 0

module の値を指すには、宣言を前に移すか、let rec で書く:

  $ cat > mvs7c.kel <<'KEL'
  > let x: Int32 = 1
  > module M {
  >   let x = 2
  >   let f() = x
  >   pub let go(): Int32 = f()
  > }
  > echoln(show(M.go()))
  > KEL
  $ diktor mvs7c.kel; echo "exit: $?"
  2
  exit: 0
  $ sed '3s/let fact/let rec fact/' mvs7.kel > mvs7d.kel
  $ diktor mvs7d.kel; echo "exit: $?"
  24
  exit: 0

互いに参照する関数では、宣言の順を変えても、片方の使用は宣言より前になるので、let rec と and でつなぐ:

  $ cat > mvs7e.kel <<'KEL'
  > let f(n: Int32): Int32 @ {} = 0
  > let g(n: Int32): Int32 @ {} = 0
  > module M {
  >   let f(n: Int32): Int32 = if n == 0 then 1 else g(n - 1)
  >   let g(n: Int32): Int32 = if n == 0 then 2 else f(n - 1)
  >   pub let go(): Int32 = f(3)
  > }
  > echoln(show(M.go()))
  > KEL
  $ diktor mvs7e.kel; echo "exit: $?"
  0
  exit: 0
  $ sed '4s/let f/let rec f/; 5s/let g/and g/' mvs7e.kel > mvs7f.kel
  $ diktor mvs7f.kel; echo "exit: $?"
  2
  exit: 0

import した値でも同じで、宣言より前の使用は import した値を指す:

  $ mkdir mvs
  $ printf 'pub let fact(n: Int32): Int32 = 0\n' > mvs/p.kel
  $ cat > mvs/m.kel <<'KEL'
  > from "./p" import fact
  > module M {
  >   pub let fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  > }
  > echoln(show(M.fact(4)))
  > KEL
  $ (cd mvs && diktor m.kel); echo "exit: $?"
  0
  exit: 0

let rec で書けば、同じ名前のトップレベルの値が前にあっても後ろにあっても、自分を指す:

  $ cat > mvs8.kel <<'KEL'
  > let fact(n: Int32): Int32 @ {} = 0
  > module M {
  >   pub let rec fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  >   pub let rec fact2(n: Int32): Int32 = if n == 0 then 1 else n * fact2(n - 1)
  > }
  > let fact2(n: Int32): Int32 @ {} = 0
  > echoln(show(M.fact(4)) + " " + show(M.fact2(4)))
  > KEL
  $ diktor mvs8.kel; echo "exit: $?"
  24 24
  exit: 0

後ろのトップレベルの値が関数束縛でなくても、同じである。
案内は、同じ module の宣言についてのものになる:

  $ cat > mvs9.kel <<'KEL'
  > module M {
  >   pub let t(): Int32 = h()
  >   pub let h(): Int32 = 2
  > }
  > let h = fn() => 1
  > echoln(show(M.t()))
  > KEL
  $ diktor mvs9.kel; echo "exit: $?"
  ! mvs9.kel:2:24: 型エラー: 未束縛の変数: h(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

外側の同じ名前が標準環境の値か型クラスのメソッドのときも、宣言より前の使用は外側を指す。
標準環境の値を、同じ名前の関数で包める:

  $ cat > mvs10.kel <<'KEL'
  > module M {
  >   pub let wrap(s: String): String = "[" + s + "]"
  >   pub let show(n: Int32): String = wrap(show(n))
  >   pub let echoln(s: String): Unit @ Console = echoln(wrap(s))
  > }
  > M.echoln(M.show(3))
  > KEL
  $ diktor mvs10.kel; echo "exit: $?"
  [[3]]
  exit: 0
  $ cat > mvs11.kel <<'KEL'
  > type class Nm[A] { val nm: (A) => String }
  > type instance Nm[Int32] { let nm(x) = "method" }
  > module M {
  >   pub let t(): String = nm(1)
  >   pub let nm(x: Int32): String = "module"
  >   pub let u(): String = nm(1)
  > }
  > echoln(M.t() + " " + M.u())
  > KEL
  $ diktor mvs11.kel; echo "exit: $?"
  method module
  exit: 0

module の宣言が標準環境の名前を隠すので、宣言より後ろでは、標準環境の値は修飾しない名前では呼べない:

  $ cat > mvs12.kel <<'KEL'
  > module M {
  >   pub let show(b: Boolean): String = "b"
  >   pub let t(): String = show(1)
  > }
  > echoln(M.t())
  > KEL
  $ diktor mvs12.kel; echo "exit: $?"
  ! mvs12.kel:3:30: 型エラー: Boolean は Integral のインスタンスではありません
  exit: 1

局所の束縛は、module の値より先である。関数の引数、パターンの変数、ブロックの束縛、with の束縛、操作節の引数、無名関数の引数で確かめる:

  $ cat > mvs13.kel <<'KEL'
  > let x(): Int32 @ {} = 100
  > effect Ask = { ask: (Int32) => Int32 }
  > let wrapf(f: (Int32) => Int32): Int32 = f(7)
  > module M {
  >   pub let x(): Int32 = 1
  >   pub let a(x: Int32): Int32 = x + 1
  >   pub let b(p: (Int32, Int32)): Int32 = p match { case (x, y) => x + y }
  >   pub let c(): Int32 = { let x = 5; x }
  >   pub let d(): Int32 = { with x = wrapf(); x * 2 }
  >   pub let e(): Int32 = (perform Ask.ask(3)) handle { case ask(x) => resume(x + 1) }
  >   pub let f(): Int32 = wrapf(fn(x) => x + 10)
  >   pub let g(): Int32 = x()
  > }
  > echoln(show(M.a(1)) + " " + show(M.b((1, 2))) + " " + show(M.c()) + " " + show(M.d()) + " " + show(M.e()) + " " + show(M.f()) + " " + show(M.g()))
  > KEL
  $ diktor mvs13.kel; echo "exit: $?"
  2 3 5 14 4 17 1
  exit: 0

extern で宣言した値は、宣言より前から参照できない:

  $ cat > mvs14.kel <<'KEL'
  > module M {
  >   pub let t(): Float64 = sqrt(4.0)
  >   pub extern "C" let sqrt(x: Float64): Float64 @ Blocking
  > }
  > KEL
  $ diktor mvs14.kel; echo "exit: $?"
  ! mvs14.kel:2:26: 型エラー: 未束縛の変数: sqrt(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

同じ名前の module を複数のブロックに分けて書くと、1 つの module になる。
後のブロックは、前のブロックの値を修飾せずに参照でき、その値は間に宣言したトップレベルの値より先である:

  $ cat > mvs15.kel <<'KEL'
  > module M { pub let a(): Int32 = 1 }
  > let a(): Int32 @ {} = 50
  > module M { pub let b(): Int32 = a() + 1 }
  > echoln(show(M.b()) + " " + show(a()))
  > KEL
  $ diktor mvs15.kel; echo "exit: $?"
  2 50
  exit: 0

module の中のインスタンスの本体でも、同じ順で探す:

  $ cat > mvs16.kel <<'KEL'
  > type class Nm[A] { val nm: (A) => String }
  > module M {
  >   pub newtype T = T(Int32)
  >   pub let show(t: T): String = "T"
  >   type instance Nm[T] { let nm(x) = show(x) }
  > }
  > echoln(nm(M.T(1)))
  > KEL
  $ diktor mvs16.kel; echo "exit: $?"
  T
  exit: 0

インスタンスの本体が module の宣言より前にあれば、同じ名前の型クラスのメソッドを指す:

  $ cat > mvs16b.kel <<'KEL'
  > type class Nm[A] { val nm: (A) => String }
  > type instance Nm[Int32] { let nm(x) = "meth" }
  > module M {
  >   pub newtype T = T(Int32)
  >   type instance Nm[T] { let nm(t) = t match { case T(n) => nm(n) } }
  >   pub let nm(x: Int32): String = "m:" + show(x)
  > }
  > echoln(nm(M.T(5)))
  > KEL
  $ diktor mvs16b.kel; echo "exit: $?"
  meth
  exit: 0

module が同じ名前を 2 回宣言しているとき、参照は直前の宣言を指す。
宣言に注釈があるかどうかによらない:

  $ cat > mvs16c.kel <<'KEL'
  > module M {
  >   pub let h(): Int32 = 1
  >   pub let t(): Int32 = h()
  >   pub let u(): Int32 = h()
  >   pub let h(): Int32 = 2
  >   pub let v(): Int32 = h()
  > }
  > echoln(show(M.t()) + " " + show(M.u()) + " " + show(M.v()))
  > KEL
  $ diktor mvs16c.kel; echo "exit: $?"
  1 1 2
  exit: 0
  $ cat > mvs16d.kel <<'KEL'
  > module M {
  >   let x() = 1
  >   pub let t(): Int32 = x()
  >   pub let u(): Int32 = x()
  >   pub let x(): Int32 = 2
  >   pub let v(): Int32 = x()
  > }
  > echoln(show(M.t()) + " " + show(M.u()) + " " + show(M.v()))
  > KEL
  $ diktor mvs16d.kel; echo "exit: $?"
  1 1 2
  exit: 0

後のブロックで宣言する値は、前のブロックからは参照できない:

  $ cat > mvs16e.kel <<'KEL'
  > module M { pub let t(): Int32 = late() + 1 }
  > let mid = 0
  > module M { pub let late(): Int32 = 41 }
  > echoln(show(M.t()))
  > KEL
  $ diktor mvs16e.kel; echo "exit: $?"
  ! mvs16e.kel:1:33: 型エラー: 未束縛の変数: late(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

module の中の再帰群は、これまでどおり群の束縛を指す:

  $ cat > mvs17.kel <<'KEL'
  > let even(n: Int32): Boolean @ {} = false
  > module M {
  >   pub let rec even(n: Int32): Boolean = if n == 0 then true else odd(n - 1)
  >   and odd(n: Int32): Boolean = if n == 0 then false else even(n - 1)
  > }
  > echoln(show(M.even(4)) + " " + show(even(4)))
  > KEL
  $ diktor mvs17.kel; echo "exit: $?"
  true false
  exit: 0

module が前に宣言した extern も、module が前に宣言した値である。
後ろに同じ名前の値があっても、その間の参照は extern を指し、
同じ名前のトップレベルの値や標準環境のメソッドは指さない:

  $ cat > mvs18.kel <<'KEL'
  > let sqrt(a: Float64): Float64 @ Blocking = 1.0
  > module M {
  >   pub extern "C" let sqrt(a: Float64): Float64 @ Blocking
  >   pub let u(): Float64 @ Blocking = sqrt(16.0)
  >   pub let sqrt(a: Float64): Float64 @ Blocking = 9.0
  >   pub let v(): Float64 @ Blocking = sqrt(16.0)
  > }
  > echoln(show(M.u()) + " " + show(M.v()) + " " + show(M.sqrt(16.0)))
  > KEL
  $ diktor mvs18.kel; echo "exit: $?"
  4.0 9.0 9.0
  exit: 0
  $ diktor --via-ir mvs18.kel; echo "exit: $?"
  4.0 9.0 9.0
  exit: 0
  $ cat > mvs19.kel <<'KEL'
  > module M {
  >   pub extern "C" let show(a: Float64): Float64 @ Blocking
  >   pub let u(): Float64 @ Blocking = show(1.0)
  >   pub let show(a: Float64): Float64 @ Blocking = 9.0
  > }
  > KEL
  $ diktor --type-check mvs19.kel; echo "exit: $?"
  M.show : (Float64) => Float64 @ {Blocking}
  M.u : () => Float64 @ {Blocking}
  M.show : (Float64) => Float64 @ {Blocking}
  exit: 0

extern より前の参照は、extern も、その後ろの値も指さない:

  $ cat > mvs20.kel <<'KEL'
  > module M {
  >   pub let u(): Float64 @ Blocking = sqrt(16.0)
  >   pub extern "C" let sqrt(a: Float64): Float64 @ Blocking
  >   pub let sqrt(a: Float64): Float64 @ Blocking = 9.0
  > }
  > echoln(show(M.u()))
  > KEL
  $ diktor mvs20.kel; echo "exit: $?"
  ! mvs20.kel:2:37: 型エラー: 未束縛の変数: sqrt(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

型検査だけを行うときと、KIR を経由する実行でも、同じ結果になる:

  $ diktor --type-check mvs4.kel; echo "exit: $?"
  ! mvs4.kel:2:24: 型エラー: 未束縛の変数: h(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1
  $ diktor --via-ir mvs2.kel; echo "exit: $?"
  2 100 6
  exit: 0
  $ diktor --via-ir mvs15.kel; echo "exit: $?"
  2 50
  exit: 0
