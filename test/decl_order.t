値の宣言の順序のテストである(LangSpec §6.4、§15.1)。
トップレベルとモジュールの本体の値は、宣言より後ろでだけ使える。自分の本体から自分を使うには let rec と書く。
宣言より前で使うと、未束縛の変数の型エラーになり、直し方を案内する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

関数の本体から、後ろの関数を使う形。宣言を前に移せば通る。名前に _ok の付くファイルが、直した形である:

  $ cat > fn.kel <<'KEL'
  > let f(): Int32 @ {} = g()
  > let g(): Int32 @ {} = 1
  > KEL
  $ diktor fn.kel; echo "exit: $?"
  ! fn.kel:1:23: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

  $ cat > fn_ok.kel <<'KEL'
  > let g(): Int32 @ {} = 1
  > let f(): Int32 @ {} = g()
  > echoln(show(f()))
  > KEL
  $ diktor fn_ok.kel; echo "exit: $?"
  1
  exit: 0

後ろの値束縛を使う形:

  $ cat > val.kel <<'KEL'
  > let f(): Int32 @ {} = x
  > let x: Int32 = 1
  > KEL
  $ diktor val.kel; echo "exit: $?"
  ! val.kel:1:23: 型エラー: 未束縛の変数: x(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > val_ok.kel <<'KEL'
  > let x: Int32 = 1
  > let f(): Int32 @ {} = x
  > echoln(show(f()))
  > KEL
  $ diktor val_ok.kel; echo "exit: $?"
  1
  exit: 0

rec のない自己参照。関数束縛でも、右辺が無名関数の値束縛でも、let rec で書けば通る:

  $ cat > self.kel <<'KEL'
  > let fact(n: Int32): Int32 @ {} = if n == 0 then 1 else n * fact(n - 1)
  > echoln(show(fact(4)))
  > KEL
  $ diktor self.kel; echo "exit: $?"
  ! self.kel:1:60: 型エラー: 未束縛の変数: fact(自分の本体から参照するには、let rec で宣言してください)
  exit: 1

  $ cat > self_ok.kel <<'KEL'
  > let rec fact(n: Int32): Int32 @ {} = if n == 0 then 1 else n * fact(n - 1)
  > echoln(show(fact(4)))
  > KEL
  $ diktor self_ok.kel; echo "exit: $?"
  24
  exit: 0

  $ cat > selffn.kel <<'KEL'
  > let id2: (Int32) => Int32 @ {} = fn(n) => if n == 0 then 0 else id2(n - 1)
  > echoln(show(id2(3)))
  > KEL
  $ diktor selffn.kel; echo "exit: $?"
  ! selffn.kel:1:65: 型エラー: 未束縛の変数: id2(自分の本体から参照するには、let rec で宣言してください)
  exit: 1

  $ cat > selffn_ok.kel <<'KEL'
  > let rec id2: (Int32) => Int32 @ {} = fn(n) => if n == 0 then 0 else id2(n - 1)
  > echoln(show(id2(3)))
  > KEL
  $ diktor selffn_ok.kel; echo "exit: $?"
  0
  exit: 0

右辺が関数でない値束縛は、自分を参照できない。let rec でも書けないので、案内を付けない:

  $ cat > selfval.kel <<'KEL'
  > let v: Int32 = v + 1
  > KEL
  $ diktor selfval.kel; echo "exit: $?"
  ! selfval.kel:1:16: 型エラー: 未束縛の変数: v
  exit: 1

  $ cat > selfvalrec.kel <<'KEL'
  > let rec v: Int32 = v + 1
  > KEL
  $ diktor selfvalrec.kel; echo "exit: $?"
  ! selfvalrec.kel:1:1: 型エラー: let rec の右辺は関数でなければなりません
  exit: 1

互いに参照する関数は、let rec と and でつなぐ:

  $ cat > mutual.kel <<'KEL'
  > let ev(n: Int32): Boolean @ {} = if n == 0 then true else od(n - 1)
  > let od(n: Int32): Boolean @ {} = if n == 0 then false else ev(n - 1)
  > echoln(show(ev(4)))
  > KEL
  $ diktor mutual.kel; echo "exit: $?"
  ! mutual.kel:1:59: 型エラー: 未束縛の変数: od(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

  $ cat > mutual_ok.kel <<'KEL'
  > let rec ev(n: Int32): Boolean @ {} = if n == 0 then true else od(n - 1)
  > and od(n: Int32): Boolean @ {} = if n == 0 then false else ev(n - 1)
  > echoln(show(ev(4)))
  > KEL
  $ diktor mutual_ok.kel; echo "exit: $?"
  true
  exit: 0

モジュールの中でも同じである:

  $ cat > mod.kel <<'KEL'
  > module M {
  >   pub let f(): Int32 = h()
  >   pub let h(): Int32 = 1
  > }
  > KEL
  $ diktor mod.kel; echo "exit: $?"
  ! mod.kel:2:24: 型エラー: 未束縛の変数: h(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

  $ cat > mod_ok.kel <<'KEL'
  > module M {
  >   pub let h(): Int32 = 1
  >   pub let f(): Int32 = h()
  > }
  > echoln(show(M.f()))
  > KEL
  $ diktor mod_ok.kel; echo "exit: $?"
  1
  exit: 0

公開の値だけを持つ群は pub let rec で書ける。公開しない値を群に含めるときは、公開する名前で包む:

  $ cat > pubgroup.kel <<'KEL'
  > module M {
  >   pub let rec f(n: Int32): Int32 = if n == 0 then 0 else g(n - 1)
  >   and g(n: Int32): Int32 = if n == 0 then 0 else f(n - 1)
  > }
  > echoln(show(M.g(3)))
  > KEL
  $ diktor pubgroup.kel; echo "exit: $?"
  0
  exit: 0

  $ cat > pubwrap.kel <<'KEL'
  > module M {
  >   let rec f0(n: Int32): Int32 = if n == 0 then 0 else g(n - 1)
  >   and g(n: Int32): Int32 = if n == 0 then 0 else f0(n - 1)
  >   pub let f(n: Int32): Int32 = f0(n)
  > }
  > echoln(show(M.f(3)))
  > KEL
  $ diktor pubwrap.kel; echo "exit: $?"
  0
  exit: 0

後ろのモジュールの値を、修飾名で使う形:

  $ cat > qual.kel <<'KEL'
  > let k() = M.x
  > module M { pub let x: Int32 = 1 }
  > KEL
  $ diktor qual.kel; echo "exit: $?"
  ! qual.kel:1:11: 型エラー: 未束縛の変数: M.x(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > qual_ok.kel <<'KEL'
  > module M { pub let x: Int32 = 1 }
  > let k() = M.x
  > echoln(show(k()))
  > KEL
  $ diktor qual_ok.kel; echo "exit: $?"
  1
  exit: 0

修飾名での自己参照も、let rec を案内する:

  $ cat > qualself.kel <<'KEL'
  > module M {
  >   pub let fact(n: Int32): Int32 = if n == 0 then 1 else n * M.fact(n - 1)
  > }
  > echoln(show(M.fact(4)))
  > KEL
  $ diktor qualself.kel; echo "exit: $?"
  ! qualself.kel:2:61: 型エラー: 未束縛の変数: M.fact(自分の本体から参照するには、let rec で宣言してください)
  exit: 1

  $ cat > qualself_ok.kel <<'KEL'
  > module M {
  >   pub let rec fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  > }
  > echoln(show(M.fact(4)))
  > KEL
  $ diktor qualself_ok.kel; echo "exit: $?"
  24
  exit: 0

2 つのモジュールの関数が互いを使う形。let rec と and はモジュールをまたげないので案内せず、再帰群をモジュールの外に置けば通る:

  $ cat > cross.kel <<'KEL'
  > module A { pub let f(n: Int32): Int32 = if n == 0 then 0 else B.g(n - 1) }
  > module B { pub let g(n: Int32): Int32 = if n == 0 then 0 else A.f(n - 1) }
  > echoln(show(A.f(3)))
  > KEL
  $ diktor cross.kel; echo "exit: $?"
  ! cross.kel:1:63: 型エラー: 未束縛の変数: B.g(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > cross_ok.kel <<'KEL'
  > let rec a_f(n: Int32): Int32 @ {} = if n == 0 then 0 else b_g(n - 1)
  > and b_g(n: Int32): Int32 @ {} = if n == 0 then 0 else a_f(n - 1)
  > module A { pub let f(n: Int32): Int32 = a_f(n) }
  > module B { pub let g(n: Int32): Int32 = b_g(n) }
  > echoln(show(A.f(3)))
  > KEL
  $ diktor cross_ok.kel; echo "exit: $?"
  0
  exit: 0

モジュールの本体から、後ろのトップレベルの関数を使う形も、宣言を前に移すことだけを案内する:

  $ cat > modtop.kel <<'KEL'
  > module M { pub let f(): Int32 = g() }
  > let g(): Int32 @ {} = 1
  > KEL
  $ diktor modtop.kel; echo "exit: $?"
  ! modtop.kel:1:33: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > modtop_ok.kel <<'KEL'
  > let g(): Int32 @ {} = 1
  > module M { pub let f(): Int32 = g() }
  > echoln(show(M.f()))
  > KEL
  $ diktor modtop_ok.kel; echo "exit: $?"
  1
  exit: 0

インスタンスのメソッドの本体から、後ろの関数を使う形:

  $ cat > inst.kel <<'KEL'
  > newtype T = MkT
  > type instance Show[T] { let show(t) = pp(t) }
  > let pp(t: T): String @ {} = "t"
  > KEL
  $ diktor inst.kel; echo "exit: $?"
  ! inst.kel:2:39: 型エラー: 未束縛の変数: pp(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > inst_ok.kel <<'KEL'
  > newtype T = MkT
  > let pp(t: T): String @ {} = "t"
  > type instance Show[T] { let show(t) = pp(t) }
  > echoln(show(MkT))
  > KEL
  $ diktor inst_ok.kel; echo "exit: $?"
  t
  exit: 0

使うたびに評価する値束縛の初期化式から、後ろの値を使う形:

  $ cat > delayed.kel <<'KEL'
  > let u = (later, show)
  > let later: Int32 = 1
  > KEL
  $ diktor delayed.kel; echo "exit: $?"
  ! delayed.kel:1:10: 型エラー: 未束縛の変数: later(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > delayed_ok.kel <<'KEL'
  > let later: Int32 = 1
  > let u = (later, show)
  > echoln("end")
  > KEL
  $ diktor delayed_ok.kel; echo "exit: $?"
  end
  exit: 0

使う側か参照先が関数でないときは、let rec を案内しない。式文と分解束縛から使う形、分解束縛と extern の名前を使う形で確かめる:

  $ cat > useexpr.kel <<'KEL'
  > echoln(show(g()))
  > let g(): Int32 @ {} = 1
  > KEL
  $ diktor useexpr.kel; echo "exit: $?"
  ! useexpr.kel:1:13: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > usepat.kel <<'KEL'
  > let (a, b) = (g(), 1)
  > let g(): Int32 @ {} = 1
  > KEL
  $ diktor usepat.kel; echo "exit: $?"
  ! usepat.kel:1:15: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > topat.kel <<'KEL'
  > let f(): Int32 @ {} = x
  > let (x, y): (Int32, String) = (7, "z")
  > KEL
  $ diktor topat.kel; echo "exit: $?"
  ! topat.kel:1:23: 型エラー: 未束縛の変数: x(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > toextern.kel <<'KEL'
  > let f(): Int32 = g(1)
  > extern "C" let g(x: Int32): Int32
  > KEL
  $ diktor toextern.kel; echo "exit: $?"
  ! toextern.kel:1:18: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

修飾しない名前が、後ろのモジュールの公開の値と同じ綴りのときは、前に移して修飾することを案内する。
公開していない値は候補にならず、案内を付けない:

  $ cat > later.kel <<'KEL'
  > let f(): Int32 = g()
  > module M { pub let g(): Int32 = 1 }
  > KEL
  $ diktor later.kel; echo "exit: $?"
  ! later.kel:1:18: 型エラー: 未束縛の変数: g(M.g は後ろで宣言しています。宣言をここより前に移し、M.g と修飾してください)
  exit: 1

  $ cat > laterpriv.kel <<'KEL'
  > let f(): Int32 = g()
  > module M { let g(): Int32 = 1 }
  > KEL
  $ diktor laterpriv.kel; echo "exit: $?"
  ! laterpriv.kel:1:18: 型エラー: 未束縛の変数: g
  exit: 1

候補が 2 つあるときは、どちらも挙げる:

  $ cat > later2.kel <<'KEL'
  > let f(): Int32 = g()
  > module A { pub let g(): Int32 = 1 }
  > module B { pub let g(): Int32 = 2 }
  > KEL
  $ diktor later2.kel; echo "exit: $?"
  ! later2.kel:1:18: 型エラー: 未束縛の変数: g(A.g か B.g は後ろで宣言しています。宣言をここより前に移し、A.g か B.g と修飾してください)
  exit: 1

前のモジュールの公開の値と同じ綴りのときは、修飾だけを案内する。後ろに同じ綴りのモジュールの値やトップレベルの値があっても、前の候補だけを挙げる:

  $ cat > earlier.kel <<'KEL'
  > module M { pub let g(): Int32 = 1 }
  > let f(): Int32 = g()
  > KEL
  $ diktor earlier.kel; echo "exit: $?"
  ! earlier.kel:2:18: 型エラー: 未束縛の変数: g(M.g と修飾してください)
  exit: 1

  $ cat > both.kel <<'KEL'
  > module A { pub let g(): Int32 = 1 }
  > let f(): Int32 = g()
  > module B { pub let g(): Int32 = 2 }
  > KEL
  $ diktor both.kel; echo "exit: $?"
  ! both.kel:2:18: 型エラー: 未束縛の変数: g(A.g と修飾してください)
  exit: 1

  $ cat > bothtop.kel <<'KEL'
  > module M { pub let g(): Int32 = 1 }
  > let f(): Int32 = g()
  > let g(): Int32 @ {} = 2
  > KEL
  $ diktor bothtop.kel; echo "exit: $?"
  ! bothtop.kel:2:18: 型エラー: 未束縛の変数: g(M.g と修飾してください)
  exit: 1

ブロックの中の束縛は、前からも名前を使えず、案内を付けない:

  $ cat > block.kel <<'KEL'
  > let r: Int32 = {
  >   let f(): Int32 @ {} = g()
  >   let g(): Int32 @ {} = 1
  >   f()
  > }
  > KEL
  $ diktor block.kel; echo "exit: $?"
  ! block.kel:2:25: 型エラー: 未束縛の変数: g
  exit: 1

外側に同じ名前の値があれば、宣言より前の使用と、rec のない束縛の本体からの使用は、外側の値を指す。
モジュールの後ろの宣言と同じ綴りの使用は、トップレベルの値を指す:

  $ cat > outer.kel <<'KEL'
  > let x: Int32 = 1
  > module M {
  >   let f() = x
  >   let x = 2
  >   pub let go(): Int32 = f()
  > }
  > echoln(show(M.go()))
  > KEL
  $ diktor outer.kel; echo "exit: $?"
  1
  exit: 0

rec のない関数の本体の同じ名前も、値束縛の初期化式の同じ名前も、トップレベルの値を指す:

  $ cat > outerself.kel <<'KEL'
  > let f(n: Int32): Int32 @ {} = 10
  > module M { pub let f(n: Int32): Int32 = if n == 0 then 0 else f(n - 1) }
  > echoln(show(M.f(3)))
  > KEL
  $ diktor outerself.kel; echo "exit: $?"
  10
  exit: 0

  $ cat > outerval.kel <<'KEL'
  > let x: Int32 = 1
  > module M { pub let x: Int32 = x + 1 }
  > echoln(show(M.x))
  > KEL
  $ diktor outerval.kel; echo "exit: $?"
  2
  exit: 0

import した値を指す形:

  $ printf 'pub let fact(n: Int32): Int32 = 0\n' > p.kel

  $ cat > outerimport.kel <<'KEL'
  > from "./p" import fact
  > module M {
  >   pub let fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  > }
  > echoln(show(M.fact(4)))
  > KEL
  $ diktor outerimport.kel; echo "exit: $?"
  0
  exit: 0

同じモジュールの後のブロックで宣言する値と同じ綴りの使用も、トップレベルの値を指す:

  $ cat > outerblock.kel <<'KEL'
  > let x: Int32 = 1
  > module M { pub let f(): Int32 = x }
  > module M { pub let x: Int32 = 2 }
  > echoln(show(M.f()))
  > KEL
  $ diktor outerblock.kel; echo "exit: $?"
  1
  exit: 0

トップレベルの値もモジュールより後ろにあれば、どちらも指さない:

  $ cat > outerlater.kel <<'KEL'
  > module M {
  >   pub let t(): Int32 = h()
  >   pub let h(): Int32 = 2
  > }
  > let h(): Int32 @ {} = 1
  > echoln(show(M.t()))
  > KEL
  $ diktor outerlater.kel; echo "exit: $?"
  ! outerlater.kel:2:24: 型エラー: 未束縛の変数: h(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1

  $ cat > outerlaterself.kel <<'KEL'
  > module M {
  >   pub let fact(n: Int32): Int32 = if n == 0 then 1 else n * fact(n - 1)
  > }
  > let fact(n: Int32): Int32 @ {} = 0
  > echoln(show(M.fact(4)))
  > KEL
  $ diktor outerlaterself.kel; echo "exit: $?"
  ! outerlaterself.kel:2:61: 型エラー: 未束縛の変数: fact(自分の本体から参照するには、let rec で宣言してください)
  exit: 1

トップレベルとブロックの中でも、同じ名前の前の束縛を指す:

  $ cat > sametop.kel <<'KEL'
  > let f(n: Int32): Int32 @ {} = 10
  > let f(n: Int32): Int32 = if n == 0 then 0 else f(n - 1)
  > echoln(show(f(3)))
  > KEL
  $ diktor sametop.kel; echo "exit: $?"
  10
  exit: 0

  $ cat > sameblock.kel <<'KEL'
  > let r: Int32 = {
  >   let f(n: Int32): Int32 @ {} = 10
  >   let f(n: Int32): Int32 = if n == 0 then 0 else f(n - 1)
  >   f(3)
  > }
  > echoln(show(r))
  > KEL
  $ diktor sameblock.kel; echo "exit: $?"
  10
  exit: 0

対話的な実行では、1 つの入力の中の宣言にも同じ規則が当てはまる。
拒否した入力の宣言は残らないので、後の入力の診断は、その名前を後ろの宣言として案内しない。宣言し直せば使える:

  $ diktor --repl <<'EOF2'
  > let f(): Int32 @ {} = g(); let g(): Int32 @ {} = 1
  > g()
  > let f(): Int32 @ {} = g()
  > let g(): Int32 @ {} = 1; let f(): Int32 @ {} = g()
  > f()
  > let g(): Int32 @ {} = 2
  > f()
  > let g(): Int32 @ {} = g() + 1
  > g()
  > :reset
  > let f(): Int32 @ {} = g()
  > let fact(n: Int32): Int32 @ {} = if n == 0 then 1 else n * fact(n - 1)
  > let rec fact(n: Int32): Int32 @ {} = if n == 0 then 1 else n * fact(n - 1)
  > fact(4)
  > EOF2
  ! <stdin>:1:23: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  ! <stdin>:2:1: 型エラー: 未束縛の変数: g
  ! <stdin>:3:23: 型エラー: 未束縛の変数: g
  g : () => Int32 @ {} = <fn>
  f : () => Int32 @ {} = <fn>
  _ : Int32 = 1
  g : () => Int32 @ {} = <fn>
  _ : Int32 = 1
  g : () => Int32 @ {} = <fn>
  _ : Int32 = 3
  ! <stdin>:11:23: 型エラー: 未束縛の変数: g
  ! <stdin>:12:60: 型エラー: 未束縛の変数: fact(自分の本体から参照するには、let rec で宣言してください)
  fact : (Int32) => Int32 @ {} = <fn>
  _ : Int32 = 24

型、エフェクト、型クラスの宣言は、順序によらない。値の宣言より後ろにあっても、名前を使える:

  $ cat > types.kel <<'KEL'
  > let f(x: Box): Int32 @ {} = x match { case Box(n) => size(n) }
  > let ask1(): Int32 @ Ask = perform Ask.ask()
  > let g[A: Size](x: A): Int32 @ {} = size(x) + 1
  > type Box = Wrap
  > newtype Wrap = Box(Int32)
  > effect Ask = { ask: () => Int32 }
  > type class Size[A] { val size: (A) => Int32 }
  > type instance Size[Int32] { let size(x) = x * 10 }
  > echoln(show(f(Box(3))) + " " + show(g(4)) + " " + show(ask1() handle { case Ask.ask() => resume(5) }))
  > KEL
  $ diktor types.kel; echo "exit: $?"
  30 41 5
  exit: 0

インスタンスは、宣言より前の関数の本体から使える。インスタンス宣言の初期化より前にその関数を呼ぶと、実行時エラーになる:

  $ cat > instfwd.kel <<'KEL'
  > newtype T = MkT
  > let f(): String = show(MkT)
  > type instance Show[T] { let show(t) = "T" }
  > echoln(f())
  > KEL
  $ diktor instfwd.kel; echo "exit: $?"
  T
  exit: 0

  $ cat > instearly.kel <<'KEL'
  > newtype T = MkT
  > let f(): String = show(MkT)
  > echoln("before")
  > echoln(f())
  > type instance Show[T] { let show(t) = "T" }
  > KEL
  $ diktor instearly.kel; echo "exit: $?"
  before
  実行時エラー: Show[T] のインスタンスは宣言より前の位置では使えません(実行はまだ実体を持ちません。インスタンス宣言を使用より前に置いてください)
  exit: 3

後ろのモジュールの公開していない値を修飾名で使う形も、まず宣言を前に移すことを案内する。前に移すと、pub が要ることを報告する:

  $ cat > qualpriv.kel <<'KEL'
  > let f(): Int32 @ {} = M.h()
  > module M { let h(): Int32 = 1 }
  > KEL
  $ diktor qualpriv.kel; echo "exit: $?"
  ! qualpriv.kel:1:23: 型エラー: 未束縛の変数: M.h(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

  $ cat > qualpriv2.kel <<'KEL'
  > module M { let h(): Int32 = 1 }
  > let f(): Int32 @ {} = M.h()
  > KEL
  $ diktor qualpriv2.kel; echo "exit: $?"
  ! qualpriv2.kel:2:23: 型エラー: M.h は module M の外からは参照できません(pub を付けてください)
  exit: 1

  $ cat > qualpriv_ok.kel <<'KEL'
  > module M { pub let h(): Int32 = 1 }
  > let f(): Int32 @ {} = M.h()
  > echoln(show(f()))
  > KEL
  $ diktor qualpriv_ok.kel; echo "exit: $?"
  1
  exit: 0

コマンド行に並べたファイルは、書いた順に連結した 1 個のファイルとして扱う。前のファイルから後ろのファイルの値は使えず、並べる順を替えれば通る:

  $ cat > file_f.kel <<'KEL'
  > let f(): Int32 @ {} = g()
  > KEL

  $ cat > file_g.kel <<'KEL'
  > let g(): Int32 @ {} = 1
  > KEL
  $ diktor file_f.kel file_g.kel; echo "exit: $?"
  ! file_f.kel:1:23: 型エラー: 未束縛の変数: g(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  exit: 1
  $ diktor file_g.kel file_f.kel; echo "exit: $?"
  exit: 0

型検査は、インスタンス宣言を実行する前にメソッドを呼ぶかどうかを調べない。実行時エラーになるかどうかは、実行の順序で決まる。
標準環境の Show[Option[_]] の前提として使う形と、その場で呼ぶ無名関数の中で使う形は、実行時エラーになる:

  $ cat > instopt.kel <<'KEL'
  > newtype N(Int32)
  > let n = N(12)
  > echoln(show(Some(n)))
  > type instance Show[N] { let show(N(x)) = show(x) }
  > KEL
  $ diktor instopt.kel; echo "exit: $?"
  実行時エラー: Show[N] のインスタンスは宣言より前の位置では使えません(実行はまだ実体を持ちません。インスタンス宣言を使用より前に置いてください)
  exit: 3

  $ cat > instlam.kel <<'KEL'
  > newtype N(Int32)
  > let n = N(12)
  > echoln((fn() => show(n))())
  > type instance Show[N] { let show(N(x)) = show(x) }
  > KEL
  $ diktor instlam.kel; echo "exit: $?"
  実行時エラー: Show[N] のインスタンスは宣言より前の位置では使えません(実行はまだ実体を持ちません。インスタンス宣言を使用より前に置いてください)
  exit: 3

実行されない枝に書いた使用と、メソッドを呼ばずに値として指すだけの使用は、関数の本体の外にあっても正常に終わる:

  $ cat > instbranch.kel <<'KEL'
  > newtype N(Int32)
  > let n = N(12)
  > echoln(if false then show(n) else "x")
  > type instance Show[N] { let show(N(x)) = show(x) }
  > KEL
  $ diktor instbranch.kel; echo "exit: $?"
  x
  exit: 0

  $ cat > instref.kel <<'KEL'
  > newtype N(Int32)
  > let n = N(12)
  > let s: (N) => String = show
  > type instance Show[N] { let show(N(x)) = show(x) }
  > echoln(s(n))
  > KEL
  $ diktor instref.kel; echo "exit: $?"
  12
  exit: 0
