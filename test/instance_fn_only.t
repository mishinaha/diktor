インスタンスのメソッドは、関数束縛で書く(§12.2)。
値束縛(let m = e)で書いたメソッドは、初期化式が無名関数であっても、型エラーになる。
診断はメソッドの名前を指す。

関数束縛と let rec の関数束縛は受理する:

  $ cat > ifo1.kel <<'KEL'
  > type class Sz[A] { val sz: (A) => Int32; val dbl: (A) => Int32 }
  > newtype B = B(Int32)
  > type instance Sz[B] {
  >   let sz(b) = b match { case B(n) => n }
  >   let rec dbl(b) = b match { case B(n) => if n == 0 then 0 else 2 + dbl(B(n - 1)) }
  > }
  > echoln(show(sz(B(3)) + dbl(B(3))))
  > KEL
  $ diktor ifo1.kel; echo "exit: $?"
  9
  exit: 0

値束縛は拒否する。点なしの定義:

  $ cat > ifo2.kel <<'KEL'
  > newtype B = B(Int32)
  > let size_of(b: B): Int32 = 1
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let sz = size_of }
  > KEL
  $ diktor ifo2.kel; echo "exit: $?"
  ! ifo2.kel:4:27: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  exit: 1

無名関数の値束縛、型を注釈した値束縛、値でない初期化式:

  $ cat > ifo3.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let sz = fn(b) => 1 }
  > KEL
  $ diktor ifo3.kel; echo "exit: $?"
  ! ifo3.kel:3:27: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  exit: 1
  $ cat > ifo4.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let sz: (B) => Int32 = fn(b) => 1 }
  > KEL
  $ diktor ifo4.kel; echo "exit: $?"
  ! ifo4.kel:3:27: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  exit: 1
  $ cat > ifo5.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let sz = { echoln("init"); fn(b) => 1 } }
  > KEL
  $ diktor ifo5.kel; echo "exit: $?"
  ! ifo5.kel:3:27: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  exit: 1

let rec の値束縛と、再帰群の一部だけが値束縛の形:

  $ cat > ifo6.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let rec sz = fn(b) => 1 }
  > KEL
  $ diktor ifo6.kel; echo "exit: $?"
  ! ifo6.kel:3:31: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  exit: 1
  $ cat > ifo7.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32; val dbl: (A) => Int32 }
  > type instance Sz[B] {
  >   let rec sz(b) = dbl(b)
  >   and dbl = fn(b) => 2
  > }
  > KEL
  $ diktor ifo7.kel; echo "exit: $?"
  ! ifo7.kel:5:7: 型エラー: インスタンスのメソッド dbl は関数束縛で書かなければなりません(let dbl(x) = ... の形)
  exit: 1

前提付きインスタンスと、メソッド自身が制約を持つクラスでも同じである:

  $ cat > ifo8.kel <<'KEL'
  > newtype Box[A] = Box(A)
  > type instance[A: Show] Show[Box[_]] { let show = ??? }
  > KEL
  $ diktor ifo8.kel; echo "exit: $?"
  ! ifo8.kel:2:43: 型エラー: インスタンスのメソッド show は関数束縛で書かなければなりません(let show(x) = ... の形)
  exit: 1
  $ cat > ifo8b.kel <<'KEL'
  > type class P[A] { val pp[B: Show]: (A, B) => String }
  > newtype N = N(Int32)
  > type instance P[N] { let pp = fn(a, b) => show(b) }
  > KEL
  $ diktor ifo8b.kel; echo "exit: $?"
  ! ifo8b.kel:3:26: 型エラー: インスタンスのメソッド pp は関数束縛で書かなければなりません(let pp(x) = ... の形)
  exit: 1

パターンの束縛は、これまでどおり別の診断で拒否する:

  $ cat > ifo9.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let (sz, t) = (fn(b) => 1, 2) }
  > KEL
  $ diktor ifo9.kel; echo "exit: $?"
  ! ifo9.kel:3:1: 型エラー: インスタンス本体の let は名前束縛でなければなりません
  exit: 1

この検査は、インスタンスの本体を登録する走査で行う。
走査は、宣言の本体を順に検査するより前に行うので、前のほうにある宣言の型エラーより先に報告される:

  $ cat > ifo10.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > let bad: Int32 = "s"
  > type instance Sz[B] { let sz = fn(b) => 1 }
  > KEL
  $ diktor ifo10.kel; echo "exit: $?"
  ! ifo10.kel:4:27: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  exit: 1

インスタンス宣言は式を評価しない。メソッドの本体の ??? は、メソッドを呼ぶまで評価されない。
宣言の位置で 1 回だけ行う初期化は、トップレベルの値束縛に書いて、関数束縛から呼ぶ:

  $ cat > ifo11.kel <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32; val hole: (A) => Int32 }
  > let table = { echoln("init table"); 3 }
  > echoln("before")
  > type instance Sz[B] {
  >   let sz(b) = table
  >   let hole(b) = ???
  > }
  > echoln("after")
  > echoln(show(sz(B(1))))
  > echoln(show(sz(B(1))))
  > echoln(show(hole(B(1))))
  > KEL
  $ diktor ifo11.kel; echo "exit: $?"
  init table
  before
  after
  3
  3
  実行時エラー: ??? に到達しました
  exit: 3

結果の型に現れない制約が残る実装は、let rec の関数束縛でも曖昧性エラーになる:

  $ cat > ifo12.kel <<'KEL'
  > type class C[A] { val cm: (A) => A @ {} }
  > let read_[A: Show](s: String): A = ???
  > let idf[A](x: A): A = x
  > type instance C[Int32] { let rec cm(x) = { show(read_("z")); if x == 0i32 then x else cm(x - 1i32) } }
  > KEL
  $ diktor ifo12.kel; echo "exit: $?"
  ! ifo12.kel:4:44: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1

対話的な実行でも同じである:

  $ diktor --repl <<'KEL'
  > newtype B = B(Int32)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance Sz[B] { let sz = fn(b) => 1 }
  > type instance Sz[B] { let sz(b) = 1 }
  > sz(B(2))
  > KEL
  ! <stdin>:3:27: 型エラー: インスタンスのメソッド sz は関数束縛で書かなければなりません(let sz(x) = ... の形)
  _ : Int32 = 1
