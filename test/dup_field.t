1 つのコンストラクタに、同じ名前のフィールドを 2 個以上宣言できないことのテストである(LangSpec §10.1)。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

同じ名前のフィールドを 2 個宣言すると型エラーになる。位置は 2 個目のフィールドの型である:

  $ cat > dup1.kel <<'KEL'
  > newtype P = C(a: Int32, a: Int32)
  > echoln("ok")
  > KEL
  $ diktor dup1.kel; echo "exit: $?"
  ! dup1.kel:1:28: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  exit: 1

型名と同じ名前のコンストラクタを 1 個だけ持つ略記でも、フィールドの型が違っても同じである:

  $ cat > dup2.kel <<'KEL'
  > newtype P(a: Int32, a: String)
  > KEL
  $ diktor --type-check dup2.kel; echo "exit: $?"
  ! dup2.kel:1:24: 型エラー: フィールド a が二重に宣言されています(コンストラクタ P)
  exit: 1

間に別のフィールドを挟む形と、2 個目のコンストラクタの中の重複:

  $ cat > dup3.kel <<'KEL'
  > newtype P[A] =
  >     C(a: A)
  >   | D(a: A, b: Int32, String,
  >       a: A)
  > KEL
  $ diktor --type-check dup3.kel; echo "exit: $?"
  ! dup3.kel:4:10: 型エラー: フィールド a が二重に宣言されています(コンストラクタ D)
  exit: 1

3 個の重複の診断は、2 個目のフィールドを指す 1 個だけである:

  $ cat > dup4.kel <<'KEL'
  > newtype P = C(a: Int32, a: Int64, a: String)
  > KEL
  $ diktor --type-check dup4.kel; echo "exit: $?"
  ! dup4.kel:1:28: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  exit: 1

2 つの名前が重複するときは、書いた順で先に現れる 2 個目のフィールドを指す:

  $ cat > dup5.kel <<'KEL'
  > newtype P = C(a: Int32, b: Int32, b: Int64, a: Int64)
  > KEL
  $ diktor --type-check dup5.kel; echo "exit: $?"
  ! dup5.kel:1:38: 型エラー: フィールド b が二重に宣言されています(コンストラクタ C)
  exit: 1

pub newtype と、module の中の newtype:

  $ cat > dup6.kel <<'KEL'
  > pub newtype P = C(a: Int32, a: Int32)
  > KEL
  $ diktor --type-check dup6.kel; echo "exit: $?"
  ! dup6.kel:1:32: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  exit: 1
  $ cat > dup7.kel <<'KEL'
  > module M {
  >   pub newtype P = C(a: Int32, a: Int32)
  > }
  > KEL
  $ diktor --type-check dup7.kel; echo "exit: $?"
  ! dup7.kel:2:34: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  exit: 1

import した先のファイルの宣言でも同じである:

  $ cat > main.kel <<'KEL'
  > from "./dup6" import {P}
  > echoln("ok")
  > KEL
  $ diktor main.kel; echo "exit: $?"
  ! dup6.kel:1:32: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  exit: 1

フィールドの型の診断は、重複の診断より先に出る。型の診断が、重複より後ろのフィールドやコンストラクタにあっても同じである:

  $ cat > order1.kel <<'KEL'
  > newtype P = C(a: Int32, a: Nope)
  > KEL
  $ diktor --type-check order1.kel; echo "exit: $?"
  ! order1.kel:1:28: 型エラー: 未知の型: Nope
  exit: 1
  $ cat > order2.kel <<'KEL'
  > newtype P = C(a: Int32, a: Int32) | D(Nope)
  > KEL
  $ diktor --type-check order2.kel; echo "exit: $?"
  ! order2.kel:1:39: 型エラー: 未知の型: Nope
  exit: 1
  $ cat > order3.kel <<'KEL'
  > newtype P[E: EffectRow] = C(a: Int32, a: Int32, E)
  > KEL
  $ diktor --type-check order3.kel; echo "exit: $?"
  ! order3.kel:1:49: 型エラー: コンストラクタ C のフィールドの型のカインドが Type ではありません: R1 :: EffectRow
  exit: 1
  $ cat > order4.kel <<'KEL'
  > pub newtype P = C(a: Int32, a: () => Int32)
  > KEL
  $ diktor --type-check order4.kel; echo "exit: $?"
  ! order4.kel:1:32: 型エラー: pub な newtype のフィールドには完全な型注釈が必要です(注釈の中の矢印に @ がありません)
  exit: 1

コンストラクタ名の重複の診断は、フィールドの重複の診断より後である:

  $ cat > order5.kel <<'KEL'
  > newtype P = C(Int32) | C(a: Int32, a: Int32)
  > KEL
  $ diktor --type-check order5.kel; echo "exit: $?"
  ! order5.kel:1:39: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  exit: 1

重複のない宣言は受理される。
別のコンストラクタや別の型のフィールドとは、名前が同じでもよい。名前のないフィールドは、何個でも並べられる:

  $ cat > ok1.kel <<'KEL'
  > newtype P = C(a: Int32, b: Int32) | D(a: Int32, Int32, Int32)
  > newtype Q = E(a: Int32)
  > let f(p: P): Int32 @ {} = p match {
  >   case C(a = x, b = y) => x + y
  >   case D(a = x, y, z) => x * y * z
  > }
  > let E(a = e) = E(a = 5)
  > echoln(show(f(C(b = 1, a = 2))) + " " + show(f(D(a = 2, 3, 4))) + " " + show(e))
  > KEL
  $ diktor ok1.kel; echo "exit: $?"
  3 24 5
  exit: 0

レコードの行は、同じラベルを 2 個以上持てる。コンストラクタのフィールドの型に書いたレコードでも同じである:

  $ cat > ok2.kel <<'KEL'
  > newtype P = C(r: {a: Int32, a: String}, a: Int32)
  > let C(r = {a = x, a = y}, a = z) = C({a = 1, a = "s"}, 2)
  > echoln(show(x) + y + show(z))
  > KEL
  $ diktor ok2.kel; echo "exit: $?"
  1s2
  exit: 0

型パラメータのリストの中の重複も型エラーである(LangSpec §3.2。`test/dup_tparam.t`):

  $ cat > ok3.kel <<'KEL'
  > newtype P[A, A] = C(a: A)
  > let C(a = x) = C(1)
  > echoln(show(x))
  > KEL
  $ diktor ok3.kel; echo "exit: $?"
  ! ok3.kel:1:14: 型エラー: 型パラメータ A が二重に宣言されています
  exit: 1

対話的な実行で、重複のある宣言は受理されず、セッションは続く。同じ名前の型とコンストラクタを宣言し直せる:

  $ diktor --repl <<'KEL'
  > newtype P = C(a: Int32, a: Int32)
  > C(1, 2)
  > newtype P = C(a: Int32, b: Int32)
  > C(b = 1, a = 2)
  > KEL
  ! <stdin>:1:28: 型エラー: フィールド a が二重に宣言されています(コンストラクタ C)
  ! <stdin>:2:1: 型エラー: 未知のコンストラクタ: C
  _ : P = C(2, 1)
