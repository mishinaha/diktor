let のパターンに書けるリテラルと構造的ヴァリアントのテストである。
トップレベルとブロックの let の最も外側には、節のパターンと同じ形を書ける(§11.1)。
書けないのは、小文字で始まる名前に引数を付けた形だけである。その形は関数束縛として読む。

数値、負の数値、文字列、真偽値のリテラル。値が一致すれば何も束縛せずに進む。
パターンが値を網羅しないので、警告が出る:

  $ cat > llp1.kel <<'KEL'
  > let 1 = 1
  > let -1 = 0 - 1
  > let "s" = "s"
  > let true = true
  > let 1.5 = 1.5
  > let 0x10 = 16
  > echoln("ok")
  > KEL
  $ diktor llp1.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  ⚠ match が非網羅的です。たとえば "" が漏れています
  ⚠ match が非網羅的です。たとえば false が漏れています
  ⚠ match が非網羅的です。たとえば 0.0 が漏れています
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  ok
  exit: 0

構造的ヴァリアント。引数のある形は、引数のパターンの変数を束縛する:

  $ cat > llp2.kel <<'KEL'
  > let #A(x) = #A(3)
  > let #B = #B
  > let #P(a, b): #P(Int32, String) = #P(1, "s")
  > echoln(show(x) + b + show(a))
  > KEL
  $ diktor llp2.kel; echo "exit: $?"
  3s1
  exit: 0
  $ diktor --type-check llp2.kel; echo "exit: $?"
  _ : {}
  exit: 0

値が一致しないときは、実行時エラーになる:

  $ cat > llp3.kel <<'KEL'
  > echoln("before")
  > let 2 = 1
  > echoln("after")
  > KEL
  $ diktor llp3.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  before
  実行時エラー: パターンに値が一致しません: 1
  exit: 3
  $ cat > llp4.kel <<'KEL'
  > let "a" = "b"
  > KEL
  $ diktor llp4.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば "" が漏れています
  実行時エラー: パターンに値が一致しません: "b"
  exit: 3
  $ cat > llp5.kel <<'KEL'
  > let f(v: #A(Int32) | #B): Int32 = { let #A(n) = v; n }
  > echoln(show(f(#A(1))))
  > echoln(show(f(#B)))
  > KEL
  $ diktor llp5.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば #B(_) が漏れています
  1
  実行時エラー: パターンに値が一致しません: #B
  exit: 3

--strict-exhaustive は、網羅しないパターンの警告をエラーにする:

  $ diktor --strict-exhaustive llp1.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  ⚠ match が非網羅的です。たとえば "" が漏れています
  ⚠ match が非網羅的です。たとえば false が漏れています
  ⚠ match が非網羅的です。たとえば 0.0 が漏れています
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  exit: 1

ブロックの中の let でも同じである:

  $ cat > llp6.kel <<'KEL'
  > let f(n: Int32): Int32 = {
  >   let 1 = n
  >   let #A(y) = #A(n + 1)
  >   y
  > }
  > echoln(show(f(1)))
  > echoln(show(f(2)))
  > KEL
  $ diktor llp6.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  2
  実行時エラー: パターンに値が一致しません: 2
  exit: 3

型の合わないリテラルは型エラーになる。let true = 1 は、真偽値のパターンを整数に照合する:

  $ cat > llp7.kel <<'KEL'
  > let x = true
  > let true = 1
  > KEL
  $ diktor llp7.kel; echo "exit: $?"
  ! llp7.kel:2:5: 型エラー: Boolean は Integral のインスタンスではありません
  exit: 1
  $ cat > llp8.kel <<'KEL'
  > let "s" = 1
  > KEL
  $ diktor llp8.kel; echo "exit: $?"
  ! llp8.kel:1:5: 型エラー: String は Integral のインスタンスではありません
  exit: 1

小文字で始まる名前に引数を付けた形は、関数束縛として読む。予約語は名前にならないので、構文エラーになる:

  $ cat > llp9.kel <<'KEL'
  > let true(x) = 1
  > KEL
  $ diktor llp9.kel; echo "exit: $?"
  llp9.kel:1:9: 構文エラー: 付近のトークンを確認してください
  exit: 2

let rec、pub let、module の本体、インスタンスの本体は、それぞれの規則でパターンの束縛を拒否する:

  $ cat > llp10.kel <<'KEL'
  > let rec 1 = 1
  > KEL
  $ diktor llp10.kel; echo "exit: $?"
  ! llp10.kel:1:1: 型エラー: let rec の右辺は関数でなければなりません
  exit: 1
  $ cat > llp11.kel <<'KEL'
  > let rec f(x: Int32): Int32 = x
  > and #A(y) = #A(1)
  > KEL
  $ diktor llp11.kel; echo "exit: $?"
  ! llp11.kel:1:1: 型エラー: let rec の右辺は関数でなければなりません
  exit: 1
  $ cat > llp12.kel <<'KEL'
  > pub let 1 = 1
  > KEL
  $ diktor llp12.kel; echo "exit: $?"
  ! llp12.kel:1:9: 型エラー: pub な宣言には完全な型注釈が必要です(返り値の型注釈がありません)
  exit: 1
  $ cat > llp13.kel <<'KEL'
  > module M { let 1 = 1 }
  > KEL
  $ diktor llp13.kel; echo "exit: $?"
  ! llp13.kel:1:12: 型エラー: module 内の let はパターン束縛にできません: module M
  exit: 1
  $ cat > llp14.kel <<'KEL'
  > type class C[A] { val m: (A) => Int32 }
  > type instance C[Int32] { let 1 = 1 }
  > KEL
  $ diktor llp14.kel; echo "exit: $?"
  ! llp14.kel:2:1: 型エラー: インスタンス本体の let は名前束縛でなければなりません
  exit: 1

対話的な実行。パターンの途中で入力が切れたときは、続きを待つ:

  $ diktor --repl <<'KEL'
  > let #A(x) =
  > #A(3)
  > x
  > let 1
  > = 1
  > let 2 = 1
  > let true = 1
  > let "s" = "s"
  > KEL
  x : Int32 = 3
  _ : Int32 = 3
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  ⚠ match が非網羅的です。たとえば 0 が漏れています
  実行時エラー: パターンに値が一致しません: 1
  ! <stdin>:7:5: 型エラー: Boolean は Integral のインスタンスではありません
  ⚠ match が非網羅的です。たとえば "" が漏れています
