名前付き引数の検査である(LangSpec §5.3)。
名前付き引数を使えるのはコンストラクタだけである。
関数の呼び出しと perform に書くと、構文エラー(終了コード 2)にする。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

位置引数の内部のラベル _item を書いた形も拒否する。位置引数と混ぜても同じである:

  $ cat > n01fun.kel <<'KEL'
  > let f(a: Int32): Int32 = a + 1
  > echoln(show(f(_item = 1)))
  > KEL
  $ diktor n01fun.kel; echo "exit: $?"
  n01fun.kel:2:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n02label.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > let b(): Int32 = f(x = 1)
  > KEL
  $ diktor n02label.kel; echo "exit: $?"
  n02label.kel:2:18: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n03mixed.kel <<'KEL'
  > let f(a: Int32, b: Int32): Int32 = a - b
  > echoln(show(f(5, _item = 3)))
  > KEL
  $ diktor n03mixed.kel; echo "exit: $?"
  n03mixed.kel:2:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2

perform の引数:

  $ cat > n04perform.kel <<'KEL'
  > effect E = { op: (Int32) => Int32 }
  > let r = (perform op(_item = 3)) handle { case op(x) => resume(x + 1) }
  > echoln(show(r))
  > KEL
  $ diktor n04perform.kel; echo "exit: $?"
  n04perform.kel:2:10: 構文エラー: perform に名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2

型クラスのメソッド、修飾した名前、extern で宣言した関数、無名関数、フィールドの関数、引数の関数の呼び出し:

  $ cat > n05method.kel <<'KEL'
  > echoln(show(_item = 3))
  > KEL
  $ diktor n05method.kel; echo "exit: $?"
  n05method.kel:1:8: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n06qualified.kel <<'KEL'
  > echoln(Show.show(_item = 3))
  > KEL
  $ diktor n06qualified.kel; echo "exit: $?"
  n06qualified.kel:1:8: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n07extern.kel <<'KEL'
  > extern "C" let sqrt(x: Float64): Float64
  > echoln(show(sqrt(x = 4.0)))
  > KEL
  $ diktor n07extern.kel; echo "exit: $?"
  n07extern.kel:2:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n08lambda.kel <<'KEL'
  > echoln(show((fn(x) => x + 1)(_item = 1)))
  > KEL
  $ diktor n08lambda.kel; echo "exit: $?"
  n08lambda.kel:1:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n12field.kel <<'KEL'
  > let r = {a = fn(x) => x + 1}
  > echoln(show(r.a(x = 3)))
  > KEL
  $ diktor n12field.kel; echo "exit: $?"
  n12field.kel:2:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n11unknown.kel <<'KEL'
  > let g(f) = f(x = 1)
  > echoln("ok")
  > KEL
  $ diktor n11unknown.kel; echo "exit: $?"
  n11unknown.kel:1:12: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2

末尾ブロックの付いた呼び出しと、with の呼び出し:

  $ cat > n09trailing.kel <<'KEL'
  > let twice(a: Int32, f: () => Int32): Int32 = a + f()
  > echoln(show(twice(_item = 1) { 2 }))
  > KEL
  $ diktor n09trailing.kel; echo "exit: $?"
  n09trailing.kel:2:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n10with.kel <<'KEL'
  > let call[A, E](a: Int32, k: (Int32) => A @ E): A @ E = k(a)
  > with x = call(_item = 1)
  > echoln(show(x))
  > KEL
  $ diktor n10with.kel; echo "exit: $?"
  n10with.kel:2:10: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2

誤りが入れ子になっているときは、内側の呼び出しを先に報告する。コンストラクタの結果をもう一度呼び出す形は、関数の呼び出しである:

  $ cat > n13inner.kel <<'KEL'
  > let f(a: Int32): Int32 = a
  > echoln(show(f(x = f(y = 1))))
  > KEL
  $ diktor n13inner.kel; echo "exit: $?"
  n13inner.kel:2:19: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > n14ctorresult.kel <<'KEL'
  > newtype P = P(a: Int32)
  > let r = P(1)(a = 2)
  > KEL
  $ diktor n14ctorresult.kel; echo "exit: $?"
  n14ctorresult.kel:2:9: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2

コンストラクタの引数、module で修飾したコンストラクタの引数、レコード式のラベルには使える:

  $ cat > n20okctor.kel <<'KEL'
  > newtype P = P(a: Int32, b: Int32)
  > let p = P(b = 2, 1)
  > p match { case P(x, b = y) => echoln(show(x) + "," + show(y)) }
  > KEL
  $ diktor n20okctor.kel; echo "exit: $?"
  1,2
  exit: 0
  $ cat > n21okmodulector.kel <<'KEL'
  > module M { pub newtype P = P(a: Int32) }
  > M.P(a = 3) match { case M.P(a = x) => echoln(show(x)) }
  > KEL
  $ diktor n21okmodulector.kel; echo "exit: $?"
  3
  exit: 0
  $ cat > n22okrecord.kel <<'KEL'
  > let f(r: {_item: Int32}): Int32 = r._item
  > let g(r: {x: Int32}): Int32 = r.x
  > echoln(show(f({_item = 1}) + g({x = 2})))
  > KEL
  $ diktor n22okrecord.kel; echo "exit: $?"
  3
  exit: 0

構造的ヴァリアントのペイロードと resume の引数も、前から構文エラーである:

  $ cat > n23variant.kel <<'KEL'
  > let x = #Ok(x = 1)
  > KEL
  $ diktor n23variant.kel; echo "exit: $?"
  n23variant.kel:1:9: 構文エラー: #Foo(...) にラベル付き引数は使えません
  exit: 2
  $ cat > n24resume.kel <<'KEL'
  > effect E = { op: (Int32) => Int32 }
  > let r = (perform op(3)) handle { case op(x) => resume(x = 1) }
  > KEL
  $ diktor n24resume.kel; echo "exit: $?"
  n24resume.kel:2:48: 構文エラー: resume の引数にラベルは付けられません
  exit: 2

対話的な実行では、この誤りの後も次の入力を受け付ける:

  $ diktor --repl <<'EOF2'
  > let f(a: Int32): Int32 = a + 1
  > f(a = 1)
  > f(1)
  > EOF2
  f : (Int32) => Int32 = <fn>
  <stdin>:2:1: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  _ : Int32 = 2

ほかの構文エラーと同じく、誤りを報告した行までで入力を捨てる。
複数の行に書いた入力の途中なら、残りの行は新しい入力として読む。そのため、次の leak は実行される:

  $ diktor --repl <<'EOF2'
  > let f(a: Int32): Int32 = a + 1
  > let z(): {} @ Console = {
  >   f(a = 1)
  >   echoln("leak")
  > }
  > f(1)
  > EOF2
  f : (Int32) => Int32 = <fn>
  <stdin>:3:3: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  leak
  <stdin>:5:1: 構文エラー: 付近のトークンを確認してください
  _ : Int32 = 2
