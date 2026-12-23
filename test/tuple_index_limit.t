タプルの要素の選択 t._N の添字 N の上限を固定する(§8)。
上限は 10000 で、上限を超える添字は構文エラーになり、終了コード 2 で終了する。
診断は添字の名前の位置を指す。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

## 上限の前後

10001 要素のタプルの最後の要素は、添字 10000 で選べる:

  $ awk 'BEGIN { s = "let t = (0"; for (i = 1; i <= 10000; i++) s = s ", " i; print s ")"; print "echoln(show(t._10000))" }' > til_last.kel
  $ diktor til_last.kel; echo "exit: $?"
  10000
  exit: 0

10002 要素のタプルには 10002 番目の要素があるが、添字 10001 では選べない:

  $ awk 'BEGIN { s = "let t = (0"; for (i = 1; i <= 10001; i++) s = s ", " i; print s ")"; print "echoln(show(t._10001))" }' > til_over.kel
  $ diktor til_over.kel; echo "exit: $?"
  til_over.kel:2:15: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

要素の足りないタプルでは、上限までの添字は型エラーに、上限を超える添字は構文エラーになる:

  $ cat > til_short.kel <<'EOF'
  > echoln(show((0, 1)._10000))
  > EOF
  $ diktor til_short.kel; echo "exit: $?"
  ! til_short.kel:1:13: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

  $ cat > til_short2.kel <<'EOF'
  > echoln(show((0, 1)._10001))
  > EOF
  $ diktor til_short2.kel; echo "exit: $?"
  til_short2.kel:1:20: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

上限の検査は構文解析で行うので、受け手の型が決まっていない式でも結果は同じである:

  $ cat > til_param.kel <<'EOF'
  > let f(t) = t._10001
  > EOF
  $ diktor til_param.kel; echo "exit: $?"
  til_param.kel:1:14: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

  $ cat > til_hole.kel <<'EOF'
  > let f(): Int32 = ???._10001
  > EOF
  $ diktor til_hole.kel; echo "exit: $?"
  til_hole.kel:1:22: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

構文エラーのあるファイルは評価しないので、前の行の出力も出ない:

  $ cat > til_chain.kel <<'EOF'
  > echoln("before")
  > let t = ((1, 2), 3)
  > echoln(show(t
  >   ._0
  >   ._30000000))
  > EOF
  $ diktor til_chain.kel; echo "exit: $?"
  til_chain.kel:5:4: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

## 整数に収まらない桁数

桁数がいくつでも、診断は同じである:

  $ cat > til_huge.kel <<'EOF'
  > echoln(show((0, 1)._4611686018427387904))
  > EOF
  $ diktor til_huge.kel; echo "exit: $?"
  til_huge.kel:1:20: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

  $ cat > til_huge2.kel <<'EOF'
  > echoln(show((0, 1)._99999999999999999999))
  > EOF
  $ diktor til_huge2.kel; echo "exit: $?"
  til_huge2.kel:1:20: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

## 先頭の 0

先頭の 0 は値を変えないので、0 を並べて桁数を増やしても上限を超えない:

  $ cat > til_zero.kel <<'EOF'
  > let t = (1, 2)
  > echoln(show(t._00))
  > echoln(show(t._0001))
  > echoln(show(t._000000000000000000000000000001))
  > EOF
  $ diktor til_zero.kel; echo "exit: $?"
  1
  2
  2
  exit: 0

  $ cat > til_zero2.kel <<'EOF'
  > echoln(show((0, 1)._0010000))
  > EOF
  $ diktor til_zero2.kel; echo "exit: $?"
  ! til_zero2.kel:1:13: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

  $ cat > til_zero3.kel <<'EOF'
  > echoln(show((0, 1)._0010001))
  > EOF
  $ diktor til_zero3.kel; echo "exit: $?"
  til_zero3.kel:1:20: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2

## 選択の添字ではない名前

上限が当てはまるのは選択の添字だけである。
レコードのラベルには _ と数字だけの名前を書けず、数の大きさによらず、上限とは別の構文エラーになる:

  $ cat > til_label.kel <<'EOF'
  > let r = {_10001 = 5}
  > let {_10001 = x} = {r with _10001 = 6}
  > echoln(show(x))
  > EOF
  $ diktor til_label.kel; echo "exit: $?"
  til_label.kel:1:10: 構文エラー: レコードのラベルに _10001 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

大文字で始まる名前に続く名前はモジュールの要素を指し、選択の添字ではない:

  $ cat > til_module.kel <<'EOF'
  > module M {
  >   pub let _10001: Int32 = 7
  > }
  > echoln(show(M._10001))
  > EOF
  $ diktor til_module.kel; echo "exit: $?"
  7
  exit: 0

## 構文木とトークン列の表示

--type-check と --dump-ast は、同じ構文エラーで終了する。
--dump-tokens は構文解析をしないので、添字をそのまま表示する:

  $ diktor --type-check til_short2.kel; echo "exit: $?"
  til_short2.kel:1:20: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2
  $ diktor --dump-ast til_huge2.kel; echo "exit: $?"
  til_huge2.kel:1:20: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  exit: 2
  $ diktor --dump-tokens til_huge2.kel | grep _9; echo "exit: $?"
     1  _99999999999999999999
  exit: 0

## 対話的な実行

上限を超える添字を書いた入力は受理されず、次の入力へ進む:

  $ diktor --repl <<'EOF'; echo "exit: $?"
  > let t = (1, 2)
  > t._1
  > t._10001
  > t._99999999999999999999
  > t._0001
  > EOF
  t : (Int32, Int32) = (1, 2)
  _ : Int32 = 2
  <stdin>:3:3: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  <stdin>:4:3: 構文エラー: タプルの添字が大きすぎます(処理系の上限は 10000 です)
  _ : Int32 = 2
  exit: 0
