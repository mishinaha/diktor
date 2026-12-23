t._N は、タプル t の N + 1 番目の要素を選ぶ(§8)。
レコードのラベル _0 のフィールドを選ぶ式ではない。
_ と数字だけの名前はレコードのラベルに書けないので、そのラベルを持つレコードからの選択は、ラベルの位置の構文エラーになる。

  $ cat > tin1.kel <<'EOF'
  > let r = {_0 = 1, x = 2}
  > echoln(show(r._0))
  > EOF
  $ diktor tin1.kel; echo "exit: $?"
  tin1.kel:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

並べて書いたラベルでは、最初に書いたものを報告する。選択の番号にはよらない。

  $ cat > tin2.kel <<'EOF'
  > let r = {_0 = 1, _1 = 2}
  > echoln(show(r._1))
  > EOF
  $ diktor tin2.kel; echo "exit: $?"
  tin2.kel:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

選んだ番号と違う番号のラベルも、同じ構文エラーになる。

  $ cat > tin3.kel <<'EOF'
  > let r = {_1 = 1}
  > echoln(show(r._0))
  > EOF
  $ diktor tin3.kel; echo "exit: $?"
  tin3.kel:1:10: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

引数の型の注釈に書いたレコード型のラベルも、同じ構文エラーになる。

  $ cat > tin4.kel <<'EOF'
  > let f(r: {_0: Int32}): Int32 = r._0
  > echoln(show(f({_0 = 1})))
  > EOF
  $ diktor tin4.kel; echo "exit: $?"
  tin4.kel:1:11: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

型検査だけを行うときも同じ診断になる。構文エラーなので、型は 1 つも表示しない。

  $ diktor --type-check tin1.kel; echo "exit: $?"
  tin1.kel:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

タプルの要素の数を超える番号は、ラベル _item がないという型エラーになる。

  $ cat > tin5.kel <<'EOF'
  > let t = (1, 2)
  > echoln(show(t._5))
  > EOF
  $ diktor tin5.kel; echo "exit: $?"
  ! tin5.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

受け手の型が決まっていない位置(型を注釈していない引数)から選択する式は、構文エラーにならない。
構文エラーになるのは、その関数に渡すレコードのラベルである。

  $ cat > tin6.kel <<'EOF'
  > let f(r) = r._0
  > echoln(show(f({_0 = 1})))
  > EOF
  $ diktor tin6.kel; echo "exit: $?"
  tin6.kel:2:16: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

_ の後に数字でない文字が続く名前はラベルに書ける。そのレコードからの t._N の選択は、型エラーになる。

  $ cat > tin7.kel <<'EOF'
  > let r = {x = 1, _a = 2}
  > echoln(show(r._0))
  > EOF
  $ diktor tin7.kel; echo "exit: $?"
  ! tin7.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

開いたレコードの型の注釈に書いたラベルも、同じ構文エラーになる。

  $ cat > tin8.kel <<'EOF'
  > let f[R](r: {_0: Int32 extends R}) = r._0
  > echoln(show(f({_0 = 1})))
  > EOF
  $ diktor tin8.kel; echo "exit: $?"
  tin8.kel:1:14: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

タプルの要素の選択は通る。

  $ cat > tin9.kel <<'EOF'
  > let t = (1, "a", true)
  > echoln(show(t._0))
  > echoln(t._1)
  > echoln(show(t._2))
  > EOF
  $ diktor tin9.kel; echo "exit: $?"
  1
  a
  true
  exit: 0
