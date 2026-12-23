t._N は、タプル t の N + 1 番目の要素を選ぶ(§8)。
レコードのラベル _0 のフィールドを選ぶ式ではない。
受け手が、_ と数字だけの表記のラベルを持つ閉じたレコードと分かっているときは、診断に補足を付ける。

  $ cat > tin1.kel <<'EOF'
  > let r = {_0 = 1, x = 2}
  > echoln(show(r._0))
  > EOF
  $ diktor tin1.kel; echo "exit: $?"
  ! tin1.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)(._N はタプルの要素を選びます。ラベル _0 のフィールドは選択では取り出せません。LangSpec §8)
  exit: 1

要素の番号が 1 以上のときは、ラベル _item の除去が先に失敗する。補足は同じである。

  $ cat > tin2.kel <<'EOF'
  > let r = {_0 = 1, _1 = 2}
  > echoln(show(r._1))
  > EOF
  $ diktor tin2.kel; echo "exit: $?"
  ! tin2.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)(._N はタプルの要素を選びます。ラベル _0 のフィールドは選択では取り出せません。LangSpec §8)
  exit: 1

選んだ番号と同じラベルがなくても、_ と数字だけの表記のラベルが 1 つあれば補足を付ける。

  $ cat > tin3.kel <<'EOF'
  > let r = {_1 = 1}
  > echoln(show(r._0))
  > EOF
  $ diktor tin3.kel; echo "exit: $?"
  ! tin3.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)(._N はタプルの要素を選びます。ラベル _0 のフィールドは選択では取り出せません。LangSpec §8)
  exit: 1

引数の型を注釈した関数の本体でも、受け手の型は分かっている。

  $ cat > tin4.kel <<'EOF'
  > let f(r: {_0: Int32}): Int32 = r._0
  > echoln(show(f({_0 = 1})))
  > EOF
  $ diktor tin4.kel; echo "exit: $?"
  ! tin4.kel:1:32: 型エラー: ラベル _item がありません(行は閉じています)(._N はタプルの要素を選びます。ラベル _0 のフィールドは選択では取り出せません。LangSpec §8)
  exit: 1

型検査だけを行うときも同じ診断になる。

  $ diktor --type-check tin1.kel; echo "exit: $?"
  r : {_0: Int32, x: Int32}
  ! tin1.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)(._N はタプルの要素を選びます。ラベル _0 のフィールドは選択では取り出せません。LangSpec §8)
  exit: 1

タプルの要素の数を超える番号には、補足を付けない。

  $ cat > tin5.kel <<'EOF'
  > let t = (1, 2)
  > echoln(show(t._5))
  > EOF
  $ diktor tin5.kel; echo "exit: $?"
  ! tin5.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

受け手の型が決まっていない位置(型を注釈していない引数)には、補足を付けない。

  $ cat > tin6.kel <<'EOF'
  > let f(r) = r._0
  > echoln(show(f({_0 = 1})))
  > EOF
  $ diktor tin6.kel; echo "exit: $?"
  ! tin6.kel:2:15: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

_ と数字だけの表記のラベルを持たないレコードには、補足を付けない。

  $ cat > tin7.kel <<'EOF'
  > let r = {x = 1, _a = 2}
  > echoln(show(r._0))
  > EOF
  $ diktor tin7.kel; echo "exit: $?"
  ! tin7.kel:2:13: 型エラー: ラベル _item がありません(行は閉じています)
  exit: 1

開いたレコードの型を注釈した引数では、行が閉じていないので、別の診断になる。補足は付けない。

  $ cat > tin8.kel <<'EOF'
  > let f[R](r: {_0: Int32 extends R}) = r._0
  > echoln(show(f({_0 = 1})))
  > EOF
  $ diktor tin8.kel; echo "exit: $?"
  ! tin8.kel:1:38: 型エラー: 行 ς1 は注釈で固定された行変数なので、ラベル _item を追加できません(注釈側に _item を(必要なら引数つきで)書き足してください)
  exit: 1

タプルの要素の選択は、補足の有無によらず、これまでどおり通る。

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
