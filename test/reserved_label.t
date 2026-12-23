_ に 10 進の数字だけが続く名前(_0、_12、_00)は、タプルの要素の選択 t._N のための名前である(§8)。
レコードのラベルと、コンストラクタの名前付きフィールドの宣言には書けない。
書くと、その名前の位置の構文エラーになる。

## レコードの式

フィールド:

  $ cat > rl_exp.kel <<'EOF'
  > let r = {x = 1, _0 = 2}
  > echoln("ok")
  > EOF
  $ diktor rl_exp.kel; echo "exit: $?"
  rl_exp.kel:1:17: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ diktor --type-check rl_exp.kel; echo "exit: $?"
  rl_exp.kel:1:17: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ diktor --dump-ast rl_exp.kel; echo "exit: $?"
  rl_exp.kel:1:17: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

_item のフィールドと並べて書いても、同じである:

  $ cat > rl_dual.kel <<'EOF'
  > let n = {_0 = 1, _item = 2}
  > echoln(show(n._0))
  > EOF
  $ diktor rl_dual.kel; echo "exit: $?"
  rl_dual.kel:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

extends の付いたレコードの式:

  $ cat > rl_extends.kel <<'EOF'
  > let r = {x = 1}
  > let s = {_0 = 9 extends r}
  > echoln("ok")
  > EOF
  $ diktor rl_extends.kel; echo "exit: $?"
  rl_extends.kel:2:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

省略記法。値の名前 _0 は書けるが、それをラベルにする形は書けない:

  $ cat > rl_short.kel <<'EOF'
  > let _0 = 3
  > let r = {_0, x = 2}
  > echoln("ok")
  > EOF
  $ diktor rl_short.kel; echo "exit: $?"
  rl_short.kel:2:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_short2.kel <<'EOF'
  > let _0 = 3
  > let r = {x = 2, _0}
  > echoln("ok")
  > EOF
  $ diktor rl_short2.kel; echo "exit: $?"
  rl_short2.kel:2:17: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

数字が 2 桁以上の名前と、先頭に 0 のある名前:

  $ cat > rl_digits.kel <<'EOF'
  > let r = {_12 = 1}
  > EOF
  $ diktor rl_digits.kel; echo "exit: $?"
  rl_digits.kel:1:10: 構文エラー: レコードのラベルに _12 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_zero.kel <<'EOF'
  > let r = {
  >   x = 1,
  >   _00 = 2
  > }
  > EOF
  $ diktor rl_zero.kel; echo "exit: $?"
  rl_zero.kel:3:3: 構文エラー: レコードのラベルに _00 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

## 更新と除去

  $ cat > rl_update.kel <<'EOF'
  > let r = {x = 1}
  > let p = {r with x = 2, _0 = 3}
  > echoln("ok")
  > EOF
  $ diktor rl_update.kel; echo "exit: $?"
  rl_update.kel:2:24: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

タプルの要素を更新の形で書き換えることもできない:

  $ cat > rl_update_tuple.kel <<'EOF'
  > let t = (1, 2)
  > let u = {t with _0 = 9}
  > echoln("ok")
  > EOF
  $ diktor rl_update_tuple.kel; echo "exit: $?"
  rl_update_tuple.kel:2:17: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

  $ cat > rl_restrict.kel <<'EOF'
  > let r = {x = 1}
  > let q = r \ _0
  > echoln("ok")
  > EOF
  $ diktor rl_restrict.kel; echo "exit: $?"
  rl_restrict.kel:2:13: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

## レコードのパターン

  $ cat > rl_pat.kel <<'EOF'
  > let r = {x = 1}
  > let {_0 = a} = r
  > echoln("ok")
  > EOF
  $ diktor rl_pat.kel; echo "exit: $?"
  rl_pat.kel:2:6: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_pat_case.kel <<'EOF'
  > let f(r: {x: Int32}): Int32 = r match { case {x = a, _1 = b} => a }
  > echoln("ok")
  > EOF
  $ diktor rl_pat_case.kel; echo "exit: $?"
  rl_pat_case.kel:1:54: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

省略記法:

  $ cat > rl_pat_short.kel <<'EOF'
  > let r = {x = 1}
  > let {_0} = r
  > echoln("ok")
  > EOF
  $ diktor rl_pat_short.kel; echo "exit: $?"
  rl_pat_short.kel:2:6: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_pat_short2.kel <<'EOF'
  > let f(r: {x: Int32}): Int32 = r match { case {x, _5, ...rest} => x }
  > echoln("ok")
  > EOF
  $ diktor rl_pat_short2.kel; echo "exit: $?"
  rl_pat_short2.kel:1:50: 構文エラー: レコードのラベルに _5 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

## レコードの型

  $ cat > rl_ty.kel <<'EOF'
  > let f(r: {_0: Int32}): Int32 = 1
  > echoln("ok")
  > EOF
  $ diktor rl_ty.kel; echo "exit: $?"
  rl_ty.kel:1:11: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_ty_alias.kel <<'EOF'
  > type T = {x: Int32, _3: Int32}
  > echoln("ok")
  > EOF
  $ diktor rl_ty_alias.kel; echo "exit: $?"
  rl_ty_alias.kel:1:21: 構文エラー: レコードのラベルに _3 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

開いたレコードの型と、RecordRow のパラメータに渡す型引数も、レコードの型として読む:

  $ cat > rl_ty_open.kel <<'EOF'
  > let f[R: RecordRow](r: {_0: Int32 extends R}): Int32 = 1
  > echoln("ok")
  > EOF
  $ diktor rl_ty_open.kel; echo "exit: $?"
  rl_ty_open.kel:1:25: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_ty_arg.kel <<'EOF'
  > newtype N[R: RecordRow] = MkN({extends R})
  > let f(n: N[{_0: Int32}]): Int32 = 1
  > echoln("ok")
  > EOF
  $ diktor rl_ty_arg.kel; echo "exit: $?"
  rl_ty_arg.kel:2:13: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

## コンストラクタの名前付きフィールド

宣言に書けない:

  $ cat > rl_ctor.kel <<'EOF'
  > newtype P(_0: Int32, y: Int32)
  > let P(_0 = a, y = b) = P(_0 = 1, y = 2)
  > echoln(show(a + b))
  > EOF
  $ diktor rl_ctor.kel; echo "exit: $?"
  rl_ctor.kel:1:11: 構文エラー: コンストラクタのフィールドの名前に _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_ctor2.kel <<'EOF'
  > newtype Q = A(Int32) | B(x: Int32, _7: Int32)
  > echoln("ok")
  > EOF
  $ diktor rl_ctor2.kel; echo "exit: $?"
  rl_ctor2.kel:1:36: 構文エラー: コンストラクタのフィールドの名前に _7 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

構築とパターンの名前付き引数は、構文の上では書ける。
その名前のフィールドは宣言できないので、フィールドがないという型エラーになる:

  $ cat > rl_ctor_use.kel <<'EOF'
  > newtype P(x: Int32, y: Int32)
  > let p = P(_0 = 1, y = 2)
  > echoln("ok")
  > EOF
  $ diktor rl_ctor_use.kel; echo "exit: $?"
  ! rl_ctor_use.kel:2:9: 型エラー: コンストラクタ P にフィールド _0 はありません
  exit: 1
  $ cat > rl_ctor_pat.kel <<'EOF'
  > newtype P(x: Int32, y: Int32)
  > let g(p: P): Int32 = p match { case P(_0 = a, y = b) => a }
  > echoln("ok")
  > EOF
  $ diktor rl_ctor_pat.kel; echo "exit: $?"
  ! rl_ctor_pat.kel:2:37: 型エラー: コンストラクタ P にフィールド _0 はありません
  exit: 1

## 構文エラーの順序

ラベルの検査は、そのフィールドを読み終えたところで行う。
ラベルより後ろにほかの構文エラーがあれば、ラベルを先に報告する:

  $ cat > rl_order1.kel <<'EOF'
  > let r = {_0 = 1}
  > let = 3
  > EOF
  $ diktor rl_order1.kel; echo "exit: $?"
  rl_order1.kel:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

フィールドを読み終える前の構文エラーは、そちらを報告する:

  $ cat > rl_order2.kel <<'EOF'
  > let r = {_0 = }
  > EOF
  $ diktor rl_order2.kel; echo "exit: $?"
  rl_order2.kel:1:15: 構文エラー: 付近のトークンを確認してください
  exit: 2

## 変わらない形

値の名前、引数の名前、型パラメータ、パターンの変数には書ける。
レコードのパターンの右辺と、残りを受ける変数は、ラベルではない:

  $ cat > rl_value.kel <<'EOF'
  > let _0 = 5
  > echoln(show(_0))
  > let f(_1: Int32): Int32 = _1
  > echoln(show(f(4)))
  > let g[_2](x: _2): _2 = x
  > echoln(show(g(6)))
  > let h(p: (Int32, Int32)): Int32 = p match { case (_0, _1) => _0 + _1 }
  > echoln(show(h((3, 4))))
  > let {x = _3} = {x = 8}
  > echoln(show(_3))
  > let {..._4} = {x = 9}
  > echoln(show(_4.x))
  > EOF
  $ diktor rl_value.kel; echo "exit: $?"
  5
  4
  6
  7
  8
  9
  exit: 0

モジュールの値:

  $ cat > rl_module.kel <<'EOF'
  > module M {
  >   pub let _0: Int32 = 7
  > }
  > echoln(show(M._0))
  > EOF
  $ diktor rl_module.kel; echo "exit: $?"
  7
  exit: 0

タプルの要素の選択と、ラベル _item を直接書く形:

  $ cat > rl_item.kel <<'EOF'
  > let t = (1, 2)
  > echoln(show(t._0))
  > let r = {_item = 3, _item = 4}
  > echoln(show(r._1))
  > echoln(show((r \ _item)._item))
  > let {_item = a, _item = b} = t
  > echoln(show(a + b))
  > EOF
  $ diktor rl_item.kel; echo "exit: $?"
  1
  4
  4
  3
  exit: 0

_ の後に数字でない文字のある名前と、_ で始まらない名前は、ラベルに書ける:

  $ cat > rl_other.kel <<'EOF'
  > let s = {_a = 1, _0a = 2, a_0 = 3, _0_ = 4}
  > echoln(show(s._a + s._0a + s.a_0 + s._0_))
  > newtype P(_a: Int32, _1x: Int32)
  > let P(_a = a, _1x = b) = P(_a = 1, _1x = 2)
  > echoln(show(a + b))
  > EOF
  $ diktor rl_other.kel; echo "exit: $?"
  10
  3
  exit: 0

関数の呼び出し、perform、構造的ヴァリアントとそのパターンの引数に書いたラベルは、
名前によらず、それぞれの構文エラーになる:

  $ cat > rl_call.kel <<'EOF'
  > let f(x: Int32): Int32 = x
  > echoln(show(f(_0 = 1)))
  > EOF
  $ diktor rl_call.kel; echo "exit: $?"
  rl_call.kel:2:13: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > rl_perform.kel <<'EOF'
  > effect E = { op: (Int32) => Int32 }
  > let r = (perform op(_0 = 3)) handle { case op(x) => resume(x + 1) }
  > echoln(show(r))
  > EOF
  $ diktor rl_perform.kel; echo "exit: $?"
  rl_perform.kel:2:10: 構文エラー: perform に名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  exit: 2
  $ cat > rl_variant.kel <<'EOF'
  > let v = #A(_0 = 1)
  > EOF
  $ diktor rl_variant.kel; echo "exit: $?"
  rl_variant.kel:1:9: 構文エラー: #Foo(...) にラベル付き引数は使えません
  exit: 2
  $ cat > rl_variant_pat.kel <<'EOF'
  > let f(v) = v match {
  >   case #A(_0 = x) => x
  > }
  > EOF
  $ diktor rl_variant_pat.kel; echo "exit: $?"
  rl_variant_pat.kel:2:8: 構文エラー: #Foo(...) パターンにラベル付き引数は使えません
  exit: 2

## 対話環境

構文エラーになった入力は捨てられ、セッションは続く:

  $ cat > rl_repl.txt <<'EOF'
  > let r = {_0 = 1}
  > let _0 = 2
  > {x = _0}
  > EOF
  $ diktor --repl < rl_repl.txt; echo "exit: $?"
  <stdin>:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  _0 : Int32 = 2
  _ : {x: Int32} = {x = 2}
  exit: 0

## 波括弧の型のほかの位置

ヴァリアントの引数に書いたレコードの型も、レコードの型である:

  $ cat > rl_ty_variant.kel <<'EOF'
  > let f(v: #A({_0: Int32})): Int32 = 1
  > echoln("ok")
  > EOF
  $ diktor rl_ty_variant.kel; echo "exit: $?"
  rl_ty_variant.kel:1:14: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

名前と型の組は、波括弧の型がレコードの型かエフェクト行かを決める前に読む。
エフェクト行を書く位置でも、同じ構文エラーになる。
_ と数字だけでない名前は、エフェクト行にフィールドを書いたという型エラーのままである:

  $ cat > rl_eff.kel <<'EOF'
  > let f(x: Int32): Int32 @ {_0: Int32} = x
  > echoln("ok")
  > EOF
  $ diktor rl_eff.kel; echo "exit: $?"
  rl_eff.kel:1:27: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_eff2.kel <<'EOF'
  > let g(h: (Int32) => Int32 @ {_1: Int32, Console}): Int32 = 1
  > echoln("ok")
  > EOF
  $ diktor rl_eff2.kel; echo "exit: $?"
  rl_eff2.kel:1:30: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_eff3.kel <<'EOF'
  > let f(x: Int32): Int32 @ {_a: Int32} = x
  > echoln("ok")
  > EOF
  $ diktor rl_eff3.kel; echo "exit: $?"
  ! rl_eff3.kel:1:26: 型エラー: エフェクト行にフィールド _a は書けません
  exit: 1

## 式の位置の波括弧

名前 1 個だけを囲んだ波括弧は、式の位置ではブロックである。
ラベルを書いていないので、値の名前 _0 を書ける。
レコードのパターンの位置では、ラベルの省略記法である:

  $ cat > rl_block.kel <<'EOF'
  > let _0 = 3
  > let v = {_0}
  > echoln(show(v))
  > EOF
  $ diktor rl_block.kel; echo "exit: $?"
  3
  exit: 0

## 型引数の位置の波括弧

VariantRow のパラメータに渡す型引数に書いた波括弧の型も、同じ構文エラーになる:

  $ cat > rl_ty_varg.kel <<'EOF'
  > newtype V[Q: VariantRow] = MkV(Int32)
  > let g(v: V[{_0: Int32}]): Int32 = 1
  > echoln("ok")
  > EOF
  $ diktor rl_ty_varg.kel; echo "exit: $?"
  rl_ty_varg.kel:2:13: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

## 入れ子のレコード

フィールドを読み終えるのは、内側のレコードが先である。
内側と外側の両方に書いたときは、内側のラベルを報告する:

  $ cat > rl_nest.kel <<'EOF'
  > let r = {_0 = {_1 = 1}}
  > EOF
  $ diktor rl_nest.kel; echo "exit: $?"
  rl_nest.kel:1:16: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_nest2.kel <<'EOF'
  > let r = {x = {_1 = 1}, _0 = 2}
  > EOF
  $ diktor rl_nest2.kel; echo "exit: $?"
  rl_nest2.kel:1:15: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_nest_ty.kel <<'EOF'
  > let f(r: {_0: {_1: Int32}}): Int32 = 1
  > EOF
  $ diktor rl_nest_ty.kel; echo "exit: $?"
  rl_nest_ty.kel:1:16: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_nest_pat.kel <<'EOF'
  > let {_0 = {_1 = a}} = 1
  > EOF
  $ diktor rl_nest_pat.kel; echo "exit: $?"
  rl_nest_pat.kel:1:12: 構文エラー: レコードのラベルに _1 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

## 閉じていない波括弧

フィールドを読み終えた後で波括弧が閉じない形は、ラベルを報告する:

  $ cat > rl_open1.kel <<'EOF'
  > let f(r: {_0: Int32 ]): Int32 = 1
  > EOF
  $ diktor rl_open1.kel; echo "exit: $?"
  rl_open1.kel:1:11: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_open2.kel <<'EOF'
  > let r = {_0 = 1, ]
  > EOF
  $ diktor rl_open2.kel; echo "exit: $?"
  rl_open2.kel:1:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
  $ cat > rl_open3.kel <<'EOF'
  > newtype P(_0: Int32 ]
  > EOF
  $ diktor rl_open3.kel; echo "exit: $?"
  rl_open3.kel:1:11: 構文エラー: コンストラクタのフィールドの名前に _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2

式とパターンのフィールドは、右辺の続きを書けるあいだは読み終えていない。
右辺のすぐ後ろのトークンが誤りのときは、そちらを報告する:

  $ cat > rl_open4.kel <<'EOF'
  > let r = {_0 = 1 ]
  > EOF
  $ diktor rl_open4.kel; echo "exit: $?"
  rl_open4.kel:1:17: 構文エラー: 付近のトークンを確認してください
  exit: 2
  $ cat > rl_open5.kel <<'EOF'
  > let {_0 = a ] = 1
  > EOF
  $ diktor rl_open5.kel; echo "exit: $?"
  rl_open5.kel:1:13: 構文エラー: 付近のトークンを確認してください
  exit: 2

## 型エラーとの順序

構文エラーなので、ラベルより前の行に型エラーがあっても、ラベルを報告する:

  $ cat > rl_tyerr.kel <<'EOF'
  > let z: Int32 = "s"
  > let r = {_0 = 1}
  > EOF
  $ diktor rl_tyerr.kel; echo "exit: $?"
  rl_tyerr.kel:2:10: 構文エラー: レコードのラベルに _0 は書けません(_ と数字だけの名前は、タプルの要素の選択 t._N のためのものです。LangSpec §8)
  exit: 2
