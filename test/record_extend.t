レコードの拡張 `{l = e extends r}` の型付けのテストである(LangSpec §7.2)。
`extends` の右の式の型がすでにレコード型なら、型検査器は、その行をそのまま使って拡張した行を作る。
そうでなければ、右の式の型を新しい行変数のレコードと単一化する。
どちらの経路でも、推論する型、一般化の範囲、リージョンの脱出の検査、診断は同じ規則に従う。
期待出力を変えるときは dune promote で更新し、差分を目で確認する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

右の式の型の決まり方
====================

右に、開いた行を持つ引数(opened、bare)、注釈のない引数(unann、twice)、
フィールドを先に選択した引数(selected)、`run` の結果(from_run)、
一般化しない let を含むブロック(from_block)、`match` と `if` の結果(from_match、from_if)、
型パラメータを含むレコード(tparam)、除去と更新の結果(restr、upd)を書く:

  $ diktor --repl <<'EOF2'
  > let opened[R](p: {x: Int32 extends R}) = {a = 1 extends p}
  > let bare[R](p: {extends R}) = {a = 1 extends {b = 2 extends p}}
  > let unann(p) = {a = 1 extends {b = "b" extends p}}
  > let twice(p) = ({a = 1 extends p}, {b = 2 extends p})
  > let selected(p) = {a = p.x extends p}
  > let from_run() = {a = 1 extends run h { let r = Ref.new(1); {b = Ref.get(r), c = "c"} }}
  > let from_block() = {a = 1 extends { let r = (fn(z) => z)({b = Nil, f = fn(y) => y}); r }}
  > let from_match(o) = {a = 1 extends (o match { case Some(p) => p case None => {b = 0i32, c = Nil} })}
  > let from_if(c, p, q) = {a = 1 extends (if c then p else q)}
  > let tparam[A, B](x: A, y: B) = {a = x extends {b = y, c = Cons(x, Nil)}}
  > let restr(p) = {a = 1 extends p \ a}
  > let upd(p) = {a = 1 extends {p with b = 2}}
  > opened({x = 1, y = "y"})
  > unann((1, 2))
  > from_run()
  > from_block()
  > tparam("s", 2.5)
  > EOF2
  opened : ({x: Int32 extends R1}) => {a: Int32, x: Int32 extends R1} = <fn>
  bare : ({extends R1}) => {a: Int32, b: Int32 extends R1} = <fn>
  unann : ({extends R1}) => {a: Int32, b: String extends R1} = <fn>
  twice : ({extends R1}) => ({a: Int32 extends R1}, {b: Int32 extends R1}) = <fn>
  selected : ({x: A extends R1}) => {a: A, x: A extends R1} = <fn>
  from_run : () => {a: Int32, b: Int32, c: String} = <fn>
  from_block : () => {a: Int32, b: List[A], f: (B) => B} = <fn>
  from_match : (Option[{b: Int32, c: List[A]}]) => {a: Int32, b: Int32, c: List[A]} = <fn>
  from_if : (Boolean, {extends R1}, {extends R1}) => {a: Int32 extends R1} = <fn>
  tparam : (A, B) => {a: A, b: B, c: List[A]} = <fn>
  restr : ({a: A extends R1}) => {a: Int32 extends R1} = <fn>
  upd : ({b: A extends R1}) => {a: Int32, b: Int32 extends R1} = <fn>
  _ : {a: Int32, x: Int32, y: String} = {a = 1, x = 1, y = "y"}
  _ : {a: Int32, b: String, _item: Int32, _item: Int32} = {a = 1, b = "b", _item = 1, _item = 2}
  _ : {a: Int32, b: Int32, c: String} = {a = 1, b = 1, c = "c"}
  _ : {a: Int32, b: List[_A], f: (_B) => _B} = {a = 1, b = Nil, f = <fn>}
  _ : {a: String, b: Float64, c: List[String]} = {a = "s", b = 2.5, c = Cons("s", Nil)}

一般化の範囲
============

内側の束縛は、自分の引数の型だけを一般化する。
外側の引数の型を含む行は、一般化しない(inner と outer):

  $ diktor --repl <<'EOF2'
  > let inner(x) = { let k(y) = {a = x extends {b = y}}; (k(1), k("s")) }
  > let outer(x) = { let k(y) = {a = y extends x}; (k(1), k("s"), x.b) }
  > inner(true)
  > outer({b = 0.5})
  > EOF2
  inner : (A) => ({a: A, b: Int32}, {a: A, b: String}) = <fn>
  outer : ({b: A extends R1}) => ({a: Int32, b: A extends R1}, {a: String, b: A extends R1}, A) = <fn>
  _ : ({a: Boolean, b: Int32}, {a: Boolean, b: String}) = ({a = true, b = 1}, {a = true, b = "s"})
  _ : ({a: Int32, b: Float64}, {a: String, b: Float64}, Float64) = ({a = 1, b = 0.5}, {a = "s", b = 0.5}, 0.5)

一般化しない束縛の型に残った型変数は、その束縛を拡張した値の束縛でも一般化しない。
2 つの型で使うと型エラーになる(mono):

  $ cat > mono.kel <<'KEL'
  > let f() = {
  >   let r = (fn(z) => z)({b = Nil})
  >   let s = {a = 1 extends r}
  >   let x: List[Int32] = s.b
  >   let y: List[String] = s.b
  >   (x, y)
  > }
  > KEL
  $ diktor --type-check mono.kel
  ! mono.kel:5:7: 型エラー: 注釈された型を満たしません(型が一致しません: String と Int32)
  [1]

外側の引数の型も、内側の束縛で拡張した値を通して 2 つの型には使えない(shared):

  $ cat > shared.kel <<'KEL'
  > let g(x) = {
  >   let k() = {a = 1 extends {b = x}}
  >   let p: Int32 = k().b
  >   let q: String = k().b
  >   (p, q)
  > }
  > KEL
  $ diktor --type-check shared.kel
  ! shared.kel:4:7: 型エラー: 注釈された型を満たしません(型が一致しません: String と Int32)
  [1]

リージョンの脱出
================

`run` のリージョン変数を含むレコードは、拡張の右でも `run` の外へ出せない(esc1)。
行の奥のフィールドに含まれていても、関数のエフェクト行だけに含まれていても同じである(esc2、esc3):

  $ cat > esc1.kel <<'KEL'
  > let f() = {a = 1 extends run h { {b = Ref.new(0)} }}
  > KEL
  $ diktor --type-check esc1.kel
  ! esc1.kel:1:26: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]
  $ cat > esc2.kel <<'KEL'
  > let f() = {a = 1 extends run h { {b = 1 extends {c = 2, d = Ref.new(0)}} }}
  > KEL
  $ diktor --type-check esc2.kel
  ! esc2.kel:1:26: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]
  $ cat > esc3.kel <<'KEL'
  > let f() = {a = 1 extends run h { let r = Ref.new(0); {get = fn() => Ref.get(r)} }}
  > KEL
  $ diktor --type-check esc3.kel
  ! esc3.kel:1:26: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]

右がレコードでない式
====================

右の型がレコードでなければ型エラーになる。診断は、期待する型を行変数のレコードで表示する(bad1、bad2、bad3):

  $ cat > bad1.kel <<'KEL'
  > let r = {a = 1 extends 3i32}
  > KEL
  $ diktor --type-check bad1.kel
  ! bad1.kel:1:9: 型エラー: 型が一致しません: Int32 と {extends _R1}
  [1]
  $ cat > bad2.kel <<'KEL'
  > let r(x: String) = {a = 1 extends {b = 2 extends x}}
  > KEL
  $ diktor --type-check bad2.kel
  ! bad2.kel:1:35: 型エラー: 型が一致しません: String と {extends _R1}
  [1]
  $ cat > bad3.kel <<'KEL'
  > let r[A](x: A) = {a = 1 extends x}
  > KEL
  $ diktor --type-check bad3.kel
  ! bad3.kel:1:18: 型エラー: スコープ付きの型が一致しません: ς1 と {extends _R1}
  [1]

型の決まっていない引数を自分自身の拡張と同じ型にする形は、無限の行になるので型エラーになる(inf):

  $ cat > inf.kel <<'KEL'
  > let f(c, p) = if c then p else {a = 1 extends p}
  > KEL
  $ diktor --type-check inf.kel
  ! inf.kel:1:15: 型エラー: occurs check に失敗しました(無限型が発生します)
  [1]

フィールドの多いリテラル
========================

フィールドが 60,000 個のレコードと、要素が 60,000 個のタプルを型検査する。
時間がフィールドの個数にほぼ比例すれば、制限時間の 10 秒より十分に早く終わる。
2 乗に比例すると、制限時間に収まらず、終了コードが 124 になる。

  $ python3 - <<'PY'
  > n = 60000
  > with open("big_rec.kel", "w") as f:
  >     f.write("let r = {" + ", ".join("f%d = %d" % (i, i) for i in range(n)) + "}\necholn(show(r.f0))\n")
  > with open("big_tup.kel", "w") as f:
  >     f.write("let t = (" + ", ".join(str(i) for i in range(n)) + ")\necholn(show(t._item))\n")
  > PY
  $ timeout 10 diktor --type-check big_rec.kel > big_rec.out; echo $?; grep -c "f59999: Int32}" big_rec.out
  0
  1
  $ timeout 10 diktor --type-check big_tup.kel > big_tup.out; echo $?; grep -o "Int32" big_tup.out | wc -l
  0
  60000

フィールドが 0 個の拡張
=======================

フィールドを 1 個も書かない `{extends e}` は、`e` と同じレコードを返す。
右がレコード、タプル、Unit、行変数で終わるレコードなら受理し、型は右の式の型になる。
右の型が決まっていなければ、行変数のレコードになる(f、j)。入れ子にも、選択の左にも書ける(u、g):

  $ cat > ext0.kel <<'KEL'
  > let r = {x = 1}
  > let s = {extends r}
  > let t: {x: Int32} = {extends r}
  > let u = {extends {extends r}}
  > let k = {extends ()}
  > let w = {extends (1, 2)}
  > let mk() = {extends {x = 2}}
  > let v = {extends mk()}
  > let h[R](p: {extends R}): {extends R} = {extends p}
  > let f(p) = {extends p}
  > let j(p) = { let q = {extends p}; q }
  > let g(p) = {extends p}.x
  > echoln(show(s.x + t.x + u.x + v.x))
  > echoln(show(w._0 + w._1 + h(r).x + f(w)._1 + j(r).x + g(r)))
  > echoln(show(k == ()))
  > KEL
  $ diktor --type-check ext0.kel
  r : {x: Int32}
  s : {x: Int32}
  t : {x: Int32}
  u : {x: Int32}
  k : {}
  w : (Int32, Int32)
  mk : () => {x: Int32}
  v : {x: Int32}
  h : ({extends R1}) => {extends R1}
  f : ({extends R1}) => {extends R1}
  j : ({extends R1}) => {extends R1}
  g : ({x: A extends R1}) => A
  _ : {}
  _ : {}
  _ : {}
  $ diktor ext0.kel
  5
  8
  true

構文木には、右の式を囲むノードが残る:

  $ cat > ext0ast.kel <<'KEL'
  > let r = {x = 1}
  > let s = {extends r}
  > KEL
  $ diktor --dump-ast ext0ast.kel
  (dlet (binding r = (extend x 1 {})))
  (dlet (binding s = (extend0 r)))

値制限は、右の式で判定する。右が構文上の値なら、束縛は一般化される(ext0gen):

  $ cat > ext0gen.kel <<'KEL'
  > let id = {extends {f = fn(x) => x}}
  > echoln(show(id.f(1)))
  > echoln(id.f("s"))
  > KEL
  $ diktor --type-check ext0gen.kel
  id : {f: (A) => A}
  _ : {}
  _ : {}
  $ diktor ext0gen.kel
  1
  s

末尾位置も、右の式で判定する。
関数の本体の末尾、操作節の末尾、`let rec` の右辺の中に書いた形は、
囲まずに書いた版と同じ KIR になる(ext0pos):

  $ cat > ext0pos.kel <<'KEL'
  > effect Ask = { ask: () => {n: Int32} }
  > let rec count(n, acc) = if n == 0 then acc else {extends count(n - 1, {c = acc.c + 1})}
  > let q() = {n = (perform ask()).n + 1}
  > let a = q() handle { case ask() => {extends resume({n = 41})} }
  > let b = {
  >   let rec down(n) = if n == 0 then {d = 0} else {extends down(n - 1)}
  >   down(3)
  > }
  > echoln(show(count(1000, {c = 0}).c))
  > echoln(show(a.n + b.d))
  > KEL
  $ diktor ext0pos.kel
  1000
  42
  $ sed 's/{extends \(.*\)}/\1/' ext0pos.kel > ext0plain.kel; grep -c extends ext0plain.kel || true
  0
  $ diktor ext0plain.kel
  1000
  42
  $ diktor --emit-ir-text ext0pos.kirt ext0pos.kel
  $ diktor --emit-ir-text ext0plain.kirt ext0plain.kel
  $ sed 's/ext0plain\.kel/ext0pos.kel/' ext0plain.kirt | cmp - ext0pos.kirt; echo $?
  0

右がレコードでなければ、フィールドが 1 個以上の拡張と同じ型エラーになる。
数値、文字列、関数、コンストラクタの値、newtype の値、型パラメータの型の値のどれも書けない(z1〜z6):

  $ cat > z1.kel <<'KEL'
  > let n: Int32 = {extends 42}
  > KEL
  $ diktor --type-check z1.kel
  ! z1.kel:1:16: 型エラー: {extends _R1} は Integral のインスタンスではありません
  [1]
  $ cat > z2.kel <<'KEL'
  > let s: String = {extends "a"}
  > KEL
  $ diktor --type-check z2.kel
  ! z2.kel:1:17: 型エラー: 型が一致しません: String と {extends _R1}
  [1]
  $ cat > z3.kel <<'KEL'
  > let g = {extends fn(x: Int32) => x}
  > KEL
  $ diktor --type-check z3.kel
  ! z3.kel:1:9: 型エラー: 型が一致しません: (Int32) => Int32 と {extends _R1}
  [1]
  $ cat > z4.kel <<'KEL'
  > let o = {extends Some(1)}
  > KEL
  $ diktor --type-check z4.kel
  ! z4.kel:1:9: 型エラー: 型が一致しません: Option[_A] と {extends _R1}
  [1]
  $ cat > z5.kel <<'KEL'
  > newtype N = MkN({x: Int32})
  > let n = {extends MkN({x = 1})}
  > KEL
  $ diktor --type-check z5.kel
  ! z5.kel:2:9: 型エラー: 型が一致しません: N と {extends _R1}
  [1]
  $ cat > z6.kel <<'KEL'
  > let f[A](x: A): A = {extends x}
  > KEL
  $ diktor --type-check z6.kel
  ! z6.kel:1:21: 型エラー: スコープ付きの型が一致しません: ς1 と {extends _R1}
  [1]

右の型が決まっていない関数は、レコードだけを受け取る。レコードでない引数を渡すと型エラーになる(z7):

  $ cat > z7.kel <<'KEL'
  > let f(x) = {extends x}
  > let a = f({x = 1})
  > let b = f(1)
  > KEL
  $ diktor --type-check z7.kel
  f : ({extends R1}) => {extends R1}
  a : {x: Int32}
  ! z7.kel:3:11: 型エラー: {extends _R1} は Integral のインスタンスではありません
  [1]

`let rec` の右辺に書いた無名関数を囲むと、右辺は関数の形でなくなる(z8):

  $ cat > z8.kel <<'KEL'
  > let rec f = {extends fn(x) => f(x)}
  > KEL
  $ diktor --type-check z8.kel
  ! z8.kel:1:1: 型エラー: let rec の右辺は関数でなければなりません
  [1]

ブロックの最後の式が、ブロックを囲んだ拡張であるときも、囲まずに書いた版と同じ KIR になる。
入れ子に囲んだ形と、操作節の本体に書いた形も同じである(ext0blk):

  $ cat > ext0blk.kel <<'KEL'
  > effect Ask = { ask: () => {n: Int32} }
  > let r = {x = 1}
  > let f() = {
  >   echoln("a")
  >   {extends { echoln("b"); r }}
  > }
  > let g() = {
  >   echoln("c")
  >   {extends {extends { echoln("d"); {extends { echoln("e"); r }} }}}
  > }
  > let q() = {n = (perform ask()).n + 1}
  > let a = q() handle {
  >   case ask() => {
  >     echoln("h")
  >     {extends { echoln("i"); resume({n = 41}) }}
  >   }
  > }
  > echoln(show(f().x + g().x + a.n))
  > KEL
  $ diktor ext0blk.kel
  h
  i
  a
  b
  c
  d
  e
  44
  $ sed -e ':a' -e 's/{extends \(.*\)}/\1/' -e 'ta' ext0blk.kel > ext0blkplain.kel; grep -c extends ext0blkplain.kel || true
  0
  $ diktor --emit-ir-text ext0blk.kirt ext0blk.kel
  $ diktor --emit-ir-text ext0blkplain.kirt ext0blkplain.kel
  $ sed 's/ext0blkplain\.kel/ext0blk.kel/' ext0blkplain.kirt | cmp - ext0blk.kirt; echo $?
  0

`with` の右辺の呼び出しを囲んだ形は、中の呼び出しに継続を渡す。
拡張は、継続を渡した呼び出しの全体を囲む。入れ子に囲んだ形、`_` で受ける形、トップレベルの形も同じで、
囲まずに書いた版と同じ KIR になる(ext0with):

  $ cat > ext0with.kel <<'KEL'
  > let g(n, k) = k(n)
  > let u(k) = k()
  > let h() = {
  >   with x = {extends g(1)}
  >   with y = {extends {extends g(x + 1)}}
  >   {a = x + y}
  > }
  > let w() = {
  >   with _ = {extends u()}
  >   echoln("in")
  > }
  > echoln(show(h().a))
  > w()
  > with z = {extends g(5)}
  > echoln(show(z))
  > KEL
  $ diktor ext0with.kel
  3
  in
  5
  $ sed -e ':a' -e 's/{extends \(.*\)}/\1/' -e 'ta' ext0with.kel > ext0withplain.kel; grep -c extends ext0withplain.kel || true
  0
  $ diktor --emit-ir-text ext0with.kirt ext0with.kel
  $ diktor --emit-ir-text ext0withplain.kirt ext0withplain.kel
  $ sed 's/ext0withplain\.kel/ext0with.kel/' ext0withplain.kirt | cmp - ext0with.kirt; echo $?
  0
  $ cat > ext0withast.kel <<'KEL'
  > let g(n, k) = k(n)
  > with z = {extends g(5)}
  > z
  > KEL
  $ diktor --dump-ast ext0withast.kel
  (dlet (binding g (params n k) = (apply k (extend _item n {}))))
  (exp (extend0 (apply g (extend _item 5 (extend _item (fn (z) z) {})))))

囲んだ式が呼び出しでなければ、囲まずに書いたときと同じ構文エラーになる(z9):

  $ cat > z9.kel <<'KEL'
  > let r = {a = 1}
  > let h() = {
  >   with x = {extends {extends r}}
  >   x
  > }
  > KEL
  $ diktor --type-check z9.kel
  z9.kel:3:30: 構文エラー: with の右辺は関数呼び出しでなければなりません
  [2]
