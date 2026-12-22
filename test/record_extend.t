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
