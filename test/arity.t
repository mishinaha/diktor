関数の呼び出し、perform、関数型どうしの単一化が「引数の個数が一致しません」と
報告するのは、比較する 2 つの引数の並びが、どちらもラベルのない閉じた並びで、個数が
違うときである(LangSpec §3.4)。名前付きの実引数を含む呼び出しは、型検査の前に構文エラーになる
(下の label と labelmore)。関数の呼び出しでは、呼び出し先の関数の行を呼び出し元の
行と単一化してから個数を比較するので、行のエラーがあればそちらを先に報告する(下の
rowfirst)。

呼び出しの実引数が仮引数より少ない場合と多い場合である。診断は、呼び出す関数の
仮引数の個数と、渡した個数を示す:

  $ cat > call0.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > let b(): Int32 = f()
  > KEL
  $ diktor --type-check call0.kel
  f : (Int32) => Int32
  ! call0.kel:2:18: 型エラー: 引数の個数が一致しません: 呼び出す関数は 1 個の引数を取りますが、0 個を渡しています
  [1]
  $ cat > call2.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > let b(): Int32 = f(1, 2)
  > KEL
  $ diktor --type-check call2.kel
  f : (Int32) => Int32
  ! call2.kel:2:18: 型エラー: 引数の個数が一致しません: 呼び出す関数は 1 個の引数を取りますが、2 個を渡しています
  [1]

perform の引数の個数も同じように検査する:

  $ cat > perf0.kel <<'KEL'
  > effect Ask = { ask: (Int32) => Int32 }
  > let f(): Int32 @ Ask = perform ask()
  > KEL
  $ diktor --type-check perf0.kel
  ! perf0.kel:2:24: 型エラー: 引数の個数が一致しません: 操作 ask は 1 個の引数を取りますが、0 個を渡しています
  [1]

1 引数の関数を要求する位置に、0 引数の無名関数を渡す形である。with _ は引数のない
無名関数を渡す(LangSpec §6.5)ので同じ診断になる。診断は 2 つの矢印の型と引数の個数を示す:

  $ cat > lam.kel <<'KEL'
  > let one[A, E](body: (Int32) => A @ E): A @ E = body(5)
  > let b(): Int32 = one(fn() => 2)
  > KEL
  $ diktor --type-check lam.kel
  one : ((Int32) => A @ R1) => A @ R1
  ! lam.kel:2:22: 型エラー: 引数の個数が一致しません: () => _A と (Int32) => _B(引数は 0 個と 1 個です)
  [1]
  $ cat > withw.kel <<'KEL'
  > let one[A, E](body: (Int32) => A @ E): A @ E = body(5)
  > let b(): Int32 = {
  >   with _ = one()
  >   2
  > }
  > KEL
  $ diktor --type-check withw.kel
  one : ((Int32) => A @ R1) => A @ R1
  ! withw.kel:3:3: 型エラー: 引数の個数が一致しません: () => _A と (Int32) => _B(引数は 0 個と 1 個です)
  [1]

型注釈の矢印と初期化式の矢印で、引数の個数が違う形:

  $ cat > ann.kel <<'KEL'
  > let g: (Int32) => Int32 = fn() => 2
  > KEL
  $ diktor --type-check ann.kel
  ! ann.kel:1:5: 型エラー: 注釈された型を満たしません(引数の個数が一致しません: (Int32) => Int32 と () => _A(引数は 1 個と 0 個です))
  [1]

名前付き引数はコンストラクタの外では使えない(LangSpec §5.3)ので、個数を比べる前に構文エラーになる。
label は、渡す個数と仮引数の個数がどちらも 1 の形である。
labelmore は、1 個の引数を取る f に 2 個を渡す形である。どちらも、前の束縛 f の型は表示されない:

  $ cat > label.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > let b(): Int32 = f(x = 1)
  > KEL
  $ diktor --type-check label.kel
  label.kel:2:18: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  [2]
  $ cat > labelmore.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > let b(): Int32 = f(1, y = 2)
  > KEL
  $ diktor --type-check labelmore.kel
  labelmore.kel:2:18: 構文エラー: 関数の呼び出しに名前付き引数は使えません(名前付き引数を使えるのはコンストラクタだけです)
  [2]

rowfirst は、@ Console の f を、@ {} の本体から引数を渡さずに呼び出す形である。個数も
違うが、先に行う行の単一化が、Console がないことを報告する:

  $ cat > rowfirst.kel <<'KEL'
  > let f(x: Int32): Int32 @ Console = x
  > let b(): Int32 @ {} = f()
  > KEL
  $ diktor --type-check rowfirst.kel
  f : (Int32) => Int32 @ {Console}
  ! rowfirst.kel:2:23: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

newtype のコンストラクタのフィールドが関数型である場合、pub の値束縛の型注釈、
インスタンスメソッドとクラス宣言の型の比較でも、診断は 2 つの矢印の型と引数の個数を示す:

  $ cat > ctor.kel <<'KEL'
  > newtype Fn1 = Fn1((Int32) => Int32)
  > let v = Fn1(fn() => 1)
  > KEL
  $ diktor --type-check ctor.kel
  ! ctor.kel:2:9: 型エラー: 引数の個数が一致しません: () => _A と (Int32) => Int32 @ {}(引数は 0 個と 1 個です)
  [1]
  $ cat > pubv.kel <<'KEL'
  > pub let h: (Int32) => Int32 = fn() => 1
  > KEL
  $ diktor --type-check pubv.kel
  ! pubv.kel:1:9: 型エラー: 注釈された型を満たしません(引数の個数が一致しません: (Int32) => Int32 @ {} と () => _A(引数は 1 個と 0 個です))
  [1]
  $ cat > inst.kel <<'KEL'
  > type class Sh[A] {
  >   val sh: (A) => Int32
  > }
  > type instance Sh[Int32] {
  >   let sh() = 1
  > }
  > KEL
  $ diktor --type-check inst.kel
  ! inst.kel:5:7: 型エラー: インスタンスメソッド sh がクラス宣言の型を満たしません(引数の個数が一致しません: () => Int32 と (Int32) => Int32 @ {}(引数は 0 個と 1 個です))
  [1]

呼び出しの引数の個数は、実引数を検査する前に比較する。実引数の中に別のエラーが
あっても、個数の不一致を呼び出しの位置で先に報告する:

  $ cat > first.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > let b(): Int32 = f(nosuch, 2)
  > KEL
  $ diktor --type-check first.kel
  f : (Int32) => Int32
  ! first.kel:2:18: 型エラー: 引数の個数が一致しません: 呼び出す関数は 1 個の引数を取りますが、2 個を渡しています
  [1]

個数が合う呼び出しは型検査に通り、実行できる:

  $ cat > ok.kel <<'KEL'
  > let zero[A, E](body: () => A @ E): A @ E = body()
  > let one[A, E](body: (Int32) => A @ E): A @ E = body(5)
  > let f(x: Int32, y: Int32): Int32 = x + y
  > let a(): Int32 = {
  >   with _ = zero()
  >   1
  > }
  > let b(): Int32 = {
  >   with x = one()
  >   x
  > }
  > echoln(show(a() + b() + f(1, 2)))
  > KEL
  $ diktor ok.kel
  9

perform の引数に書いた無名関数の引数の個数が違う場合も、操作の型の矢印と
比較して、個数についてのメッセージで報告する。この操作の型の矢印は @ を省略しているので、
行は閉じた空の行である:

  $ cat > perfarity.kel <<'KEL'
  > effect Reg = { reg: ((Int32) => Int32) => Unit }
  > let use(): Unit @ Reg = perform reg(fn(x, y) => x)
  > KEL
  $ diktor --type-check perfarity.kel
  ! perfarity.kel:2:37: 型エラー: 引数の個数が一致しません: (_A, _B) => _A と (Int32) => Int32 @ {}(引数は 2 個と 1 個です)
  [1]
  $ cat > perfarity0.kel <<'KEL'
  > effect Reg = { reg: ((Int32) => Int32) => Unit }
  > let use(): Unit @ Reg = perform reg(fn() => 1)
  > KEL
  $ diktor --type-check perfarity0.kel
  ! perfarity0.kel:2:37: 型エラー: 引数の個数が一致しません: () => _A と (Int32) => Int32 @ {}(引数は 0 個と 1 個です)
  [1]
