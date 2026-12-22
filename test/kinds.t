newtype と型エイリアスの型パラメータについて、カインドの決まり方を期待出力と比較するゴールデンテストである。
行の中に書く EffectRow エイリアス、高カインドの型変数の定義域、値の型の位置とエフェクト位置でのカインドの照合も扱う。
期待出力を変えるときは dune promote で更新し、差分を目で確認する。

newtype と型エイリアスの型パラメータのカインドは、パラメータに書いた形だけで決まる(LangSpec §3.2、sample.kel:246-249)。
[E: EffectRow]、[R: RecordRow]、[Q: VariantRow]、[h: Region] はカインドの注釈であり、[F[_]] は型構成子のパラメータである。
[_] も注釈も書かなければ、カインドは Type である。
本体やほかの宣言での使い方は、カインドを決めない。
型引数の読み方は、対応するパラメータのカインドによって変わる(sample.kel:252-255)。
例には、sample.kel §9 の `newtype Callback[E: EffectRow] = Callback(() => Unit @ E)`(sample.kel:509)を使う。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

EffectRow のパラメータを持つ newtype を宣言できる。
その型引数には、行変数も具体的な行も書ける。
関数の型パラメータ(mk と run_cb の E)は、注釈がなくても、シグネチャでの使い方から EffectRow に決まる:

  $ cat > cb.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let mk[E](f: () => Unit @ E): Callback[E] = Callback(f)
  > let run_cb[E](c: Callback[E]): Unit @ E = c match { case Callback(f) => f() }
  > let println(message: String): Unit @ Print = perform print(message)
  > let pure_cb(): Callback[{}] = Callback(fn() => {})
  > let print_cb(): Callback[{Print}] = Callback(fn() => println("x"))
  > EOF
  $ diktor --type-check --no-prelude cb.kel
  mk : (() => {} @ R1) => Callback[R1]
  run_cb : (Callback[R1]) => {} @ R1
  println : (String) => {} @ {Print}
  pure_cb : () => Callback[{}]
  print_cb : () => Callback[{Print}]

行変数を含む行も書け、pub の宣言に必要な完全な型注釈(sample.kel §13)にも使える:

  $ cat > cbext.kel <<'EOF'
  > pub newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > pub let mk[E](f: () => Unit @ E): Callback[E] = Callback(f)
  > pub let open_[E](c: Callback[E]): () => Unit @ E = c match { case Callback(f) => f }
  > let with_ext[E](c: Callback[{Print extends E}]): Callback[{Print extends E}] = c
  > EOF
  $ diktor --type-check cbext.kel
  mk : (() => {} @ R1) => Callback[R1] @ {}
  open_ : (Callback[R1]) => (() => {} @ R1) @ {}
  with_ext : (Callback[{Print extends R1}]) => Callback[{Print extends R1}]

実行もできる(値の構築、分解、handle を挟んだ呼び出し):

  $ cat > cbrun.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let run_cb[E](c: Callback[E]): Unit @ E = c match { case Callback(f) => f() }
  > let println(message: String): Unit @ Print = perform print(message)
  > let main(): Unit @ Console = {
  >   let c = Callback(fn() => println("hello"))
  >   run_cb(c) handle {
  >     case print(m) => resume(perform write(m))
  >   }
  > }
  > main()
  > EOF
  $ diktor cbrun.kel
  hello

注釈を書かなければ、E のカインドは Type である。
本体が E を @ の右に書いていても、E のカインドは変わらない。
E を書いた位置で型エラーになり、診断は注釈の書き方を案内する:

  $ cat > cbbare.kel <<'EOF'
  > type Unit = {}
  > newtype Callback[E] = Callback(() => Unit @ E)
  > let mk[E](f: () => Unit @ E): Callback[E] = Callback(f)
  > EOF
  $ diktor --type-check --no-prelude cbbare.kel
  ! cbbare.kel:2:45: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

[_] も注釈も書かないパラメータのカインドは Type である。
本体で使っていないパラメータでも同じである:

  $ cat > phantom.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Phantom[E] = Phantom(Int32)
  > let ok(): Phantom[Int32] = Phantom(0)
  > EOF
  $ diktor --type-check --no-prelude phantom.kel
  ok : () => Phantom[Int32]

本体で使っていないパラメータにも、カインドの注釈を書ける。
Ph の E は、注釈によって EffectRow になるので、N の本体は同じ X を Ph[X] と Callback[X] に渡せ、Ph の型引数には行を書ける:

  $ cat > phantomrow.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype Ph[E: EffectRow] = MkPh(Int32)
  > newtype N[X: EffectRow] = MkN(Ph[X], Callback[X])
  > let f(x: Ph[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude phantomrow.kel
  f : (Ph[{Print}]) => Int32

カインドを決めるのは、そのパラメータに書いた形だけである。
Ph の E に注釈がなければ、ほかの宣言(N の本体)が EffectRow の型を渡していても、E のカインドは Type のままである。
そのため、N の本体の Ph[X] が、カインドの不一致でエラーになる:

  $ cat > phantomrow_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype Ph[E] = MkPh(Int32)
  > newtype N[X: EffectRow] = MkN(Ph[X], Callback[X])
  > let f(x: Ph[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude phantomrow_bare.kel
  ! phantomrow_bare.kel:5:31: 型エラー: 型構成子 Ph の第1引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  [1]

行を渡す側(上の N と Callback)がない宣言でも、注釈のないパラメータのカインドは Type である。
型引数の {Print} は型として読まれ、エラーになる:

  $ cat > phantomtype.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Ph2[E] = MkPh2(Int32)
  > let f(x: Ph2[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude phantomtype.kel
  ! phantomtype.kel:4:14: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

Type のパラメータに行を渡すと、その型を書いた宣言の時点でエラーになる。
値を作る箇所まで待たずに、`カインドが一致しません` を報告する:

  $ cat > kinderr.kel <<'EOF'
  > type Unit = {}
  > newtype Box[A] = Box(A)
  > let f[E](g: () => Unit @ E): Box[E] = ???
  > EOF
  $ diktor --type-check --no-prelude kinderr.kel
  ! kinderr.kel:3:30: 型エラー: 型構成子 Box の第1引数のカインドが一致しません: Type を期待しましたが ς1 は EffectRow です
  [1]

入れ子の型引数で取り違えた場合(EffectRow の位置に Type の型を書く):

  $ printf 'newtype Callback[E: EffectRow] = Callback(() => Unit @ E)\nlet f[E](c: Callback[Callback[E]]): Int32 = 0\n' > nest.kel
  $ diktor --type-check nest.kel
  ! nest.kel:2:13: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが Callback[ς1] は Type です
  [1]

コンストラクタのフィールドの型のカインドは、Type でなければならない。
同じパラメータを行と型の両方に使う宣言は、パラメータをどう書いてもエラーになる。
E: EffectRow と注釈すれば、E をフィールドの型に書いた位置がエラーになる(fieldkind)。
注釈がなければ、E のカインドは Type なので、@ E の位置がエラーになる(fieldkind_bare):

  $ cat > fieldkind.kel <<'EOF'
  > type Unit = {}
  > newtype Bad[E: EffectRow] = Bad(() => Unit @ E, E)
  > EOF
  $ diktor --type-check --no-prelude fieldkind.kel
  ! fieldkind.kel:2:49: 型エラー: コンストラクタ Bad のフィールドの型のカインドが Type ではありません: R1 :: EffectRow
  [1]
  $ cat > fieldkind_bare.kel <<'EOF'
  > type Unit = {}
  > newtype Bad[E] = Bad(() => Unit @ E, E)
  > EOF
  $ diktor --type-check --no-prelude fieldkind_bare.kel
  ! fieldkind_bare.kel:2:35: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

EffectRow エイリアスをフィールドの型に書いた宣言も、宣言の時点でエラーになる。
値を作る箇所(3 行目の X(???))ではなく、2 行目の宣言の位置を報告する:

  $ printf 'type P: EffectRow = {Print}\nnewtype X = X(P)\nlet f(): X = X(???)\n' > fieldalias.kel
  $ diktor --type-check fieldalias.kel
  ! fieldalias.kel:2:15: 型エラー: コンストラクタ X のフィールドの型のカインドが Type ではありません: {Print} :: EffectRow
  [1]

相互再帰する newtype でも、パラメータのカインドは、それぞれの束縛子に書いた注釈で決まる。
どちらを先に宣言しても、型検査に通る。
ここでは行変数を渡し、具体的な行を渡す場合は下の fwdrow で確かめる:

  $ cat > mutual.kel <<'EOF'
  > type Unit = {}
  > newtype A2[E: EffectRow] = MkA(B2[E])
  > newtype B2[E: EffectRow] = MkB(() => Unit @ E)
  > let f[E](x: A2[E]): A2[E] = x
  > EOF
  $ diktor --type-check --no-prelude mutual.kel
  f : (A2[R1]) => A2[R1]
  $ cat > mutual2.kel <<'EOF'
  > type Unit = {}
  > newtype B3[E: EffectRow] = MkB3(() => Unit @ E)
  > newtype A3[E: EffectRow] = MkA3(B3[E])
  > let f[E](x: A3[E]): A3[E] = x
  > EOF
  $ diktor --type-check --no-prelude mutual2.kel
  f : (A3[R1]) => A3[R1]

カインドは、型引数として渡した先の宣言からは伝わらない。
渡す側(A2 と A3)の E に注釈がなければ、E のカインドは Type であり、EffectRow のパラメータには渡せない。
どちらを先に宣言しても、渡した位置で同じ診断になる:

  $ cat > mutual_bare.kel <<'EOF'
  > type Unit = {}
  > newtype A2[E] = MkA(B2[E])
  > newtype B2[E: EffectRow] = MkB(() => Unit @ E)
  > let f[E](x: A2[E]): A2[E] = x
  > EOF
  $ diktor --type-check --no-prelude mutual_bare.kel
  ! mutual_bare.kel:2:24: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > mutual2_bare.kel <<'EOF'
  > type Unit = {}
  > newtype B3[E: EffectRow] = MkB3(() => Unit @ E)
  > newtype A3[E] = MkA3(B3[E])
  > let f[E](x: A3[E]): A3[E] = x
  > EOF
  $ diktor --type-check --no-prelude mutual2_bare.kel
  ! mutual2_bare.kel:3:25: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

後ろで宣言する newtype の EffectRow のパラメータに具体的な行を渡す宣言も、宣言順によらず型検査に通る。
パラメータのカインドは束縛子から分かるので、渡す先の本体を読む前に、型引数の {…} を行として読める。
fwdrow は渡す先の B4 を後ろで宣言し、fwdrow2 は B5 を前で宣言する:

  $ cat > fwdrow.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype A4[X: EffectRow] = MkA4(B4[{Print extends X}])
  > newtype B4[E: EffectRow] = MkB4(() => Unit @ E)
  > let f[E](x: A4[E]): A4[E] = x
  > EOF
  $ diktor --type-check --no-prelude fwdrow.kel
  f : (A4[R1]) => A4[R1]
  $ cat > fwdrow2.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype B5[E: EffectRow] = MkB5(() => Unit @ E)
  > newtype A5[X: EffectRow] = MkA5(B5[{Print extends X}])
  > let f[E](x: A5[E]): A5[E] = x
  > EOF
  $ diktor --type-check --no-prelude fwdrow2.kel
  f : (A5[R1]) => A5[R1]

渡す側の X に注釈がなければ、X のカインドは Type であり、行の extends の右には書けない。
宣言順によらず、X を書いた位置で同じ診断になる:

  $ cat > fwdrow_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype A4[X] = MkA4(B4[{Print extends X}])
  > newtype B4[E: EffectRow] = MkB4(() => Unit @ E)
  > let f[E](x: A4[E]): A4[E] = x
  > EOF
  $ diktor --type-check --no-prelude fwdrow_bare.kel
  ! fwdrow_bare.kel:3:40: 型エラー: 型パラメータ X のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に X: EffectRow と書いてください)
  [1]
  $ cat > fwdrow2_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype B5[E: EffectRow] = MkB5(() => Unit @ E)
  > newtype A5[X] = MkA5(B5[{Print extends X}])
  > let f[E](x: A5[E]): A5[E] = x
  > EOF
  $ diktor --type-check --no-prelude fwdrow2_bare.kel
  ! fwdrow2_bare.kel:4:40: 型エラー: 型パラメータ X のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に X: EffectRow と書いてください)
  [1]

連鎖が 1 段深い場合(fwdrow3)と、module の中に置いた場合(fwdrowmod)でも同じである:

  $ cat > fwdrow3.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype A7[X: EffectRow] = MkA7(B7[{Print extends X}])
  > newtype B7[Y: EffectRow] = MkB7(C7[Y])
  > newtype C7[E: EffectRow] = MkC7(() => Unit @ E)
  > let f[E](x: A7[E]): A7[E] = x
  > EOF
  $ diktor --type-check --no-prelude fwdrow3.kel
  f : (A7[R1]) => A7[R1]
  $ cat > fwdrowmod.kel <<'EOF'
  > module M {
  >   pub newtype A6[X: EffectRow] = MkA6(B6[{Print extends X}])
  >   pub newtype B6[E: EffectRow] = MkB6(() => Unit @ E)
  > }
  > let f[E](x: M.A6[E]): M.A6[E] = x
  > EOF
  $ diktor --type-check fwdrowmod.kel
  f : (M.A6[R1]) => M.A6[R1]

連鎖の途中の B7 の Y に注釈がなければ、Y のカインドは Type である。
末端の C7 が Y を EffectRow のパラメータに渡していても変わらないので、B7 の型引数の {Print extends X} は型として読まれる(fwdrow3_bare)。
module の中でも、注釈のないパラメータは Type である(fwdrowmod_bare):

  $ cat > fwdrow3_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype A7[X: EffectRow] = MkA7(B7[{Print extends X}])
  > newtype B7[Y] = MkB7(C7[Y])
  > newtype C7[E: EffectRow] = MkC7(() => Unit @ E)
  > let f[E](x: A7[E]): A7[E] = x
  > EOF
  $ diktor --type-check --no-prelude fwdrow3_bare.kel
  ! fwdrow3_bare.kel:3:36: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]
  $ cat > fwdrowmod_bare.kel <<'EOF'
  > module M {
  >   pub newtype A6[X] = MkA6(B6[{Print extends X}])
  >   pub newtype B6[E: EffectRow] = MkB6(() => Unit @ E)
  > }
  > let f[E](x: M.A6[E]): M.A6[E] = x
  > EOF
  $ diktor --type-check fwdrowmod_bare.kel
  ! fwdrowmod_bare.kel:2:46: 型エラー: 型パラメータ X のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に X: EffectRow と書いてください)
  [1]

module の中にある深さ 2 の連鎖も、型検査に通る。
fwdrowmod2 では、B9 の本体の C9[Y] が、module の内部の型を修飾なしで参照する。
型引数のカインドは、module のスコープの中で引いた C9 の束縛子から決まる:

  $ cat > fwdrowmod2.kel <<'EOF'
  > module M {
  >   pub newtype A9[X: EffectRow] = MkA9(B9[{Print extends X}])
  >   pub newtype B9[Y: EffectRow] = MkB9(C9[Y])
  >   pub newtype C9[E: EffectRow] = MkC9(() => Unit @ E)
  > }
  > let f[E](x: M.A9[E]): M.A9[E] = x
  > EOF
  $ diktor --type-check fwdrowmod2.kel
  f : (M.A9[R1]) => M.A9[R1]

B9 の Y に注釈がなければ、C9[Y] がカインドの不一致でエラーになる。
B9 を使う A9 の本体でも、型引数の {Print extends X} は型として読まれる。
診断は、宣言順で先に読む A9 の本体の位置に出る:

  $ cat > fwdrowmod2_bare.kel <<'EOF'
  > module M {
  >   pub newtype A9[X: EffectRow] = MkA9(B9[{Print extends X}])
  >   pub newtype B9[Y] = MkB9(C9[Y])
  >   pub newtype C9[E: EffectRow] = MkC9(() => Unit @ E)
  > }
  > let f[E](x: M.A9[E]): M.A9[E] = x
  > EOF
  $ diktor --type-check fwdrowmod2_bare.kel
  ! fwdrowmod2_bare.kel:2:42: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

エフェクトラベルを書いたフィールド(() => Unit @ {Log})と、EffectRow のパラメータを使うフィールドは、同じ宣言に並べて書ける。
2 つのフィールドが別々のコンストラクタにあっても同じである。
後ろの宣言から渡す型引数の {} は、空のエフェクト行として読む:

  $ cat > specfield.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B10[E: EffectRow] = MkB10(() => Unit @ {Log}, () => Unit @ E)
  > newtype A10 = MkA10(B10[{}])
  > let f(x: A10): A10 = x
  > EOF
  $ diktor --type-check --no-prelude specfield.kel
  f : (A10) => A10
  $ cat > specfield2.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B11[E: EffectRow] = MkB11a(() => Unit @ {Log}) | MkB11b(() => Unit @ E)
  > newtype A11 = MkA11(B11[{}])
  > let f(x: A11): A11 = x
  > EOF
  $ diktor --type-check --no-prelude specfield2.kel
  f : (A11) => A11

注釈がなければ、どちらの形でも、E を @ の右に書いた位置でエラーになる。
手前のフィールド(@ {Log})は読めるので、診断の位置は後ろのフィールドである:

  $ cat > specfield_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B10[E] = MkB10(() => Unit @ {Log}, () => Unit @ E)
  > newtype A10 = MkA10(B10[{}])
  > let f(x: A10): A10 = x
  > EOF
  $ diktor --type-check --no-prelude specfield_bare.kel
  ! specfield_bare.kel:3:57: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > specfield2_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B11[E] = MkB11a(() => Unit @ {Log}) | MkB11b(() => Unit @ E)
  > newtype A11 = MkA11(B11[{}])
  > let f(x: A11): A11 = x
  > EOF
  $ diktor --type-check --no-prelude specfield2_bare.kel
  ! specfield2_bare.kel:3:67: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

1 つのフィールドの中に、行変数とラベルが並ぶ場合である。
タプルやレコードの要素は右から読むが、右端の {Log} を読んだ後で、左の @ E も読む。
型引数には、{} も {extends X} も書ける:

  $ cat > specinner.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B12[E: EffectRow] = MkB12((() => Unit @ E, () => Unit @ {Log}))
  > newtype A12 = MkA12(B12[{}])
  > let f(x: A12): A12 = x
  > EOF
  $ diktor --type-check --no-prelude specinner.kel
  f : (A12) => A12
  $ cat > specinner2.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B13[E: EffectRow] = MkB13((() => Unit @ E, () => Unit @ {Log}))
  > newtype A13[X: EffectRow] = MkA13(B13[{extends X}])
  > let f[E](x: A13[E]): A13[E] = x
  > EOF
  $ diktor --type-check --no-prelude specinner2.kel
  f : (A13[R1]) => A13[R1]

B12 の E に注釈がなければ、タプルの中の @ E の位置でエラーになる(specinner_bare)。
A13 の X に注釈がなければ、型引数の {extends X} の X の位置でエラーになる(specinner2_bare):

  $ cat > specinner_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B12[E] = MkB12((() => Unit @ E, () => Unit @ {Log}))
  > newtype A12 = MkA12(B12[{}])
  > let f(x: A12): A12 = x
  > EOF
  $ diktor --type-check --no-prelude specinner_bare.kel
  ! specinner_bare.kel:3:38: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > specinner2_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B13[E: EffectRow] = MkB13((() => Unit @ E, () => Unit @ {Log}))
  > newtype A13[X] = MkA13(B13[{extends X}])
  > let f[E](x: A13[E]): A13[E] = x
  > EOF
  $ diktor --type-check --no-prelude specinner2_bare.kel
  ! specinner2_bare.kel:4:37: 型エラー: 型パラメータ X のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に X: EffectRow と書いてください)
  [1]

前方参照が 2 段になる場合である。
B14 の Y は、第 2 フィールドで、後ろで宣言する C14 に渡される。
3 つの宣言のパラメータに注釈があれば、型検査に通る:

  $ cat > specfwd.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A14[X: EffectRow] = MkA14(B14[{Log extends X}])
  > newtype B14[Y: EffectRow] = MkB14(() => Unit @ {Log}, C14[Y])
  > newtype C14[E: EffectRow] = MkC14(() => Unit @ E)
  > let f[E](x: A14[E]): A14[E] = x
  > EOF
  $ diktor --type-check --no-prelude specfwd.kel
  f : (A14[R1]) => A14[R1]

B14 の Y に注釈がなければ、Y のカインドは Type である。
後ろのフィールドの C14[Y] は、Y のカインドを決めない。
そのため、A14 の本体が B14 に渡す {Log extends X} は型として読まれ、その位置でエラーになる:

  $ cat > specfwd_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A14[X: EffectRow] = MkA14(B14[{Log extends X}])
  > newtype B14[Y] = MkB14(() => Unit @ {Log}, C14[Y])
  > newtype C14[E: EffectRow] = MkC14(() => Unit @ E)
  > let f[E](x: A14[E]): A14[E] = x
  > EOF
  $ diktor --type-check --no-prelude specfwd_bare.kel
  ! specfwd_bare.kel:3:39: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

後ろで宣言する型に渡す型引数が {}(空の波括弧)でも、型検査に通る。
{} の読み方は、渡す先のパラメータのカインドで決まり、EffectRow のパラメータには空のエフェクト行として渡る。
渡す先の本体が、ラベルを含むフィールドの中でパラメータを使う場合(specunit2)も同じである:

  $ cat > specunit.kel <<'EOF'
  > type Unit = {}
  > newtype A15[X: EffectRow] = MkA15(B15[{}], () => Unit @ X)
  > newtype B15[E: EffectRow] = MkB15(() => Unit @ E)
  > let f[E](x: A15[E]): A15[E] = x
  > EOF
  $ diktor --type-check --no-prelude specunit.kel
  f : (A15[R1]) => A15[R1]
  $ cat > specunit2.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A16 = MkA16(B16[{}])
  > newtype B16[E: EffectRow] = MkB16((() => Unit @ E, () => Unit @ {Log}))
  > let f(x: A16): A16 = x
  > EOF
  $ diktor --type-check --no-prelude specunit2.kel
  f : (A16) => A16

渡す先のパラメータに注釈がなければ、型引数の {} は空のレコード型として読まれ、型引数の位置ではエラーにならない。
エラーになるのは、渡す先の本体が、Type のパラメータを @ の右に書いた位置である:

  $ cat > specunit_bare.kel <<'EOF'
  > type Unit = {}
  > newtype A15[X: EffectRow] = MkA15(B15[{}], () => Unit @ X)
  > newtype B15[E] = MkB15(() => Unit @ E)
  > let f[E](x: A15[E]): A15[E] = x
  > EOF
  $ diktor --type-check --no-prelude specunit_bare.kel
  ! specunit_bare.kel:3:37: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > specunit2_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A16 = MkA16(B16[{}])
  > newtype B16[E] = MkB16((() => Unit @ E, () => Unit @ {Log}))
  > let f(x: A16): A16 = x
  > EOF
  $ diktor --type-check --no-prelude specunit2_bare.kel
  ! specunit2_bare.kel:4:38: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

型引数にラベルを書いた場合も、宣言順によらず型検査に通る(speclab と speclab2):

  $ cat > speclab.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A17[X: EffectRow] = MkA17(B17[{Log extends X}])
  > newtype B17[E: EffectRow] = MkB17((() => Unit @ E, () => Unit @ {Log}))
  > let f[E](x: A17[E]): A17[E] = x
  > EOF
  $ diktor --type-check --no-prelude speclab.kel
  f : (A17[R1]) => A17[R1]
  $ cat > speclab2.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B18[E: EffectRow] = MkB18((() => Unit @ E, () => Unit @ {Log}))
  > newtype A18[X: EffectRow] = MkA18(B18[{Log extends X}])
  > let f[E](x: A18[E]): A18[E] = x
  > EOF
  $ diktor --type-check --no-prelude speclab2.kel
  f : (A18[R1]) => A18[R1]

渡す先の B17 と B18 の E に注釈がなければ、E のカインドは Type であり、型引数の {Log extends X} は型として読まれる。
誤りは、型引数の位置と、渡す先の本体の @ E の 2 か所にあり、診断は、宣言順で先にあるほうの位置に出る。
speclab_bare では A17 の本体の型引数の位置、speclab2_bare では B18 の本体の @ E の位置である:

  $ cat > speclab_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A17[X: EffectRow] = MkA17(B17[{Log extends X}])
  > newtype B17[E] = MkB17((() => Unit @ E, () => Unit @ {Log}))
  > let f[E](x: A17[E]): A17[E] = x
  > EOF
  $ diktor --type-check --no-prelude speclab_bare.kel
  ! speclab_bare.kel:3:39: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]
  $ cat > speclab2_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype B18[E] = MkB18((() => Unit @ E, () => Unit @ {Log}))
  > newtype A18[X: EffectRow] = MkA18(B18[{Log extends X}])
  > let f[E](x: A18[E]): A18[E] = x
  > EOF
  $ diktor --type-check --no-prelude speclab2_bare.kel
  ! speclab2_bare.kel:3:38: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

ラベルを略記(@ Log)で書いても、module の中に置いても同じである:

  $ cat > specbare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, () => Unit @ Log))
  > let f(x: A): A = x
  > EOF
  $ diktor --type-check --no-prelude specbare.kel
  f : (A) => A
  $ cat > specmod.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > module M {
  >   pub newtype A = MkA(B[{}])
  >   pub newtype B[E: EffectRow] = MkB((() => Unit @ E, () => Unit @ {Log}))
  > }
  > let f(x: M.A): M.A = x
  > EOF
  $ diktor --type-check --no-prelude specmod.kel
  f : (M.A) => M.A
  $ cat > specbare_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E] = MkB((() => Unit @ E, () => Unit @ Log))
  > let f(x: A): A = x
  > EOF
  $ diktor --type-check --no-prelude specbare_bare.kel
  ! specbare_bare.kel:4:34: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > specmod_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > module M {
  >   pub newtype A = MkA(B[{}])
  >   pub newtype B[E] = MkB((() => Unit @ E, () => Unit @ {Log}))
  > }
  > let f(x: M.A): M.A = x
  > EOF
  $ diktor --type-check --no-prelude specmod_bare.kel
  ! specmod_bare.kel:5:40: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

渡す先の本体が、さらに後ろの newtype にラベル付きの行を渡す場合である。
C の F に注釈があるので、B の本体の C[{Log}] は、C の宣言より前にあっても行として読める:

  $ cat > specfix.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, C[{Log}]))
  > newtype C[F: EffectRow] = MkC(() => Unit @ F)
  > let f(x: A): A = x
  > EOF
  $ diktor --type-check --no-prelude specfix.kel
  f : (A) => A

C の F に注釈がなければ、C[{Log}] の {Log} は型として読まれ、その位置でエラーになる。
C の本体の @ F は、F のカインドを決めない:

  $ cat > specfix_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, C[{Log}]))
  > newtype C[F] = MkC(() => Unit @ F)
  > let f(x: A): A = x
  > EOF
  $ diktor --type-check --no-prelude specfix_bare.kel
  ! specfix_bare.kel:4:50: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

型エイリアスの連鎖を通す場合も同じである。
Al1 と Al2 のパラメータに注釈があれば、B の本体の Al1[{Log}] を行として読める:

  $ cat > specalias.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, Al1[{Log}]))
  > type Al1[F: EffectRow] = Al2[F]
  > type Al2[G: EffectRow] = () => Unit @ G
  > let f(x: A): A = x
  > EOF
  $ diktor --type-check --no-prelude specalias.kel
  f : (A) => A

中継する Al1 の F に注釈がなければ、F のカインドは Type である。
Al1 の本体が F を Al2 の EffectRow のパラメータに渡していても、変わらない。
そのため、B の本体の Al1[{Log}] の {Log} は型として読まれ、その位置でエラーになる:

  $ cat > specalias_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, Al1[{Log}]))
  > type Al1[F] = Al2[F]
  > type Al2[G: EffectRow] = () => Unit @ G
  > let f(x: A): A = x
  > EOF
  $ diktor --type-check --no-prelude specalias_bare.kel
  ! specalias_bare.kel:4:52: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

宣言のないラベル(名前の書き間違い)は、未知のエフェクトとして報告する:

  $ cat > spectypo.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, () => Unit @ {Lgo}))
  > EOF
  $ diktor --type-check --no-prelude spectypo.kel
  ! spectypo.kel:4:61: 型エラー: 未知のエフェクト: Lgo
  [1]

後ろで宣言する型に {} を渡した型の値を作り、実行できる:

  $ cat > specrun.kel <<'EOF'
  > effect Log = { log: (String) => Unit }
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, () => Unit @ {Log}))
  > let main() = {
  >   let a = MkA(MkB((fn() => {}, fn() => perform log("x"))))
  >   a match { case MkA(MkB((g, _))) => g() }
  >   echoln("ok")
  > }
  > main()
  > EOF
  $ diktor specrun.kel
  ok

型エイリアスの型引数も、パラメータのカインドに従って読む。
後ろで宣言するエイリアスに {} を渡す宣言も、型検査に通る。
A19 の E は EffectRow と注釈したので、{} は空のエフェクト行として読む:

  $ cat > aliasunit.kel <<'EOF'
  > type Unit = {}
  > type C19 = A19[{}]
  > type A19[E: EffectRow] = (Int32) => Unit @ E
  > let f(g: C19): Unit = g(1)
  > EOF
  $ diktor --type-check --no-prelude aliasunit.kel
  f : ((Int32) => {} @ {}) => {}

注釈がなければ、A19 の本体の @ E がエラーになる:

  $ cat > aliasunit_bare.kel <<'EOF'
  > type Unit = {}
  > type C19 = A19[{}]
  > type A19[E] = (Int32) => Unit @ E
  > let f(g: C19): Unit = g(1)
  > EOF
  $ diktor --type-check --no-prelude aliasunit_bare.kel
  ! aliasunit_bare.kel:3:33: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

注釈のないパラメータ(カインドは Type)を持つエイリアスでは、同じ {} を空のレコード型として読む:

  $ cat > aliasunit2.kel <<'EOF'
  > type Unit = {}
  > type C20 = A20[{}]
  > type A20[E] = (E, Int32)
  > let v: C20 = ({}, 2)
  > EOF
  $ diktor --type-check --no-prelude aliasunit2.kel
  v : ({}, Int32)

エイリアスの連鎖に {extends R} を渡す場合である。
中継するエイリアス B21 と末端の A21 のパラメータが EffectRow なので、{extends R} は行として読まれ、R は EffectRow でなければならない:

  $ cat > aliasunit3.kel <<'EOF'
  > type Unit = {}
  > type C21[R: EffectRow] = B21[{extends R}]
  > type D21 = B21[{}]
  > type B21[E: EffectRow] = A21[E]
  > type A21[E: EffectRow] = (Int32) => Unit @ E
  > let f[R](g: C21[R]): Unit @ R = g(1)
  > let h(g: D21): Unit = g(2)
  > EOF
  $ diktor --type-check --no-prelude aliasunit3.kel
  f : ((Int32) => {} @ R1) => {} @ R1
  h : ((Int32) => {} @ {}) => {}

どのパラメータにも注釈がなければ、B21 の型引数の {extends R} はレコード型として読まれる。
レコード型の extends の右はレコードの行の位置なので、診断は、R に RecordRow の注釈を書くように案内する:

  $ cat > aliasunit3_bare.kel <<'EOF'
  > type Unit = {}
  > type C21[R] = B21[{extends R}]
  > type D21 = B21[{}]
  > type B21[E] = A21[E]
  > type A21[E] = (Int32) => Unit @ E
  > let f[R](g: C21[R]): Unit @ R = g(1)
  > let h(g: D21): Unit = g(2)
  > EOF
  $ diktor --type-check --no-prelude aliasunit3_bare.kel
  ! aliasunit3_bare.kel:2:19: 型エラー: 型パラメータ R のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に R: RecordRow と書いてください)
  [1]

A26 は本体でパラメータを使わず、C26 はその型引数に {extends R} を渡す。
A26 の E と C26 の R を EffectRow と注釈すれば、aliasunit4 の C26[{}] は型検査に通り、aliasunit4b の C26[Int32] は、R には行が必要なので拒否する:

  $ cat > aliasunit4.kel <<'EOF'
  > type C26[R: EffectRow] = A26[{extends R}]
  > type A26[E: EffectRow] = Int32
  > let v: C26[{}] = 1
  > EOF
  $ diktor --type-check --no-prelude aliasunit4.kel
  v : Int32
  $ printf 'type C26[R: EffectRow] = A26[{extends R}]\ntype A26[E: EffectRow] = Int32\nlet w: C26[Int32] = 1\n' > aliasunit4b.kel
  $ diktor --type-check --no-prelude aliasunit4b.kel
  ! aliasunit4b.kel:3:12: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]

A26 の E に注釈がなければ、型引数の {extends R} はレコード型である。
このとき、R を RecordRow と注釈すれば型検査に通り(aliasunit4c)、C26[{}] の {} は空のレコードの行として読まれる。
R にも注釈がなければ、extends の右に書いた位置でエラーになる(aliasunit4_bare):

  $ cat > aliasunit4c.kel <<'EOF'
  > type C26[R: RecordRow] = A26[{extends R}]
  > type A26[E] = Int32
  > let v: C26[{}] = 1
  > EOF
  $ diktor --type-check --no-prelude aliasunit4c.kel
  v : Int32
  $ cat > aliasunit4_bare.kel <<'EOF'
  > type C26[R] = A26[{extends R}]
  > type A26[E] = Int32
  > let v: C26[{}] = 1
  > EOF
  $ diktor --type-check --no-prelude aliasunit4_bare.kel
  ! aliasunit4_bare.kel:1:19: 型エラー: 型パラメータ R のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に R: RecordRow と書いてください)
  [1]

newtype のフィールドから、前で宣言したエイリアスに具体的な行({Print})を渡す場合(N22)である。
後ろで宣言するエイリアスに {} を渡す場合(M22)も、同じファイルで確かめる:

  $ cat > ntalias.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback22[E: EffectRow] = MkCb22(() => Unit @ E)
  > type Cb22[E: EffectRow] = Callback22[E]
  > newtype N22 = MkN22(Cb22[{Print}])
  > newtype M22 = MkM22(A22[{}])
  > type A22[E: EffectRow] = (Int32) => Unit @ E
  > let f(n: N22, m: M22): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude ntalias.kel
  f : (N22, M22) => Int32

newtype の別名にすぎないエイリアス(Cb22)でも、パラメータのカインドは、本体の newtype からは決まらない。
注釈がなければ、Cb22 の E のカインドは Type なので、N22 の本体の Cb22[{Print}] の {Print} は型として読まれ、その位置でエラーになる:

  $ cat > ntalias_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback22[E: EffectRow] = MkCb22(() => Unit @ E)
  > type Cb22[E] = Callback22[E]
  > newtype N22 = MkN22(Cb22[{Print}])
  > newtype M22 = MkM22(A22[{}])
  > type A22[E: EffectRow] = (Int32) => Unit @ E
  > let f(n: N22, m: M22): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude ntalias_bare.kel
  ! ntalias_bare.kel:5:26: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

エイリアスの本体の中で、EffectRow のパラメータより右に、エフェクトラベルがある場合である:

  $ cat > aliaslab.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > type Cb23[E: EffectRow] = (() => Unit @ E, () => Unit @ {Log})
  > newtype N23 = MkN23(Cb23[{}])
  > newtype M23 = MkM23(Cb23[{Log}])
  > let f(n: N23, m: M23): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude aliaslab.kel
  f : (N23, M23) => Int32
  $ cat > aliaslab_bare.kel <<'EOF'
  > type Unit = {}
  > effect Log = { log: (String) => Unit }
  > type Cb23[E] = (() => Unit @ E, () => Unit @ {Log})
  > newtype N23 = MkN23(Cb23[{}])
  > newtype M23 = MkM23(Cb23[{Log}])
  > let f(n: N23, m: M23): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude aliaslab_bare.kel
  ! aliaslab_bare.kel:3:30: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

行の要素をラベルとして読むのは、effect の宣言表に名前がある場合だけである。
effect でない型の名前(aliaslab2 の Q24)は、エイリアスの本体の位置で `エフェクトではありません` のエラーになる。
宣言のない名前(aliaslab3 の Nope)は、同じ位置で `未知のエフェクト` のエラーになる:

  $ cat > aliaslab2.kel <<'EOF'
  > type Unit = {}
  > newtype Q24 = MkQ24(Int32)
  > type C24 = A24[{}]
  > type A24[E: EffectRow] = (Int32) => Unit @ {Q24 extends E}
  > EOF
  $ diktor --type-check --no-prelude aliaslab2.kel
  ! aliaslab2.kel:4:44: 型エラー: 型 Q24 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]
  $ cat > aliaslab3.kel <<'EOF'
  > type Unit = {}
  > type C25 = A25[{}]
  > type A25[E: EffectRow] = (Int32) => Unit @ {Nope extends E}
  > EOF
  $ diktor --type-check --no-prelude aliaslab3.kel
  ! aliaslab3.kel:3:44: 型エラー: 未知のエフェクト: Nope
  [1]

module の中の newtype も同じように扱う(module を平坦化した後の修飾名で宣言を参照する):

  $ cat > modcb.kel <<'EOF'
  > module Cb {
  >   pub newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  >   pub let mk[E](f: () => Unit @ E): Callback[E] = Callback(f)
  > }
  > let g(c: Cb.Callback[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check modcb.kel
  Cb.mk : (() => {} @ R1) => Cb.Callback[R1] @ {}
  g : (Cb.Callback[{Print}]) => Int32

EffectRow のパラメータを持つ型は、Functor のインスタンスにできない。
インスタンスの対象の型のカインドが EffectRow -> Type になり、クラスが要求する Type -> Type と合わないからである。
sample.kel §8 は、構造的導出を持つ Eq のカインドの規則を述べている(sample.kel:398-400)。
それに続けて、同じ規則の帰結として、このことを書いている(sample.kel:401-403)。
診断は、対象の型のカインドとクラスパラメータのカインドを並べて示す:

  $ cat > nofunctor.kel <<'EOF'
  > type Unit = {}
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > type class Functor[F[_]] {
  >   val map[A, B, E]: (F[A], (A) => B @ E) => F[B] @ E
  > }
  > type instance Functor[Callback[_]] {
  >   let rec map(c, f) = c
  > }
  > EOF
  $ diktor --type-check --no-prelude nofunctor.kel
  ! nofunctor.kel:6:1: 型エラー: インスタンスの対象の型 Callback のカインドがクラス Functor のパラメータと一致しません(対象の型のカインドは [EffectRow] Type、クラス Functor のパラメータのカインドは [_] Type です)
  [1]

型クラスのパラメータは、EffectRow のカインドにできない(sample.kel §8、sample.kel:359-361)。
クラスパラメータのカインドは、宣言の束縛子の形で決まる。
[A] なら Type で、[F[_]] なら Type を取って Type を返すカインドである(穴は F[_, _] のように複数でもよい)。
クラスパラメータにカインドの注釈は書けないので、診断は注釈を案内せず、クラスパラメータが取れるカインドを示す。
パラメータを行として使うと、宣言の時点でエラーになる。
メソッドのシグネチャに直接書いた場合(classrow)も、EffectRow のパラメータを持つ newtype に渡した場合(classrow2)も同じである:

  $ cat > classrow.kel <<'EOF'
  > type Unit = {}
  > type class C[E] {
  >   val m: (Int32) => Unit @ E
  > }
  > EOF
  $ diktor --type-check --no-prelude classrow.kel
  ! classrow.kel:3:28: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(クラスパラメータのカインドは、Type か、E[_] と書いた型構成子です)
  [1]
  $ cat > classrow2.kel <<'EOF'
  > type Unit = {}
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > type class C[E] {
  >   val m: (Callback[E]) => Unit
  > }
  > EOF
  $ diktor --type-check --no-prelude classrow2.kel
  ! classrow2.kel:4:20: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(クラスパラメータのカインドは、Type か、E[_] と書いた型構成子です)
  [1]

メソッドの型パラメータは、EffectRow にできる。
エフェクトについて量化したいときは、クラスのパラメータではなく、メソッドの型パラメータとして行変数を取る(sample.kel:362-363)。
sample.kel §8 の Functor の map がその例である:

  $ cat > classrowok.kel <<'EOF'
  > type Unit = {}
  > type class Runner[A] {
  >   val run_[E]: (A, () => Unit @ E) => Unit @ E
  > }
  > type instance Runner[Int32] {
  >   let run_(x, f) = f()
  > }
  > EOF
  $ diktor --type-check --no-prelude classrowok.kel

型エイリアスのパラメータのカインドも、束縛子に書いた形で決まり、エイリアスの表に記録する。
EffectRow と注釈すれば、newtype の別名にすぎないエイリアスにも、行変数と具体的な行のどちらも渡せる。
引数をすべて型として読むと、具体的な行は `エフェクトラベルはこの位置(レコード型)では使えません` のエラーになる。
パラメータのカインドが EffectRow なら、引数を行として読むので、このエラーにならない:

  $ cat > alias.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > type Cb[E: EffectRow] = Callback[E]
  > let f[E](c: Cb[E]): Cb[E] = c
  > let g(c: Cb[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude alias.kel
  f : (Callback[R1]) => Callback[R1]
  g : (Callback[{Print}]) => Int32

エイリアスのパラメータのカインドは、本体からは決まらない。
Cb の E に注釈がなければ、E のカインドは Type であり、本体の Callback[E] がエラーになる:

  $ cat > alias_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > type Cb[E] = Callback[E]
  > let f[E](c: Cb[E]): Cb[E] = c
  > EOF
  $ diktor --type-check --no-prelude alias_bare.kel
  ! alias_bare.kel:4:23: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

型引数の読み方は、宣言されたパラメータのカインドによって変わる(sample.kel §6、sample.kel:252-255)。
EffectRow のパラメータの位置ではエフェクト行として読むので、{} は空の行になる。
同じ位置では、波括弧のない Print は {Print} の略記になる。
Type のパラメータの位置では、型として読む:

  $ cat > rowarg.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype Box[A] = Box(A)
  > let a(): Callback[{}] = Callback(fn() => {})
  > let b(c: Callback[Print]): Callback[Print] = c
  > let d(x: Box[{}]): Box[{}] = x
  > let e(): Box[{}] = Box({})
  > EOF
  $ diktor --type-check --no-prelude rowarg.kel
  a : () => Callback[{}]
  b : (Callback[{Print}]) => Callback[{Print}]
  d : (Box[{}]) => Box[{}]
  e : () => Box[{}]

同じ {} が位置によって別の意味になるが、どちらも {} と表示されるので、表示からは区別できない。
Type の位置の {} が空のレコード型(= Unit)であることは、値を入れると確かめられる:

  $ printf 'type Unit = {}\nnewtype Box[A] = Box(A)\nlet bad(): Box[{}] = Box(1)\n' > rowarg2.kel
  $ diktor --type-check --no-prelude rowarg2.kel
  ! rowarg2.kel:3:5: 型エラー: 注釈された返り値型を満たしません({} は Integral のインスタンスではありません)
  [1]

エイリアスのパラメータのカインドは、宣言順に依存しない。
束縛子に書いた形で決まるので、エイリアスを使う宣言がエイリアスより前にあっても、エイリアスが newtype より前にあっても同じである:

  $ cat > aliasorder.kel <<'EOF'
  > let g(c: Cb[{Print}]): Int32 = 0
  > type Cb[E: EffectRow] = Callback[E]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check aliasorder.kel
  g : (Callback[{Print}]) => Int32

Cb の E に注釈がない形は拒否する。
後ろで宣言する newtype の束縛子は、エイリアスのパラメータのカインドを決めない。
E のカインドは Type なので、先頭の g の型引数の {Print} は型として読まれ、その位置でエラーになる:

  $ cat > aliasorder_bare.kel <<'EOF'
  > let g(c: Cb[{Print}]): Int32 = 0
  > type Cb[E] = Callback[E]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check aliasorder_bare.kel
  ! aliasorder_bare.kel:1:13: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

newtype のパラメータを、エイリアスを通して、後ろで宣言する newtype に渡す場合である。
3 つのパラメータに注釈があれば、型検査に通る:

  $ cat > aliasfwd.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype A6[X: EffectRow] = MkA6(Cb2[X])
  > type Cb2[E: EffectRow] = Callback2[E]
  > newtype Callback2[E: EffectRow] = Callback2(() => Unit @ E)
  > let f[E](x: A6[E]): A6[E] = x
  > let g(x: A6[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude aliasfwd.kel
  f : (A6[R1]) => A6[R1]
  g : (A6[{Print}]) => Int32

A6 の X に注釈がなければ、X のカインドは Type である。
エイリアスの先の newtype が X を行として使っていても、変わらない:

  $ cat > aliasfwd_bare.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype A6[X] = MkA6(Cb2[X])
  > type Cb2[E: EffectRow] = Callback2[E]
  > newtype Callback2[E: EffectRow] = Callback2(() => Unit @ E)
  > let f[E](x: A6[E]): A6[E] = x
  > let g(x: A6[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude aliasfwd_bare.kel
  ! aliasfwd_bare.kel:3:26: 型エラー: 型パラメータ X のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に X: EffectRow と書いてください)
  [1]

newtype のフィールドから、後ろで宣言するエイリアスを通して具体的な行を渡す場合である。
エイリアスのパラメータのカインドは束縛子から分かるので、ラベルを書いた行(fwdalias)を行として読む。
要素のない波括弧(fwdalias2)も行として読む:

  $ cat > fwdalias.kel <<'EOF'
  > newtype H = MkH(Cb[{Print}])
  > type Cb[E: EffectRow] = Callback[E]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let fire(h: H): Unit @ Print = h match { case MkH(Callback(f)) => f() }
  > let h = MkH(Callback(fn() => println("hello")))
  > with_stdout(fn() => fire(h))
  > EOF
  $ diktor fwdalias.kel
  hello
  $ cat > fwdalias2.kel <<'EOF'
  > newtype J = MkJ(() => Unit @ Wr[{}])
  > type Wr[E: EffectRow]: EffectRow = {Print extends E}
  > let j = MkJ(fn() => println("wr"))
  > with_stdout(fn() => j match { case MkJ(f) => f() })
  > EOF
  $ diktor fwdalias2.kel
  wr

エイリアスのパラメータに注釈がない形は、どちらも拒否する。
fwdalias_bare では、型引数の {Print} が型として読まれる。
fwdalias2_bare では、結果を EffectRow と注釈したエイリアスでも、パラメータのカインドは Type のままなので、本体の extends の右がエラーになる:

  $ cat > fwdalias_bare.kel <<'EOF'
  > newtype H = MkH(Cb[{Print}])
  > type Cb[E] = Callback[E]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check fwdalias_bare.kel
  ! fwdalias_bare.kel:1:20: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]
  $ cat > fwdalias2_bare.kel <<'EOF'
  > newtype J = MkJ(() => Unit @ Wr[{}])
  > type Wr[E]: EffectRow = {Print extends E}
  > EOF
  $ diktor --type-check fwdalias2_bare.kel
  ! fwdalias2_bare.kel:2:40: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

newtype の本体が、後ろで宣言するエイリアスに具体的な行を渡す場合(fwdalias3)である。
エイリアスの本体が、後ろで宣言する newtype に具体的な行を渡す場合(fwdalias4)も確かめる。
どちらも、渡す先の束縛子に注釈があるので、型検査に通る:

  $ cat > fwdalias3.kel <<'EOF'
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, Th[{Print}]))
  > type Th[E: EffectRow] = () => Unit @ E
  > EOF
  $ diktor --type-check fwdalias3.kel
  $ cat > fwdalias4.kel <<'EOF'
  > newtype H = MkH(K[{}])
  > type K[E: EffectRow] = (() => Unit @ E, Callback[{Print}])
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check fwdalias4.kel

渡す先(Th と Callback)のパラメータに注釈がなければ、型引数の {Print} は型として読まれ、その位置でエラーになる:

  $ cat > fwdalias3_bare.kel <<'EOF'
  > newtype A = MkA(B[{}])
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, Th[{Print}]))
  > type Th[E] = () => Unit @ E
  > EOF
  $ diktor --type-check fwdalias3_bare.kel
  ! fwdalias3_bare.kel:2:51: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]
  $ cat > fwdalias4_bare.kel <<'EOF'
  > newtype H = MkH(K[{}])
  > type K[E: EffectRow] = (() => Unit @ E, Callback[{Print}])
  > newtype Callback[E] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check fwdalias4_bare.kel
  ! fwdalias4_bare.kel:2:50: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

エイリアスが指す newtype の本体で、EffectRow のパラメータより右に、エフェクトラベルがある場合である。
この場合も、エイリアスを間に挟んで型検査に通る:

  $ cat > fwdalias5.kel <<'EOF'
  > effect Log = { log: (String) => Unit }
  > newtype H = MkH(Cb[{}])
  > type Cb[E: EffectRow] = B[E]
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, () => Unit @ {Log}))
  > EOF
  $ diktor --type-check fwdalias5.kel

間に挟むエイリアス Cb の E に注釈がなければ、H の本体の Cb[{}] は読めるが({} は空のレコード型になる)、Cb の本体の B[E] がエラーになる:

  $ cat > fwdalias5_bare.kel <<'EOF'
  > effect Log = { log: (String) => Unit }
  > newtype H = MkH(Cb[{}])
  > type Cb[E] = B[E]
  > newtype B[E: EffectRow] = MkB((() => Unit @ E, () => Unit @ {Log}))
  > EOF
  $ diktor --type-check fwdalias5_bare.kel
  ! fwdalias5_bare.kel:3:16: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

EffectRow のパラメータに型を渡すと、エイリアスの型引数として読んだ時点でエラーになる:

  $ printf 'type Unit = {}\nnewtype Callback[E: EffectRow] = Callback(() => Unit @ E)\ntype Cb[E: EffectRow] = Callback[E]\nlet f(c: Cb[Int32]): Int32 = 0\n' > aliaskind.kel
  $ diktor --type-check --no-prelude aliaskind.kel
  ! aliaskind.kel:4:13: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]

パラメータを持つ EffectRow エイリアスは、行の要素の位置にも書ける。
引数の付いた要素は、エフェクトの表だけでなく、エイリアスの表からも探す。
エフェクトの表だけを調べる実装では、`未知のエフェクト: WithPrint` のエラーになる:

  $ cat > splice.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > effect Fs = {}
  > type WithPrint[E: EffectRow]: EffectRow = {Print extends E}
  > let f[E](x: Int32): Int32 @ {Fs, WithPrint[E]} = x
  > EOF
  $ diktor --type-check --no-prelude splice.kel
  f : (Int32) => Int32 @ {Fs, Print extends R1}

開いた行に展開されるエイリアスは、行の末尾以外にも書ける。
splice_row が、展開結果の行変数の手前に、残りの要素を挿入する。
展開の結果、行変数が 2 つになる行は型エラーである:

  $ cat > splice2.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > effect Fs = {}
  > type W[E: EffectRow]: EffectRow = {Print extends E}
  > type Both[E: EffectRow]: EffectRow = {W[E], Fs}
  > let f[E](x: Int32): Int32 @ {W[E], Fs} = x
  > let g[E](x: Int32): Int32 @ Both[E] = x
  > EOF
  $ diktor --type-check --no-prelude splice2.kel
  f : (Int32) => Int32 @ {Print, Fs extends R1}
  g : (Int32) => Int32 @ {Print, Fs extends R1}
  $ printf 'type Unit = {}\neffect Print = { print: (String) => Unit }\ntype W[E: EffectRow]: EffectRow = {Print extends E}\nlet f[E, E2](x: Int32): Int32 @ {W[E] extends E2} = x\n' > splice3.kel
  $ diktor --type-check --no-prelude splice3.kel
  ! splice3.kel:4:33: 型エラー: エイリアス W は開いた行に展開されるので、extends や別の開いた行と同じ行には置けません(行変数は 1 つまで)
  [1]
  $ printf 'type Unit = {}\neffect Print = { print: (String) => Unit }\ntype W[E: EffectRow]: EffectRow = {Print extends E}\nlet f[E](x: Int32): Int32 @ {W[E], W[E]} = x\n' > splice4.kel
  $ diktor --type-check --no-prelude splice4.kel
  ! splice4.kel:4:29: 型エラー: エイリアス W は開いた行に展開されるので、extends や別の開いた行と同じ行には置けません(行変数は 1 つまで)
  [1]

エフェクト行の位置に型の名前を書いたときは、`未知のエフェクト` ではなく `エフェクトではありません` と報告する。
Int32 は宣言されている名前で、未知ではないからである:

  $ cat > kinderr2.kel <<'EOF'
  > type Unit = {}
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let f(c: Callback[Int32]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude kinderr2.kel
  ! kinderr2.kel:3:19: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]

宣言のない名前は `未知のエフェクト` と報告する:

  $ printf 'newtype Callback[E: EffectRow] = Callback(() => Unit @ E)\nlet f(c: Callback[{Nope}]): Int32 = 0\n' > nope.kel
  $ diktor --type-check nope.kel
  ! nope.kel:2:19: 型エラー: 未知のエフェクト: Nope
  [1]

高カインドの型変数への適用でも、定義域のカインドを照合する。
関数の型パラメータのうち、[_] も注釈も書かないもののカインドは、シグネチャでの使い方から決まる(LangSpec §3.2)。
F[_] の定義域は Type なので、F[E] が E のカインドを Type に決め、次の @ E でエラーになる。
診断の位置が 2 番目に E を使う箇所になるのは、F[E] を読む時点では E のカインドが決まっておらず、照合に通るからである。
この照合によって、E を型と行の両方に使う f を拒否する:

  $ cat > hkt.kel <<'EOF'
  > type Unit = {}
  > let f[F[_], E](x: F[E], g: () => Unit @ E): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude hkt.kel
  ! hkt.kel:2:41: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

行としての使用を先に書くと、E のカインドが先に EffectRow に決まり、F[E] の位置でエラーになる:

  $ cat > hkt2.kel <<'EOF'
  > type Unit = {}
  > let f[F[_], E](g: () => Unit @ E, x: F[E]): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude hkt2.kel
  ! hkt2.kel:2:38: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが ς1 は EffectRow です
  [1]

E に注釈を書けば、カインドは使う順序によらず注釈で決まり、診断の位置は、注釈と合わない使い方の箇所になる。
hkt3 は hkt と同じ順序で E を使うが、エラーになるのは、先に書いた F[E] である:

  $ cat > hkt3.kel <<'EOF'
  > type Unit = {}
  > let f[F[_], E: EffectRow](x: F[E], g: () => Unit @ E): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude hkt3.kel
  ! hkt3.kel:2:30: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが ς1 は EffectRow です
  [1]

高カインドのパラメータに Type の引数を渡す通常の使い方は、型検査に通る:

  $ cat > hktok.kel <<'EOF'
  > let f[F[_], A](x: F[A]): F[A] = x
  > let g(xs: List[Int32]): List[Int32] = f(xs)
  > EOF
  $ diktor --type-check hktok.kel
  f : (F[A]) => F[A]
  g : (List[Int32]) => List[Int32]

値の型の位置では、読んだ型のカインドが Type でなければならない。
値の型の位置とは、矢印の引数と返り値、レコードのフィールド、タプルの要素、ヴァリアントのペイロードである。
EffectRow エイリアスを書くと、その位置でエラーになる:

  $ cat > valkind.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(x: (P, Int32)): Int32 = 0
  > EOF
  $ diktor --type-check valkind.kel
  ! valkind.kel:2:11: 型エラー: タプルの要素の型のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > valkind2.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(x: {a: P}): Int32 = 0
  > EOF
  $ diktor --type-check valkind2.kel
  ! valkind2.kel:2:14: 型エラー: レコードのフィールド a の型のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > valkind3.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(g: (P) => Int32): Int32 = 0
  > EOF
  $ diktor --type-check valkind3.kel
  ! valkind3.kel:2:11: 型エラー: 矢印の引数の型のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > valkind4.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(g: () => P @ {}): Int32 = 0
  > EOF
  $ diktor --type-check valkind4.kel
  ! valkind4.kel:2:16: 型エラー: 矢印の返り値の型のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > valkind5.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(x: #T(P)): Int32 = 0
  > EOF
  $ diktor --type-check valkind5.kel
  ! valkind5.kel:2:13: 型エラー: ヴァリアント #T のペイロードの型のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > valkind6.kel <<'EOF'
  > type P: EffectRow = {Print}
  > type class C2[A] { val m: (A) => P }
  > EOF
  $ diktor --type-check valkind6.kel
  ! valkind6.kel:2:34: 型エラー: 矢印の返り値の型のカインドが Type ではありません: {Print} :: EffectRow
  [1]

ペイロードは、ヴァリアント型の中でも検査する。
上の valkind5 は #T(P) だけの型だが、値の型として読めるケース(#U)と並べても、行を書いたケースの位置でエラーになる:

  $ cat > sumkind.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(x: #U(Int32) | #T(P)): Int32 = 0
  > EOF
  $ diktor --type-check sumkind.kel
  ! sumkind.kel:2:25: 型エラー: ヴァリアント #T のペイロードの型のカインドが Type ではありません: {Print} :: EffectRow
  [1]

型注釈の位置も、値の型の位置である。
診断は、内部名ではなく、注釈に書いた行とそのカインド({Print} :: EffectRow)を示す:

  $ cat > annotkind.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(x: P): Int32 = 0
  > EOF
  $ diktor --type-check annotkind.kel
  ! annotkind.kel:2:10: 型エラー: 型注釈のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > annotkind2.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let f(): P = ???
  > EOF
  $ diktor --type-check annotkind2.kel
  ! annotkind2.kel:2:10: 型エラー: 返り値の型注釈のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > annotkind3.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let m: P = ???
  > EOF
  $ diktor --type-check annotkind3.kel
  ! annotkind3.kel:2:8: 型エラー: 型注釈のカインドが Type ではありません: {Print} :: EffectRow
  [1]

上の annotkind2 は rec のない let だが、返り値の型注釈は、ほかの形の宣言でも同じように照合する。
次の 3 つは、extern、let rec、型クラスのインスタンスのメソッドの場合である。
どれも annotkind2 と同じメッセージのエラーになる:

  $ cat > extkind.kel <<'EOF'
  > type P: EffectRow = {Print}
  > extern "C" let nosuch(x: Float64): P
  > EOF
  $ diktor --type-check extkind.kel
  ! extkind.kel:2:36: 型エラー: 返り値の型注釈のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > reckind.kel <<'EOF'
  > type P: EffectRow = {Print}
  > let rec f(x: Int32): P = f(x)
  > EOF
  $ diktor --type-check reckind.kel
  ! reckind.kel:2:22: 型エラー: 返り値の型注釈のカインドが Type ではありません: {Print} :: EffectRow
  [1]
  $ cat > instkind.kel <<'EOF'
  > type P: EffectRow = {Print}
  > newtype Box = Box(Int32)
  > type class C[A] { val m: (A) => Int32 }
  > type instance C[Box] { let m(b): P = ??? }
  > EOF
  $ diktor --type-check instkind.kel
  ! instkind.kel:4:34: 型エラー: 返り値の型注釈のカインドが Type ではありません: {Print} :: EffectRow
  [1]

同じパラメータを行と値の両方に使う宣言は、タプルやレコードで囲んであっても、宣言の時点でエラーになる。
newtype のパラメータのカインドは束縛子で決まるので、エラーの位置は、読む順序によらず、そのカインドと合わない使い方の箇所である。
注釈がなければ、E のカインドは Type であり、@ E の位置がエラーになる(rowval と rowval2):

  $ cat > rowval.kel <<'EOF'
  > type Unit = {}
  > newtype Bad2[E] = Bad2((E, Int32), () => Unit @ E)
  > EOF
  $ diktor --type-check --no-prelude rowval.kel
  ! rowval.kel:2:49: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > rowval2.kel <<'EOF'
  > type Unit = {}
  > newtype Bad3[E] = Bad3(() => Unit @ E, {a: E})
  > EOF
  $ diktor --type-check --no-prelude rowval2.kel
  ! rowval2.kel:2:37: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

E を EffectRow と注釈すれば、同じ 2 つの宣言で、E を値の型として書いた位置がエラーになる:

  $ cat > rowval_row.kel <<'EOF'
  > type Unit = {}
  > newtype Bad2[E: EffectRow] = Bad2((E, Int32), () => Unit @ E)
  > EOF
  $ diktor --type-check --no-prelude rowval_row.kel
  ! rowval_row.kel:2:36: 型エラー: タプルの要素の型のカインドが Type ではありません: R1 :: EffectRow
  [1]
  $ cat > rowval2_row.kel <<'EOF'
  > type Unit = {}
  > newtype Bad3[E: EffectRow] = Bad3(() => Unit @ E, {a: E})
  > EOF
  $ diktor --type-check --no-prelude rowval2_row.kel
  ! rowval2_row.kel:2:55: 型エラー: レコードのフィールド a の型のカインドが Type ではありません: R1 :: EffectRow
  [1]

関数の型パラメータに注釈がないときは、先に読んだ箇所がカインドを決め、後に読んだ箇所がエラーになる。
タプルの要素は右から読むので、rowval3 では、右の E がカインドを Type に決め、左の @ E がエラーになる:

  $ cat > rowval3.kel <<'EOF'
  > type Unit = {}
  > let f[E](x: (() => Unit @ E, E)): Int32 = 0
  > EOF
  $ diktor --type-check --no-prelude rowval3.kel
  ! rowval3.kel:2:27: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

高カインドのパラメータを、引数を付けずに値の型の位置に書いた場合も、同じ照合でエラーになる。
タプルの要素として書いた場合も検査する:

  $ cat > hktval.kel <<'EOF'
  > type Unit = {}
  > newtype W[F[_]] = MkW((F, Int32))
  > EOF
  $ diktor --type-check --no-prelude hktval.kel
  ! hktval.kel:2:24: 型エラー: タプルの要素の型のカインドが Type ではありません: F :: [_] Type
  [1]

エフェクト位置に書けるのは、カインドが EffectRow の型だけである。
エフェクト位置とは、@ の右と EffectRow エイリアスの本体である(sample.kel §9、sample.kel:469)。
この照合がないと、Type の型の適用が行の末尾に入ったまま型検査に通る。
そのような型を持つ関数は、どこからも呼び出せない:

  $ printf 'let f(x: Int32): Int32 @ Option[Int32] = x\n' > effkind.kel
  $ diktor --type-check effkind.kel
  ! effkind.kel:1:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: Option[Int32] :: Type
  [1]
  $ printf 'type Unit = {}\ntype Pair2[A] = (A, A)\nlet f(x: Int32): Int32 @ Pair2[Int32] = x\n' > effkind2.kel
  $ diktor --type-check --no-prelude effkind2.kel
  ! effkind2.kel:3:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: (Int32, Int32) :: Type
  [1]

module で修飾した型名を @ の右に書いた場合(effkind3)も、同じ照合でエラーになる。
EffectRow エイリアスの本体に Type の型を書いた場合(effkind4)も同じである:

  $ printf 'module M { pub type T = Int32 }\nlet f(x: Int32): Int32 @ M.T = x\n' > effkind3.kel
  $ diktor --type-check effkind3.kel
  ! effkind3.kel:2:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: Int32 :: Type
  [1]
  $ printf 'type W: EffectRow = Option[Int32]\nlet f(x: Int32): Int32 @ W = x\n' > effkind4.kel
  $ diktor --type-check effkind4.kel
  ! effkind4.kel:1:21: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: Option[Int32] :: Type
  [1]

[_] を書かない型パラメータに型引数を付けた形(F[E])は、どの位置に書いても型エラーである(LangSpec §3.2)。
エフェクト位置に書いた場合も、型引数を読む前に、適用の先頭の位置でエラーにする。
診断は、束縛子に F[_] と書くように案内する:

  $ printf 'let f[F, E](x: Int32): Int32 @ F[E] = x\n' > effkind5.kel
  $ diktor --type-check effkind5.kel
  ! effkind5.kel:1:32: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

案内のとおりに F[_] と書いても、F[E] のカインドは Type なので、エフェクト位置には書けない。
型構成子の結果のカインドは Type であり、行を返す型構成子はない:

  $ printf 'let f[F[_], E](x: Int32): Int32 @ F[E] = x\n' > effkind5_hk.kel
  $ diktor --type-check effkind5_hk.kel
  ! effkind5_hk.kel:1:35: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1[ς2] :: Type
  [1]

EffectRow のパラメータに渡す型引数に書いた場合も同じである。
[_] のない F への適用 F[E] を Callback に渡すと、その宣言の F[E] の位置でエラーになる。
f に閉じた行の Callback を渡す g の本体までは進まない:

  $ cat > hktrow.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let f[F, E](c: Callback[F[E]]): Int32 = 0
  > let g(c: Callback[{}]): Int32 = f(c)
  > EOF
  $ diktor --type-check hktrow.kel
  ! hktrow.kel:2:25: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

newtype の本体に書いた場合と、EffectRow エイリアスの型引数に書いた場合も同じである:

  $ cat > hktrow2.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype Holder[F, E] = Holder(Callback[F[E]])
  > EOF
  $ diktor --type-check hktrow2.kel
  ! hktrow2.kel:2:40: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]
  $ cat > hktrow3.kel <<'EOF'
  > type W[E: EffectRow]: EffectRow = {Print extends E}
  > let f[F, E](x: Int32): Int32 @ W[F[E]] = x
  > EOF
  $ diktor --type-check hktrow3.kel
  ! hktrow3.kel:2:34: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

この 3 つの宣言は、F[_] と書いても拒否する。
F[E] のカインドは Type であり、EffectRow のパラメータには渡せない。
診断は、型構成子かエイリアスの名前と、型引数の位置を示す:

  $ cat > hktrow_hk.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let f[F[_], E](c: Callback[F[E]]): Int32 = 0
  > EOF
  $ diktor --type-check hktrow_hk.kel
  ! hktrow_hk.kel:2:19: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが ς1[ς2] は Type です
  [1]
  $ cat > hktrow2_hk.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype Holder[F[_], E] = Holder(Callback[F[E]])
  > EOF
  $ diktor --type-check hktrow2_hk.kel
  ! hktrow2_hk.kel:2:34: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが F[A] は Type です
  [1]
  $ cat > hktrow3_hk.kel <<'EOF'
  > type W[E: EffectRow]: EffectRow = {Print extends E}
  > let f[F[_], E](x: Int32): Int32 @ W[F[E]] = x
  > EOF
  $ diktor --type-check hktrow3_hk.kel
  ! hktrow3_hk.kel:2:35: 型エラー: 型エイリアス W の型引数のカインドが一致しません: EffectRow を期待しましたが ς1[ς2] は Type です
  [1]

レコードの行の extends の右と、ヴァリアント型の末尾に書いた場合も、G[Int32] の位置でエラーにする。
hktrow6 では、後ろの Callback[G[Int32]] を読む前に、先に書いた extends の右でエラーになる:

  $ cat > hktrow6.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let f[G](r: {x: Int32 extends G[Int32]}, c: Callback[G[Int32]]): Int32 = r.x
  > EOF
  $ diktor --type-check hktrow6.kel
  ! hktrow6.kel:2:31: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  [1]
  $ cat > hktrow7.kel <<'EOF'
  > let f[G](v: #A(Int32) | G[Int32]): Int32 = 0
  > EOF
  $ diktor --type-check hktrow7.kel
  ! hktrow7.kel:1:25: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  [1]

G[_] と書いても、G[Int32] はデータの行にならないので、この 2 か所には書けない:

  $ cat > hktrow6_hk.kel <<'EOF'
  > let f[G[_]](r: {x: Int32 extends G[Int32]}): Int32 = r.x
  > EOF
  $ diktor --type-check hktrow6_hk.kel
  ! hktrow6_hk.kel:1:16: 型エラー: extends の右は行かレコード型でなければなりません
  [1]
  $ cat > hktrow7_hk.kel <<'EOF'
  > let f[G[_]](v: #A(Int32) | G[Int32]): Int32 = 0
  > EOF
  $ diktor --type-check hktrow7_hk.kel
  ! hktrow7_hk.kel:1:16: 型エラー: ヴァリアント型の要素になれない型です: ς1[Int32]
  [1]

Type エイリアスの本体に書いた場合も、エイリアスの宣言の F[E] の位置でエラーになる。
F[_] と書いた形(hktrow5_hk)は、Callback の型引数のカインドの不一致として報告する:

  $ cat > hktrow5.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > type Cb[F, E] = Callback[F[E]]
  > EOF
  $ diktor --type-check hktrow5.kel
  ! hktrow5.kel:2:26: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]
  $ cat > hktrow5_hk.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > type Cb[F[_], E] = Callback[F[E]]
  > EOF
  $ diktor --type-check hktrow5_hk.kel
  ! hktrow5_hk.kel:2:20: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが ς1[ς2] は Type です
  [1]

この検査は、型引数を渡す先の宣言を見ない。
Callback を後ろで宣言しても(hktrow4)、上の hktrow2 と同じく、F[E] の位置で同じ診断になる:

  $ cat > hktrow4.kel <<'EOF'
  > newtype Holder[F, E] = Holder(Callback[F[E]])
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check hktrow4.kel
  ! hktrow4.kel:1:40: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

渡す先のパラメータが RecordRow で、後ろで宣言されている場合である。
この場合も、G[Int32] の位置で報告する(hktrow8)。
G[_] と書いた形(hktrow8_hk)は、Box の型引数のカインドの不一致になる:

  $ cat > hktrow8.kel <<'EOF'
  > newtype H[G] = MkH(Box[G[Int32]])
  > newtype Box[R: RecordRow] = MkBox({x: Int32 extends R})
  > EOF
  $ diktor --type-check hktrow8.kel
  ! hktrow8.kel:1:24: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  [1]
  $ cat > hktrow8_hk.kel <<'EOF'
  > newtype H[G[_]] = MkH(Box[G[Int32]])
  > newtype Box[R: RecordRow] = MkBox({x: Int32 extends R})
  > EOF
  $ diktor --type-check hktrow8_hk.kel
  ! hktrow8_hk.kel:1:23: 型エラー: 型構成子 Box の第1引数のカインドが一致しません: RecordRow を期待しましたが F[Int32] はレコード型ではありません
  [1]

型エイリアスの本体から、後ろで宣言する newtype に渡す場合も、上の hktrow5 と同じ診断になる:

  $ cat > hktrow9.kel <<'EOF'
  > type Cb[F, E] = Callback[F[E]]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > EOF
  $ diktor --type-check hktrow9.kel
  ! hktrow9.kel:1:26: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

型変数の部分適用を、型構成子を取るパラメータに渡す宣言(T[F[String]])は、型検査に通る。
渡す側の F は F[_, _]、受け取る側の G は G[_] と書く:

  $ cat > hktrowok.kel <<'EOF'
  > newtype T[G[_]] = MkT(G[Int32])
  > let g[F[_, _]](x: T[F[String]], y: F[String, Int32]): Int32 = 0
  > EOF
  $ diktor --type-check hktrowok.kel
  g : (T[F[String]], F[String, Int32]) => Int32

[_] を書かなければ、渡す側でも受け取る側でも、型引数を付けた位置でエラーになる。
型引数を付ける使い方は、型パラメータを型構成子にしない:

  $ cat > hktrowok_bare.kel <<'EOF'
  > newtype T[G] = MkT(G[Int32])
  > let g[F[_, _]](x: T[F[String]], y: F[String, Int32]): Int32 = 0
  > EOF
  $ diktor --type-check hktrowok_bare.kel
  ! hktrowok_bare.kel:1:20: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  [1]
  $ cat > hktrowok_bare2.kel <<'EOF'
  > newtype T[G[_]] = MkT(G[Int32])
  > let g[F](x: T[F[String]], y: F[String, Int32]): Int32 = 0
  > EOF
  $ diktor --type-check hktrowok_bare2.kel
  ! hktrowok_bare2.kel:2:15: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

展開結果が型パラメータそのものになるエイリアス `type Id[A] = A` のパラメータも、注釈がないのでカインドは Type である。
このエイリアスは、値の型には使える。
結果の注釈を省略した形と、: Type と書いた形(Id2)は同じである(LangSpec §3.3):

  $ cat > idtype.kel <<'EOF'
  > type Id[A] = A
  > type Id2[A]: Type = Id[A]
  > let x: Id[Int32] = 1
  > let y: Id2[(Int32, String)] = (2, "a")
  > EOF
  $ diktor --type-check idtype.kel
  x : Int32
  y : (Int32, String)

Id を行には使えない。
EffectRow の型パラメータ X を Id に渡すと、Id の型引数のカインドの不一致でエラーになる。
本体が A そのものであっても、A のカインドが X に合わせて変わることはない。
結果の注釈を : Type と書いた形(idrow2)も、同じ位置で同じ診断になる:

  $ cat > idrow.kel <<'EOF'
  > type Id[A] = A
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype N[X: EffectRow] = MkN(Callback[Id[X]])
  > let f(n: N[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check idrow.kel
  ! idrow.kel:3:40: 型エラー: 型エイリアス Id の型引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  [1]
  $ cat > idrow2.kel <<'EOF'
  > type Id[A]: Type = A
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype N[X: EffectRow] = MkN(Callback[Id[X]])
  > let f(n: N[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check idrow2.kel
  ! idrow2.kel:3:40: 型エラー: 型エイリアス Id の型引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  [1]

恒等のエイリアスを重ねた Id2 でも同じである:

  $ cat > idrow3.kel <<'EOF'
  > type Id[A] = A
  > type Id2[A] = Id[A]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype N2[X: EffectRow] = MkN2(Callback[Id2[X]])
  > let f2(n: N2[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check idrow3.kel
  ! idrow3.kel:4:42: 型エラー: 型エイリアス Id2 の型引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  [1]

@ の右に書いた場合である。
関数の型パラメータ E のカインドは、Id の型引数の位置から Type に決まるので、Id[E] は Type の型であり、エフェクト位置には書けない。
: Type と書いた形(ideff2)も同じ診断になる:

  $ cat > ideff.kel <<'EOF'
  > type Id[A] = A
  > let f[E](x: Int32): Int32 @ Id[E] = x
  > EOF
  $ diktor --type-check ideff.kel
  ! ideff.kel:2:29: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  [1]
  $ cat > ideff2.kel <<'EOF'
  > type Id[A]: Type = A
  > let f[E](x: Int32): Int32 @ Id[E] = x
  > EOF
  $ diktor --type-check ideff2.kel
  ! ideff2.kel:2:29: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  [1]

レコードの行の extends の右(idext)と、リージョンの位置(idregion)にも書けない。
リージョンは型エイリアスの結果にならないので、Ref の第 1 引数にエイリアスの使用は書けない(LangSpec §3.3):

  $ cat > idext.kel <<'EOF'
  > type Id[A] = A
  > let f[R](r: {x: Int32 extends Id[R]}): Int32 = r.x
  > EOF
  $ diktor --type-check idext.kel
  ! idext.kel:2:13: 型エラー: extends の右は行かレコード型でなければなりません
  [1]
  $ cat > idregion.kel <<'EOF'
  > type Id[A] = A
  > let f[h](r: Ref[Id[h], Int32]): Int32 = 0
  > EOF
  $ diktor --type-check idregion.kel
  ! idregion.kel:2:13: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  [1]

行変数に別の名前を付けるエイリアスは、パラメータと結果の両方を EffectRow と注釈して書く。
このエイリアスと、それを重ねた Id2 は、EffectRow のパラメータへの型引数に書ける:

  $ cat > idrowok.kel <<'EOF'
  > type Id[A: EffectRow]: EffectRow = A
  > type Id2[A: EffectRow]: EffectRow = Id[A]
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype N[X: EffectRow] = MkN(Callback[Id[X]])
  > let f(n: N[{Print}]): Int32 = 0
  > newtype N2[X: EffectRow] = MkN2(Callback[Id2[X]])
  > let f2(n: N2[{Print}]): Int32 = 0
  > EOF
  $ diktor --type-check idrowok.kel
  f : (N[{Print}]) => Int32
  f2 : (N2[{Print}]) => Int32

EffectRow エイリアスの適用は、読んだ結果のカインドが EffectRow なので、エフェクト位置に書ける。
module で修飾したエイリアスも、パラメータを持つエイリアスも同じである:

  $ cat > effok.kel <<'EOF'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > module M { pub type W[E: EffectRow]: EffectRow = {Print extends E} }
  > let f[E](x: Int32): Int32 @ M.W[E] = x
  > EOF
  $ diktor --type-check --no-prelude effok.kel
  f : (Int32) => Int32 @ {Print extends R1}

型引数として読んだ型のカインドが合わないときは、型構成子の名前と引数の位置を示す診断にする。
エフェクト位置の診断(`エフェクト位置の型のカインドが EffectRow ではありません`)は使わない:

  $ printf 'newtype Callback[E: EffectRow] = Callback(() => Unit @ E)\nlet f(c: Callback[Option[Int32]]): Int32 = 0\n' > nest2.kel
  $ diktor --type-check nest2.kel
  ! nest2.kel:2:10: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが Option[Int32] は Type です
  [1]

エフェクト位置に名前や型の適用を書いて、読んだ結果が行にならなかったときの診断は 3 通りあり、それぞれ別の事実を報告する。
修飾も型引数もない名前が型として登録されていなければ、`未知のエフェクト: Nope` と報告する(名前の書き間違い。上の nope)。
登録されていれば、`型 Int32 はエフェクトではありません` と報告する(書く位置の間違い。上の kinderr2)。
module で修飾した名前と型の適用は、読んだ結果のカインドを調べる。
EffectRow でなければ、`エフェクト位置の型のカインドが EffectRow ではありません` と報告する。
3 つを 1 つのメッセージにまとめると、どれかの場合に事実と合わなくなる。
エフェクト位置でエラーになる診断は、この 3 つだけではない。
カインドが EffectRow でない型パラメータと Type エイリアスは、名前を参照した時点で、手前の分岐が別のメッセージで先にエラーにする。
その例は、下の regionkind、上の classrow と classrow2、次の effkind6 である:

  $ printf 'type P = Int32\nlet f(x: Int32): Int32 @ P = x\n' > effkind6.kel
  $ diktor --type-check effkind6.kel
  ! effkind6.kel:2:26: 型エラー: エフェクト位置に Type エイリアス P は使えません(: EffectRow を付けてください)
  [1]

逆に、カインドの注釈のないエイリアス(と : Type を付けたエイリアス)の本体がエフェクト行になる場合は、宣言の位置でエラーにする。
このエイリアスは、値の型の位置ではカインドの不一致でエラーになる。
エフェクト位置でも Type エイリアスとしてエラーになるので、どこにも書けない。
診断は、: EffectRow の注釈を付けるように案内する:

  $ cat > aliasrow.kel <<'EOF'
  > effect Log = { log: (String) => Unit }
  > type P: EffectRow = {Log}
  > type Q = P
  > EOF
  $ diktor --type-check aliasrow.kel
  ! aliasrow.kel:3:10: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: {Log} :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)
  [1]
  $ printf 'effect Log = { log: (String) => Unit }\ntype P: EffectRow = {Log}\ntype Q: Type = P\n' > aliasrow2.kel
  $ diktor --type-check aliasrow2.kel
  ! aliasrow2.kel:3:16: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: {Log} :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)
  [1]

パラメータを持つエイリアスも同じである。
Q のパラメータを EffectRow と注釈しても、結果の注釈がなければ、Q は Type エイリアスである。
本体が行なので、宣言の位置でエラーにする:

  $ cat > aliasrow3.kel <<'EOF'
  > effect Log = { log: (String) => Unit }
  > type P[E: EffectRow]: EffectRow = {Log extends E}
  > type Q[E: EffectRow] = P[E]
  > let f[E](x: Int32): Int32 @ Q[E] = x
  > EOF
  $ diktor --type-check aliasrow3.kel
  ! aliasrow3.kel:3:24: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: {Log extends ς1} :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)
  [1]

import したファイルのエイリアスでも、診断はそのファイルの中での名前を示す:

  $ printf 'effect Log = { log: (String) => Unit }\npub type P[E: EffectRow]: EffectRow = {Log extends E}\npub type Q[E: EffectRow] = P[E]\npub type Id[A] = A\n' > aliasrowlib.kel
  $ printf 'from "./aliasrowlib" import { Id }\nlet x: Id[Int32] = 4\n' > aliasrowmain.kel
  $ diktor --type-check aliasrowmain.kel
  ! aliasrowlib.kel:3:28: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: {Log extends ς1} :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)
  [1]

本体が型構成子のカインドを持つエイリアスも、宣言の位置でエラーにする(LangSpec §3.3)。
高カインドのパラメータを引数なしで書いた本体(aliasrow4 の Q)は、Type でも行でもない。
エイリアスの結果のカインドは Type か EffectRow なので、型構成子に名前を付けるエイリアスは、どこでも使わなくても書けない。
aliasrow4 では、後ろの App と get を読む前に、1 行目でエラーになる:

  $ cat > aliasrow4.kel <<'EOF'
  > type Q[F[_]] = F
  > type App[G[_]] = G[Int32]
  > let get[F[_]](x: App[Q[F]], f: (F[Int32]) => Int32): Int32 = f(x)
  > echoln(show(get(Some(5), fn(o) => o match { case Some(n) => n case None => 0 })))
  > EOF
  $ diktor aliasrow4.kel
  ! aliasrow4.kel:1:16: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: ς1 :: [_] Type(型構成子に名前を付ける型エイリアスは書けません)
  [1]

型引数を 1 個だけ残した部分適用が本体の場合(aliasrow4b)も同じである:

  $ cat > aliasrow4b.kel <<'EOF'
  > type P[G[_, _], A] = G[A]
  > EOF
  $ diktor --type-check aliasrow4b.kel
  ! aliasrow4b.kel:1:22: 型エラー: Type エイリアス P の本体のカインドが Type ではありません: ς1[ς2] :: [_] Type(型構成子に名前を付ける型エイリアスは書けません)
  [1]

型構成子のパラメータを取るエイリアスそのものは書ける。
本体が G[Int32] のように Type の型であればよく、aliasrow4 から Q を除いた形は実行できる:

  $ cat > aliasrow4c.kel <<'EOF'
  > type App[G[_]] = G[Int32]
  > let get[F[_]](x: App[F], f: (F[Int32]) => Int32): Int32 = f(x)
  > echoln(show(get(Some(5), fn(o) => o match { case Some(n) => n case None => 0 })))
  > EOF
  $ diktor aliasrow4c.kel
  5

本体のカインドの照合は、パス 2 で宣言順に行う。
aliasrow5 では、エイリアスより前の宣言が、パラメータのない Q を @ Q と書いている。
この使用は、それだけで Type エイリアスの誤用としてエラーになるので、使用箇所の診断が宣言の位置の診断より先に出る:

  $ cat > aliasrow5.kel <<'EOF'
  > effect Log = { log: (String) => Unit }
  > let f(x: Int32): Int32 @ Q = x
  > type P: EffectRow = {Log}
  > type Q = P
  > EOF
  $ diktor --type-check aliasrow5.kel
  ! aliasrow5.kel:2:26: 型エラー: エフェクト位置に Type エイリアス Q は使えません(: EffectRow を付けてください)
  [1]

エフェクト行の {… extends <ty>} の右も、エフェクト位置である(文法上、extends の右は eff ではなく ty である)。
ここに書いた型も、読んだ結果のカインドを EffectRow と照合する:

  $ printf 'let f(x: Int32): Int32 @ {extends #Tag} = x\n' > effkind7.kel
  $ diktor --type-check effkind7.kel
  ! effkind7.kel:1:35: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: #Tag :: Type
  [1]

run が導入するリージョン変数 h のカインドは Region である(LangSpec §14.1、sample.kel:670)。
そのため、行の位置(@ h)には書けない:

  $ cat > regionkind.kel <<'EOF'
  > let f(): Int32 = run h {
  >   let g: () => Int32 @ h = fn() => 1
  >   g()
  > }
  > EOF
  $ diktor --type-check regionkind.kel
  ! regionkind.kel:2:24: 型エラー: 型パラメータ h のカインドは Region なので、エフェクト行の位置には書けません
  [1]

h は、値の型の位置にも書けない。
値の型の位置はカインド Type を要求し、h のカインドは Region だからである:

  $ cat > regionkind2.kel <<'EOF'
  > let f(): Int32 = run h {
  >   let g: (h) => Int32 = fn(x) => 1
  >   0
  > }
  > EOF
  $ diktor --type-check regionkind2.kel
  ! regionkind2.kel:2:11: 型エラー: 矢印の引数の型のカインドが Type ではありません: ς1 :: Region
  [1]

Ref と MutableArray の第 1 引数のカインドは Region である。
リージョンの位置にリージョンでない型を書いた型は、その型を書いた位置で拒否する(LangSpec §14.1):

  $ cat > refkind.kel <<'KEL'
  > let f(r: Ref[Int32, Int32]): Int32 = 0
  > KEL
  $ diktor --type-check refkind.kel
  ! refkind.kel:1:10: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが Int32 は Type です
  [1]

リージョンの位置に書けるのは、run のリージョン変数と、カインドが Region の型パラメータである。
関数の型パラメータは、注釈がなくても、Ref の第 1 引数に書けば Region に決まる(g の A)。
h: Region と注釈してもよい(k の h):

  $ cat > refkindok.kel <<'KEL'
  > let g[A](r: Ref[A, Int32]): Int32 = 0
  > let k[h: Region](r: MutableArray[h, Int32]): Int32 = 0
  > KEL
  $ diktor --type-check refkindok.kel
  g : (Ref[h, Int32]) => Int32
  k : (MutableArray[h, Int32]) => Int32

Heap の引数のカインドも Region である。
@ Heap[Int32] と注釈した関数は、呼び出す箇所がなくても、宣言の位置で拒否する:

  $ cat > refkind3.kel <<'KEL'
  > let f(): Int32 @ Heap[Int32] = 0
  > KEL
  $ diktor --type-check refkind3.kel
  ! refkind3.kel:1:23: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Int32 :: Type
  [1]

run の本体の中の型注釈でも同じである。
Ref[Int32, Int32] という注釈は、Ref.new の結果と照合する前に、注釈の位置でカインドの不一致になる:

  $ cat > refkind5.kel <<'KEL'
  > let v: Int32 = run h { let r: Ref[Int32, Int32] = Ref.new(0); 0 }
  > KEL
  $ diktor --type-check refkind5.kel
  ! refkind5.kel:1:31: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが Int32 は Type です
  [1]

MutableArray の第 1 引数も、同じメッセージで報告する:

  $ cat > refkind6.kel <<'KEL'
  > let v: Int32 = run h { let a: MutableArray[String, Int32] = MutableArray.new(3, 0); 0 }
  > KEL
  $ diktor --type-check refkind6.kel
  ! refkind6.kel:1:31: 型エラー: 型構成子 MutableArray の第1引数のカインドが一致しません: Region を期待しましたが String は Type です
  [1]

Heap の引数がどちらもスコーレム定数(型パラメータを固定した定数)のときは、ほかのリージョンのヒープを使おうとしたものとして報告する。
次の例は、型パラメータ A のヒープを使う関数を、run h の本体で呼ぶ。
A と h は別のスコーレム定数なので、一致しない:

  $ cat > refkind9.kel <<'KEL'
  > let f[A](g: () => Int32 @ Heap[A]): Int32 = run h { g() }
  > KEL
  $ diktor --type-check refkind9.kel
  ! refkind9.kel:1:53: 型エラー: ほかのリージョンのヒープを使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]
