注釈に書いたエフェクト行の読み方をテストする(sample.kel §9、LangSpec §13.2)。入れ子の矢印で省略した @ は @ {} と読む。
最も外側の矢印に書いた閉じた行は、@ {} も含めて、そのまま束縛の型になる。@ を省略した let が推論した閉じた行も同じである。
閉じた行を持つ関数は、呼び出すとき、名前で参照するとき、関数型を要求する位置に置くときに、行の末尾を開く
(LangSpec §13.2 の、使用時に行を開く規則)。閉じた空の行は @ {} と表示され、1 回しか現れない行変数だけの行は表示されないので、型の表示だけでは区別できない性質は、
型検査に通るかどうかでも固定する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

入れ子の矢印で省略した @ は @ {}、つまり純粋と読む。行を伝えるには、行変数を型パラメータに取る(sample.kel §9):

  $ cat > nested1.kel <<'KEL'
  > type Unit = {}
  > effect A = { opa: () => Unit }
  > let call_pure(f: () => Unit): Unit = f()
  > let call_a[E](f: () => Unit @ E): Unit @ E = f()
  > let mk_a(): Unit @ A = perform opa()
  > KEL
  $ diktor --type-check --no-prelude nested1.kel
  call_pure : (() => {} @ {}) => {}
  call_a : (() => {} @ R1) => {} @ R1
  mk_a : () => {} @ {A}

  $ cat > nested2.kel <<'KEL'
  > type Unit = {}
  > effect A = { opa: () => Unit }
  > let call_pure(f: () => Unit): Unit = f()
  > let bad(): Unit @ A = call_pure(fn() => perform opa())
  > KEL
  $ diktor --type-check --no-prelude nested2.kel
  call_pure : (() => {} @ {}) => {}
  ! nested2.kel:4:41: 型エラー: エフェクト A をここでは実行できません(ラベル A がありません(行は閉じています))(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

レコード型のフィールドとタプル型の要素に書いた矢印も入れ子の矢印である。省略した @ は @ {} と読むので、
エフェクトを起こすクロージャは渡せない。@ で書いた行は、閉じたまま型に残る:

  $ cat > nestrec.kel <<'KEL'
  > let use(r: {go: () => Unit}): Unit = r.go()
  > let pair(p: (() => Unit, Int32)): Int32 = p._1
  > let mk(): {go: () => Unit @ Console} = {go = fn() => echoln("hi")}
  > let mkt(): (() => Unit @ Console, Int32) = (fn() => echoln("hi"), 1)
  > KEL
  $ diktor --type-check nestrec.kel
  use : ({go: () => {} @ {}}) => {}
  pair : ((() => {} @ {}, Int32)) => Int32
  mk : () => {go: () => {} @ {Console}}
  mkt : () => (() => {} @ {Console}, Int32)

  $ cat > nestrec2.kel <<'KEL'
  > let use(r: {go: () => Unit}): Unit = r.go()
  > let main(): Unit @ Console = use({go = fn() => echoln("x")})
  > KEL
  $ diktor --type-check nestrec2.kel
  use : ({go: () => {} @ {}}) => {}
  ! nestrec2.kel:2:48: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

タプル型の要素でも同じである。上の pair の表示が @ {} であることに加えて、エフェクトを起こす関数を渡すと型エラーになることを固定する:

  $ cat > nestrec3.kel <<'KEL'
  > let pair(p: (() => Unit, Int32)): Int32 = p._1
  > let main(): Int32 @ Console = pair((fn() => echoln("x"), 1))
  > KEL
  $ diktor --type-check nestrec3.kel
  pair : ((() => {} @ {}, Int32)) => Int32
  ! nestrec3.kel:2:45: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

入れ子の矢印に書いたラベル付きの行も、書いたとおりに読む。受け取った関数の行を自分の行に伝えるには、行変数を明示する。
閉じた行を持つ関数は呼び出すときに行の末尾を開くので、本体の行がそのラベルを含んでいれば呼び出せる:

  $ cat > nested3.kel <<'KEL'
  > type Unit = {}
  > effect A = { opa: () => Unit }
  > let call(f: () => Unit @ A): Unit @ A = f()
  > KEL
  $ diktor --type-check --no-prelude nested3.kel
  call : (() => {} @ {A}) => {} @ {A}

本体の行のほうが広くても同じで、@ {A, B} の本体から、@ A の引数 f と関数 g を呼び出せる:

  $ cat > nested3wide.kel <<'KEL'
  > type Unit = {}
  > effect A = { opa: () => Unit }
  > effect B = { opb: () => Unit }
  > let g(): Unit @ A = perform opa()
  > let call(f: () => Unit @ A): Unit @ {A, B} = { f(); g(); perform opb() }
  > KEL
  $ diktor --type-check --no-prelude nested3wide.kel
  g : () => {} @ {A}
  call : (() => {} @ {A}) => {} @ {A, B}

型エイリアスを展開して現れる矢印も入れ子の矢印として読む(sample.kel §9、第11章 §11.5 の規則 4):

  $ cat > alias.kel <<'KEL'
  > type Unit = {}
  > effect A = { opa: () => Unit }
  > type Thunk = () => Unit
  > let pure_ok(t: Thunk): Unit = t()
  > let bad(): Thunk = fn() => perform opa()
  > KEL
  $ diktor --type-check --no-prelude alias.kel
  pure_ok : (() => {} @ {}) => {}
  ! alias.kel:5:5: 型エラー: 注釈された返り値型を満たしません(ラベル A がありません(行は閉じています))
  [1]

effect の操作の型の引数に書いた矢印も入れ子の矢印として読む(LangSpec §13.2):

  $ cat > opsig.kel <<'KEL'
  > type Unit = {}
  > effect Async2 = { yield2: () => Unit }
  > effect Nur  = { spawn:  (() => Unit @ Async2) => Unit }
  > effect NurP = { spawnp: (() => Unit) => Unit }
  > let ok(f: () => Unit @ Async2): Unit @ Nur = perform spawn(f)
  > KEL
  $ diktor --type-check --no-prelude opsig.kel
  ok : (() => {} @ {Async2}) => {} @ {Nur}
  $ cat > opsig2.kel <<'KEL'
  > type Unit = {}
  > effect Async2 = { yield2: () => Unit }
  > effect NurP = { spawnp: (() => Unit) => Unit }
  > let bad(f: () => Unit @ Async2): Unit @ NurP = perform spawnp(f)
  > KEL
  $ diktor --type-check --no-prelude opsig2.kel
  ! opsig2.kel:4:63: 型エラー: ラベル Async2 がありません(行は閉じています)(操作 spawnp の引数の型が求める関数の行は空 = 純粋です。操作の型の矢印は書いたとおりに読み、@ の省略は @ {} と読みます。エフェクトを起こす関数を通すなら、操作の型のその矢印に @ で行を書いてください。LangSpec §13.2)
  [1]

操作の型は型パラメータを持たないので、その中の矢印の行は、型エイリアスを展開した後の
操作の型に書いた行で決まる。opsigresume は resume の引数に f を渡す形である。
f の行 Async2 が、操作の返り値の型にある矢印の行(@ を省略したので空である)と一致しないので、
上の opsig2 と同じ案内が診断に付く:

  $ cat > opsigresume.kel <<'KEL'
  > type Unit = {}
  > effect Async2 = { yield2: () => Unit }
  > effect Mk = { mk: () => (() => Unit) }
  > let g(f: () => Unit @ Async2): Unit = (perform mk())() handle {
  >   case mk() => resume(f)
  >   case return(x) => x
  > }
  > KEL
  $ diktor --type-check --no-prelude opsigresume.kel
  ! opsigresume.kel:5:23: 型エラー: ラベル Async2 がありません(行は閉じています)(操作の返り値の型が求める関数の行は空 = 純粋です。操作の型の矢印は書いたとおりに読み、@ の省略は @ {} と読みます。エフェクトを起こす関数を通すなら、操作の型のその矢印に @ で行を書いてください。LangSpec §13.2)
  [1]

空の行のエイリアス P を使って @ P と書いた操作の型の矢印も、展開すると @ {} なので、
同じ案内が付く:

  $ cat > opsigalias.kel <<'KEL'
  > type P: EffectRow = {}
  > effect Reg = { reg: (() => Unit @ P) => Unit }
  > let use(f: () => Unit @ Console): Unit @ Reg = perform reg(f)
  > KEL
  $ diktor --type-check opsigalias.kel
  ! opsigalias.kel:3:60: 型エラー: ラベル Console がありません(行は閉じています)(操作 reg の引数の型が求める関数の行は空 = 純粋です。操作の型の矢印は書いたとおりに読み、@ の省略は @ {} と読みます。エフェクトを起こす関数を通すなら、操作の型のその矢印に @ で行を書いてください。LangSpec §13.2)
  [1]

操作の型の、行が空である矢印の位置に無名関数を直接渡すと、本体はその空の行を有効な
エフェクト行として推論する。そのため本体の perform は、閉じた空の行のもとで操作を起こすものとして
拒否され、この位置の行が空、つまり純粋であることの案内が付く:

  $ cat > opsiglam.kel <<'KEL'
  > type Unit = {}
  > effect Async2 = { yield2: () => Unit }
  > effect NurP = { spawnp: (() => Unit) => Unit }
  > let bad(): Unit @ {NurP, Async2} = perform spawnp(fn() => perform yield2())
  > KEL
  $ diktor --type-check --no-prelude opsiglam.kel
  ! opsiglam.kel:4:59: 型エラー: エフェクト Async2 をここでは実行できません(ラベル Async2 がありません(行は閉じています))(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

引数の型の不一致は行の不一致より先に報告するので、案内は付かない:

  $ cat > opsigargty.kel <<'KEL'
  > type Unit = {}
  > effect Async2 = { yield2: () => Unit }
  > effect NurP = { spawnp: ((Int32) => Unit) => Unit }
  > let bad(f: (String) => Unit @ Async2): Unit @ NurP = perform spawnp(f)
  > KEL
  $ diktor --type-check --no-prelude opsigargty.kel
  ! opsigargty.kel:4:69: 型エラー: 型が一致しません: String と Int32
  [1]

操作の型の矢印の行が空でないときの行の不一致は、@ の省略とは関係がないので、
案内は付かない:

  $ cat > opsigrow.kel <<'KEL'
  > type Unit = {}
  > effect Async2 = { yield2: () => Unit }
  > effect Nur = { spawn: (() => Unit @ Async2) => Unit }
  > effect Other = { o: () => Unit }
  > let bad(f: () => Unit @ Other): Unit @ Nur = perform spawn(f)
  > KEL
  $ diktor --type-check --no-prelude opsigrow.kel
  ! opsigrow.kel:5:60: 型エラー: ラベル Other がありません(行は閉じています)
  [1]

入れ子の矢印で省略した @ を使って、エフェクトを隠すことはできない。ここでは newtype Cb のフィールドの
矢印を @ {} と読むので、Console を起こす関数を Cb に入れる wrap が型エラーになる:

  $ cat > launder.kel <<'KEL'
  > let pmap[A, B](xs: Array[A], f: (A) => B @ {}): Array[B] = ???
  > newtype Cb = Cb((Int32) => Int32)
  > let wrap(f: (Int32) => Int32 @ Console): Cb = Cb(f)
  > let unwrap(c: Cb): (Int32) => Int32 @ {} = c match { case Cb(f) => f }
  > let go(c: Cb): Int32 = run h {
  >   let a = MutableArray.freeze(MutableArray.new(3, 7))
  >   let b = pmap(a, unwrap(c))
  >   Array.get(b, 0)
  > }
  > echoln(show(go(wrap(fn(x) => { echo("side!"); x + 1 }))))
  > KEL
  $ diktor --type-check launder.kel
  pmap : (Array[A], (A) => B @ {}) => Array[B]
  ! launder.kel:3:47: 型エラー: ラベル Console がありません(行は閉じています)(コンストラクタ Cb のフィールドの行です。newtype のフィールドの矢印は書いたとおりに読み、@ の省略は @ {} — 純粋 — です。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

行を伝えるには、sample.kel §9 の Callback[E] のように行変数を型パラメータに取る。E のカインドは、束縛子に E: EffectRow と書いて決める:

  $ cat > spec9.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > let make[E](f: () => Unit @ E): Callback[E] = Callback(f)
  > let fire[E](c: Callback[E]): Unit @ E = c match { case Callback(f) => f() }
  > fire(make(fn() => echo("fired\n")))
  > KEL
  $ diktor --type-check spec9.kel
  make : (() => {} @ R1) => Callback[R1]
  fire : (Callback[R1]) => {} @ R1
  _ : {}
  $ diktor spec9.kel
  fired

@ を省略した値束縛の行は本体から推論し、そのまま束縛の型になる(sample.kel §9。下の sumgen と rec2 も同じである)。
@ {} と明示したときも、閉じたまま束縛の型になり、呼び出すときに行の末尾を開く:

  $ cat > val2.kel <<'KEL'
  > let k: (Int32) => Int32 = fn(x) => x
  > let use(): Int32 @ Console = k(1)
  > KEL
  $ diktor --type-check val2.kel
  k : (Int32) => Int32
  use : () => Int32 @ {Console}

  $ cat > val1.kel <<'KEL'
  > let k: (Int32) => Int32 @ {} = fn(x) => x
  > let use(): Int32 @ Console = k(1)
  > KEL
  $ diktor --type-check val1.kel
  k : (Int32) => Int32 @ {}
  use : () => Int32 @ {Console}

@ を省略した sum の行は、本体から推論した行変数のままなので、(Array[Int32]) => Int32 と表示される。
@ {} と書いた sum2 は (Array[Int32]) => Int32 @ {} と表示される。sum2 は呼び出すときに行の末尾を
開くので、どちらも Console を含む行の本体から呼び出せる(LangSpec §13.2):

  $ cat > sumgen.kel <<'KEL'
  > let sum(xs: Array[Int32]): Int32 = run h {
  >   let acc = Ref.new(0)
  >   Array.each(xs, fn(x) => Ref.set(acc, Ref.get(acc) + x))
  >   Ref.get(acc)
  > }
  > let effectful(xs: Array[Int32]): Int32 @ {Console} = { echoln("go"); sum(xs) }
  > let pure_ok(xs: Array[Int32]): Int32 @ {} = sum(xs)
  > KEL
  $ diktor --type-check sumgen.kel
  sum : (Array[Int32]) => Int32
  effectful : (Array[Int32]) => Int32 @ {Console}
  pure_ok : (Array[Int32]) => Int32 @ {}

  $ cat > sumclosed.kel <<'KEL'
  > let sum2(xs: Array[Int32]): Int32 @ {} = 1
  > let effectful(xs: Array[Int32]): Int32 @ {Console} = { echoln("go"); sum2(xs) }
  > KEL
  $ diktor --type-check sumclosed.kel
  sum2 : (Array[Int32]) => Int32 @ {}
  effectful : (Array[Int32]) => Int32 @ {Console}

型注釈の先頭が型エイリアスである値束縛では、展開して現れる矢印を入れ子の矢印として読む。そのため、
@ を省略すれば @ {} になり、@ {} と書いた場合も閉じたまま束縛の型になる。閉じた行は呼び出すときに行の末尾を
開くので、エフェクトのある文脈からも呼び出せる。値は宣言より前では使えない(LangSpec §6.4)ので、
k を使う束縛を先に書いた alval2 は型エラーになる:

  $ cat > alval.kel <<'KEL'
  > type F = (Int32) => Int32
  > let k: F = fn(x) => x
  > let user(): Int32 @ Console = k(1)
  > KEL
  $ diktor --type-check alval.kel
  k : (Int32) => Int32 @ {}
  user : () => Int32 @ {Console}
  $ cat > alval2.kel <<'KEL'
  > type F = (Int32) => Int32
  > let user(): Int32 @ Console = k(1)
  > let k: F = fn(x) => x
  > KEL
  $ diktor --type-check alval2.kel
  ! alval2.kel:2:31: 型エラー: 未束縛の変数: k(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  [1]
  $ cat > alval3.kel <<'KEL'
  > type F = (Int32) => Int32
  > let k: F = fn(x) => x
  > let pure_use(): Int32 @ {} = k(1)
  > KEL
  $ diktor --type-check alval3.kel
  k : (Int32) => Int32 @ {}
  pure_use : () => Int32 @ {}
  $ cat > alval4.kel <<'KEL'
  > type G = (Int32) => Int32 @ {}
  > let k: G = fn(x) => x
  > let user(): Int32 @ Console = k(1)
  > KEL
  $ diktor --type-check alval4.kel
  k : (Int32) => Int32 @ {}
  user : () => Int32 @ {Console}

型クラスのメソッドの型注釈も、同じ規則で読む。先頭が型エイリアスなら、展開して現れる矢印は
入れ子の矢印なので、書いた行は閉じたまま残る。閉じた行は呼び出すときに行の末尾を開くので、
エイリアスで書いたメソッドも、その行のラベルを含む文脈から呼び出せる。下の 2 つの入力は、
メソッドの型をエイリアス F[T] で書くか矢印で直接書くかだけが違う。
インスタンスの本体と use の定義は同じで、結果も同じになる:

  $ cat > clsalias3.kel <<'KEL'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > effect Log = { log: (String) => Unit }
  > newtype Box = Box(Int32)
  > type F[A] = (A) => Int32 @ Print
  > type class Sz[T] { val size: F[T] }
  > type instance Sz[Box] { let size(b) = b match { case Box(x) => { perform print("e"); x } } }
  > let use(b: Box): Int32 @ {Print, Log} = { perform log("l"); size(b) }
  > KEL
  $ diktor --type-check --no-prelude clsalias3.kel
  use : (Box) => Int32 @ {Print, Log}

メソッドの型を矢印で直接書いても、同じ use が型検査に通る:

  $ cat > clslit.kel <<'KEL'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > effect Log = { log: (String) => Unit }
  > newtype Box = Box(Int32)
  > type class Sz[T] { val size: (T) => Int32 @ Print }
  > type instance Sz[Box] { let size(b) = b match { case Box(x) => { perform print("e"); x } } }
  > let use(b: Box): Int32 @ {Print, Log} = { perform log("l"); size(b) }
  > KEL
  $ diktor --type-check --no-prelude clslit.kel
  use : (Box) => Int32 @ {Print, Log}

エイリアスで書いたメソッドを、@ を省略した関数から呼び出すと、その関数の行は本体から推論される
(推論した行は {Print extends R1} と表示される):

  $ cat > clsalias3ok.kel <<'KEL'
  > type Unit = {}
  > effect Print = { print: (String) => Unit }
  > newtype Box = Box(Int32)
  > type F[A] = (A) => Int32 @ Print
  > type class Sz[T] { val size: F[T] }
  > type instance Sz[Box] { let size(b) = b match { case Box(x) => { perform print("e"); x } } }
  > let use(b: Box): Int32 = size(b)
  > KEL
  $ diktor --type-check --no-prelude clsalias3ok.kel
  use : (Box) => Int32 @ {Print extends R1}

let rec も同じで、@ を省略した束縛では、推論した行がそのまま束縛の型になる:

  $ cat > rec2.kel <<'KEL'
  > let rec loop(f: (Int32) => Int32, n: Int32): Int32 = n match { case 0 => 0 case m => loop(f, m - 1) + f(m) }
  > let r(): Int32 @ Console = loop(fn(x) => x, 3)
  > KEL
  $ diktor --type-check rec2.kel
  loop : ((Int32) => Int32 @ {}, Int32) => Int32
  r : () => Int32 @ {Console}

値束縛の型注釈の先頭に書いた矢印も、束縛の最も外側の矢印として読む(sample.kel §9)。ラベル付きの行を書くと、
その行は本体が起こせるエフェクトの上限になり、閉じたまま束縛の型になる。呼び出すときに行の末尾を開くので、
関数束縛と同じく、そのラベルを含む文脈から呼び出せる:

  $ cat > valopen.kel <<'KEL'
  > let k: (Int32) => Int32 @ Console = fn(x) => { echoln("v"); x }
  > let use(): Int32 @ {Console, Print} = { println("p"); k(1) }
  > with_stdout(fn() => use())
  > KEL
  $ diktor --type-check valopen.kel
  k : (Int32) => Int32 @ {Console}
  use : () => Int32 @ {Console, Print}
  _ : Int32
  $ diktor valopen.kel
  p
  v

行の末尾を開いても行のラベルが消えるわけではないので、@ {} の文脈からは呼び出せない:

  $ cat > valopen2.kel <<'KEL'
  > let k: (Int32) => Int32 @ Console = fn(x) => { echo("v"); x }
  > let pure_use(): Int32 @ {} = k(1)
  > KEL
  $ diktor --type-check valopen2.kel
  k : (Int32) => Int32 @ {Console}
  ! valopen2.kel:2:30: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

型を注釈した値束縛も、宣言より前では使えない。k の宣言を user の前に置けば型検査に通り、
k の型は上の valopen と同じになる:

  $ cat > valfwd.kel <<'KEL'
  > let user(): Int32 @ {Console, Print} = { println("p"); k(1) }
  > let k: (Int32) => Int32 @ Console = fn(x) => { echoln("v"); x }
  > KEL
  $ diktor --type-check valfwd.kel
  ! valfwd.kel:1:56: 型エラー: 未束縛の変数: k(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  [1]
  $ sed -n '2p' valfwd.kel > valfwd2.kel; sed -n '1p' valfwd.kel >> valfwd2.kel
  $ diktor --type-check valfwd2.kel
  k : (Int32) => Int32 @ {Console}
  user : () => Int32 @ {Console, Print}

本体の行が閉じた行に決まっていても、型注釈の先頭の矢印に書いた閉じた行と一致すれば、型検査に通る。
下の valclosed と valclosedfn は、値束縛で書くか関数束縛で書くかだけが違う。valclosedok のように型注釈を
エイリアスで書いても、書いた閉じた行がそのまま束縛の型になり、矢印を直接書いたときと同じ表示になる:

  $ cat > valclosed.kel <<'KEL'
  > type F = (Int32) => Int32 @ Console
  > let g: F = fn(x) => { echo("v"); x }
  > let k: (Int32) => Int32 @ Console = g
  > KEL
  $ diktor --type-check valclosed.kel
  g : (Int32) => Int32 @ {Console}
  k : (Int32) => Int32 @ {Console}
  $ cat > valclosedfn.kel <<'KEL'
  > type F = (Int32) => Int32 @ Console
  > let g: F = fn(x) => { echo("v"); x }
  > let kf(x: Int32): Int32 @ Console = g(x)
  > KEL
  $ diktor --type-check valclosedfn.kel
  g : (Int32) => Int32 @ {Console}
  kf : (Int32) => Int32 @ {Console}
  $ cat > valclosedok.kel <<'KEL'
  > type F = (Int32) => Int32 @ Console
  > let g: F = fn(x) => { echo("v"); x }
  > let k: F = g
  > KEL
  $ diktor --type-check valclosedok.kel
  g : (Int32) => Int32 @ {Console}
  k : (Int32) => Int32 @ {Console}

pub の値束縛も最も外側の @ を省略でき、省略した @ は @ {} と読む。閉じた行は呼び出すときに行の末尾を開くので、
Console の文脈から呼び出せる:

  $ cat > pubval.kel <<'KEL'
  > module M {
  >   pub let k: (Int32) => Int32 = fn(x) => x
  > }
  > let use(): Int32 @ Console = { echo("p"); M.k(1) }
  > KEL
  $ diktor --type-check pubval.kel
  M.k : (Int32) => Int32 @ {}
  use : () => Int32 @ {Console}

pub の値束縛も、修飾名でも、宣言より前では使えない。module M の宣言より前で M.k を呼び出すと、
型エラーになる:

  $ cat > pubvalfwd.kel <<'KEL'
  > let use(): Int32 @ Console = { echo("p"); M.k(1) }
  > module M {
  >   pub let k: (Int32) => Int32 = fn(x) => x
  > }
  > KEL
  $ diktor --type-check pubvalfwd.kel
  ! pubvalfwd.kel:1:43: 型エラー: 未束縛の変数: M.k(後ろで宣言しています。宣言をここより前に移してください)
  [1]

@ を省略したときに純粋でなければならないのは、型注釈の先頭の矢印に対応する本体、つまり fn の本体である。
本体がエフェクトを起こすと、pub の規則を明記した型エラーになる:

  $ cat > pubvalerr.kel <<'KEL'
  > module M {
  >   pub let k: (Int32) => Int32 = fn(x) => { echo("no"); x }
  > }
  > KEL
  $ diktor --type-check pubvalerr.kel
  ! pubvalerr.kel:2:11: 型エラー: pub な宣言はエフェクトを起こせません(@ を明示するか pub を外してください。元の報告: ラベル Console がありません(行は閉じています))
  [1]

初期化式そのものは、束縛の外側の行で評価する。そのため、初期化式が fn の外で起こすエフェクトは、
この検査の対象にならない。下の M.g は純粋な型で公開されるが、宣言を評価するときに
1 度だけ init を出力する:

  $ cat > pubvalinit.kel <<'KEL'
  > module M {
  >   pub let g: () => Int32 = { echoln("init"); fn() => 1 }
  > }
  > let use(): Int32 @ Console = M.g()
  > with_stdout(fn() => use())
  > KEL
  $ diktor --type-check pubvalinit.kel
  M.g : () => Int32 @ {}
  use : () => Int32 @ {Console}
  _ : Int32
  $ diktor pubvalinit.kel
  init

省略できるのは型注釈の先頭の矢印の @ だけで、入れ子の矢印には pub の規則のとおり @ が必要である:

  $ cat > pubvalnest.kel <<'KEL'
  > module M {
  >   pub let k: (Int32) => (Int32) => Int32 = fn(x) => fn(y) => x
  > }
  > KEL
  $ diktor --type-check pubvalnest.kel
  ! pubvalnest.kel:2:11: 型エラー: pub な宣言には完全な型注釈が必要です(注釈の中の矢印に @ がありません)
  [1]

let rec の値束縛も、型注釈の先頭の矢印を最も外側の矢印として読む。pub の値束縛で先頭の @ を省略すると、let と同じく
@ {} と読み、本体が純粋なら受理する(第11章 §11.29):

  $ cat > recval.kel <<'KEL'
  > let rec k: (Int32) => Int32 @ Console = fn(n) => n match { case 0 => 0 case m => { echo("."); k(m - 1) } }
  > let use(): Int32 @ {Console, Print} = { println("p"); k(3) }
  > KEL
  $ diktor --type-check recval.kel
  k : (Int32) => Int32 @ {Console}
  use : () => Int32 @ {Console, Print}

  $ cat > pubrecval.kel <<'KEL'
  > module M {
  >   pub let rec k: (Int32) => Int32 = fn(n) => n match { case 0 => 0 case m => k(m - 1) }
  > }
  > KEL
  $ diktor --type-check pubrecval.kel
  M.k : (Int32) => Int32 @ {}

再帰群(let rec … and …)では、型注釈から作ったスコーレム定数のうち、再帰群のほかの束縛の型に現れるものを、
束縛ごとではなく再帰群の終わりに解放する(第11章 §11.29)。そのため、型注釈のある先頭の値束縛が
後ろの束縛を呼び出す形が型検査に通る。
再帰群の 2 つの束縛はどちらも、閉じた行 {Console} が束縛の型になる(f は型注釈の行、g は推論した行である)。
どちらも呼び出すときに行の末尾を開くので、Print を追加した文脈から呼び出せる:

  $ cat > recand.kel <<'KEL'
  > let rec f: (Int32) => Int32 @ Console = fn(x) => g(x)
  > and g: (Int32) => Int32 = fn(x) => { echoln("g"); x }
  > let use(): Int32 @ {Console, Print} = { println("p"); f(1) + g(2) }
  > with_stdout(fn() => use())
  > KEL
  $ diktor --type-check recand.kel
  f : (Int32) => Int32 @ {Console}
  g : (Int32) => Int32 @ {Console}
  use : () => Int32 @ {Console, Print}
  _ : Int32
  $ diktor recand.kel
  p
  g
  g

同じ形を関数束縛で書いても型検査に通る。スコーレム定数の解放を再帰群の終わりまで遅らせる規則は、
関数束縛にも同じように適用される:

  $ cat > recandfn.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = { echoln("a"); b(n) }
  > and b(n: Int32): Int32 = n
  > let use(): Int32 @ {Console, Print} = { println("p"); a(1) + b(2) }
  > KEL
  $ diktor --type-check recandfn.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console}
  use : () => Int32 @ {Console, Print}

解放を遅らせる対象は、行のスコーレム定数だけではない。型パラメータのスコーレム定数が再帰群のほかの束縛の型に
現れる形も、同じ規則で型検査に通る:

  $ cat > recandtp.kel <<'KEL'
  > let rec f[A](x: A): A = g(x)
  > and g(y) = y
  > KEL
  $ diktor --type-check recandtp.kel
  f : (A) => A
  g : (A) => A

再帰群のほかの束縛の型に現れないスコーレム定数は、束縛ごとに解放する(第11章 §11.29)。型注釈のある
前の束縛を、後ろの束縛が多相に使う形がこの場合である。recandpoly の f は A のまま一般化されるので、再帰群の後で
String にも使える。recandeff の b は、a より広い行を型注釈に書ける:

  $ cat > recandpoly.kel <<'KEL'
  > let rec f[A](x: A): A = x
  > and g(n: Int32): Int32 = f(n)
  > let s: String = f("s")
  > KEL
  $ diktor --type-check recandpoly.kel
  f : (A) => A
  g : (Int32) => Int32
  s : String
  $ cat > recandeff.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = { echo("a"); n }
  > and b(n: Int32): Int32 @ {Console, Print} = a(n)
  > KEL
  $ diktor --type-check recandeff.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console, Print}

再帰群の 2 つ以上の束縛が、最も外側の矢印に同じ閉じた行を書いていれば、互いを呼び出せる。値束縛でも
関数束縛でも同じである:

  $ cat > recandboth.kel <<'KEL'
  > let rec f: (Int32) => Int32 @ Console = fn(x) => g(x)
  > and g: (Int32) => Int32 @ Console = fn(x) => f(x)
  > KEL
  $ diktor --type-check recandboth.kel
  f : (Int32) => Int32 @ {Console}
  g : (Int32) => Int32 @ {Console}
  $ cat > recandbothfn.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = b(n)
  > and b(n: Int32): Int32 @ Console = a(n)
  > KEL
  $ diktor --type-check recandbothfn.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console}

前の束縛が後ろの束縛を呼び出すときは、再帰群の中の単相の変数を参照する。後ろの束縛の型注釈の行は、再帰群のどの本体
よりも前に環境に置いてある。閉じた行は呼び出すときに行の末尾を開くので、行が違っていても、そのラベルが
呼び出し元の行に含まれていれば、束縛を書いた順序によらず型検査に通る。後ろの束縛が前の束縛を呼び出すときも
同じである(上の recandeff もこの形である):

  $ cat > recandfwd.kel <<'KEL'
  > let rec a: (Int32) => Int32 @ Console = fn(n) => b(n)
  > and b: (Int32) => Int32 @ Console = fn(n) => { echo("b"); n }
  > KEL
  $ diktor --type-check recandfwd.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console}
  $ cat > recandfwdfn.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = b(n)
  > and b(n: Int32): Int32 @ Console = { echo("b"); n }
  > KEL
  $ diktor --type-check recandfwdfn.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console}
  $ cat > recandfwddiff.kel <<'KEL'
  > let rec b(n: Int32): Int32 @ {Console, Print} = a(n)
  > and a(n: Int32): Int32 @ Console = { echo("a "); n }
  > KEL
  $ diktor --type-check recandfwddiff.kel
  b : (Int32) => Int32 @ {Console, Print}
  a : (Int32) => Int32 @ {Console}
  $ cat > recandback.kel <<'KEL'
  > let rec a: (Int32) => Int32 @ Console = fn(n) => { echo("a"); n }
  > and b: (Int32) => Int32 @ Console = fn(n) => a(n)
  > KEL
  $ diktor --type-check recandback.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console}

ここからは、使用時に行を開く規則(LangSpec §13.2)をテストする。閉じた行を持つ関数は、呼び出すとき、名前で参照する
とき、関数型を要求する位置に置くときに、行の末尾を開く。関数型を要求する位置とは、型注釈が関数型である値束縛の初期化式、
返り値の型注釈が関数型である関数束縛の本体、仮引数の型が関数型である実引数である。
そのため、関数の行のラベルが、要求する側の行に含まれていれば型検査に通る。以下のテストは、この規則で型検査に通る形と
通らない形を固定する。

最初は呼び出しである。@ {} の仮引数、newtype のフィールドから取り出した関数、構文上の値で
ない初期化式で束縛した関数、高階関数の引数が返した関数を、より広い行の文脈から呼び出せる:

  $ cat > usecallparam.kel <<'KEL'
  > let twice(f: () => Unit): Unit @ Console = { f(); f(); echoln("x") }
  > twice(fn() => ())
  > KEL
  $ diktor --type-check usecallparam.kel
  twice : (() => {} @ {}) => {} @ {Console}
  _ : {}
  $ cat > usecallfield.kel <<'KEL'
  > newtype Cb = Cb(go: () => Unit @ Print)
  > let use(c: Cb): Unit @ {Print, Console} = c match { case Cb(go = r) => { r(); echoln("done") } }
  > KEL
  $ diktor --type-check usecallfield.kel
  use : (Cb) => {} @ {Print, Console}
  $ cat > usecallnonval.kel <<'KEL'
  > let mk(): (Int32) => Int32 = fn(x) => x + 1
  > let k = mk()
  > let use(): Int32 @ Console = k(1)
  > KEL
  $ diktor --type-check usecallnonval.kel
  mk : () => (Int32) => Int32 @ {}
  k : (Int32) => Int32 @ {}
  use : () => Int32 @ {Console}
  $ cat > usecallnested.kel <<'KEL'
  > let a(): Unit @ {} = ()
  > let app[E](mk: () => () => Unit @ E): Unit @ E = { let g = mk(); g() }
  > let use(): Unit @ Console = app(fn() => a)
  > KEL
  $ diktor --type-check usecallnested.kel
  a : () => {} @ {}
  app : (() => (() => {} @ R1) @ {}) => {} @ R1
  use : () => {} @ {Console}

行の末尾を開いても、ラベルが消えるわけではない。@ {} の仮引数にエフェクトのある無名関数を
渡す形、@ {} の本体から @ Console のローカル関数を呼び出す形、@ {} の本体から extern "C" の
関数(@ Blocking)を呼び出す形は、型エラーになる:

  $ cat > userejparam.kel <<'KEL'
  > let twice(f: () => Unit): Unit @ Console = { f(); f(); echoln("x") }
  > twice(fn() => echoln("y"))
  > KEL
  $ diktor --type-check userejparam.kel
  twice : (() => {} @ {}) => {} @ {Console}
  ! userejparam.kel:2:15: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]
  $ cat > userejcall.kel <<'KEL'
  > let bad(): Unit @ {} = {
  >   let g: () => Unit @ Console = fn() => echoln("x")
  >   g()
  > }
  > KEL
  $ diktor --type-check userejcall.kel
  ! userejcall.kel:3:3: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]
  $ cat > userejblock.kel <<'KEL'
  > extern "C" let sqrt(x: Float64): Float64
  > let p(): Float64 @ {} = sqrt(4.0)
  > KEL
  $ diktor --type-check userejblock.kel
  sqrt : (Float64) => Float64 @ {Blocking}
  ! userejblock.kel:2:25: 型エラー: ラベル Blocking がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

閉じた行を持つ関数を名前で渡すと、受け取る側の行に合わせて行の末尾を開く。@ Print の仮引数に
@ {} の関数を渡す形、同じ行変数 E を持つ 2 つの仮引数に行の違う関数を渡す形、返り値の型の
行変数の位置に @ {} の関数を返す形、行変数を持つ高階関数に組み込みのメソッド show を
渡す形、pub で @ を省略した関数(@ {})を渡す形が、型検査に通る:

  $ cat > passpure.kel <<'KEL'
  > let pure_fn(): Unit @ {} = ()
  > let call_p(f: () => Unit @ Print): Unit @ Print = f()
  > let t(): Unit @ Print = call_p(pure_fn)
  > KEL
  $ diktor --type-check passpure.kel
  pure_fn : () => {} @ {}
  call_p : (() => {} @ {Print}) => {} @ {Print}
  t : () => {} @ {Print}
  $ cat > passtwice.kel <<'KEL'
  > let twice2[E](f: () => Unit @ E, g: () => Unit @ E): Unit @ E = { f(); g() }
  > let pure_fn(): Unit @ {} = ()
  > let printer(): Unit @ Console = echoln("p")
  > let t(): Unit @ Console = twice2(pure_fn, printer)
  > KEL
  $ diktor --type-check passtwice.kel
  twice2 : (() => {} @ R1, () => {} @ R1) => {} @ R1
  pure_fn : () => {} @ {}
  printer : () => {} @ {Console}
  t : () => {} @ {Console}
  $ cat > passret.kel <<'KEL'
  > let pure_fn(): Unit @ {} = ()
  > let mk[E](): () => Unit @ E = pure_fn
  > KEL
  $ diktor --type-check passret.kel
  pure_fn : () => {} @ {}
  mk : () => () => {}
  $ cat > passmethod.kel <<'KEL'
  > let rec map_l[A, B, E](xs: List[A], f: (A) => B @ E): List[B] @ E = xs match {
  >   case Nil => Nil
  >   case Cons(x, t) => Cons(f(x), map_l(t, f))
  > }
  > let t(): Unit @ Console = {
  >   let ys = map_l(Cons(1, Nil), show)
  >   echoln("x")
  > }
  > KEL
  $ diktor --type-check passmethod.kel
  map_l : (List[A], (A) => B @ R1) => List[B] @ R1
  t : () => {} @ {Console}
  $ cat > passpub.kel <<'KEL'
  > pub let inc(x: Int32): Int32 = x + 1
  > let t(xs: Array[Int32]): Unit @ Console = run h {
  >   Array.each(xs, fn(x) => echoln(show(inc(x))))
  > }
  > let rec map_l[A, B, E](xs: List[A], f: (A) => B @ E): List[B] @ E = xs match {
  >   case Nil => Nil
  >   case Cons(x, tl) => Cons(f(x), map_l(tl, f))
  > }
  > let u(): List[Int32] @ Console = map_l(Cons(1, Nil), inc)
  > KEL
  $ diktor --type-check passpub.kel
  inc : (Int32) => Int32 @ {}
  t : (Array[Int32]) => {} @ {Console}
  map_l : (List[A], (A) => B @ R1) => List[B] @ R1
  u : () => List[Int32] @ {Console}

ユーザが宣言した型クラスのメソッドも、先頭の矢印で省略した @ は @ {} と読む。高階関数に
渡しても、Console の文脈から直接呼び出しても、型検査に通る:

  $ cat > passumeth.kel <<'KEL'
  > newtype Box = Box(Int32)
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Box] { let sz(b) = b match { case Box(x) => x } }
  > let app[A, B, E](f: (A) => B @ E, x: A): B @ E = f(x)
  > let use(b: Box): Int32 @ Console = { echo("x"); app(sz, b) + sz(b) }
  > KEL
  $ diktor --type-check passumeth.kel
  app : ((A) => B @ R1, A) => B @ R1
  use : (Box) => Int32 @ {Console}

名前で参照した関数は、関数型を要求しない位置に置いても行の末尾を開く。@ {} の関数を名前で
レコードのフィールド、タプルの要素、match の節(返り値の型注釈がある形とない形)、
コンストラクタの引数、perform と resume の引数に置いても、@ Console の関数と同じ型に
できる:

  $ cat > noheadrecord.kel <<'KEL'
  > let a(): Int32 @ {} = 1
  > let use(): Int32 @ Console = {
  >   let r: {go: () => Int32 @ Console} = {go = a}
  >   r.go()
  > }
  > KEL
  $ diktor --type-check noheadrecord.kel
  a : () => Int32 @ {}
  use : () => Int32 @ {Console}
  $ cat > noheadtuple.kel <<'KEL'
  > let a(): Int32 @ {} = 1
  > let b(): Int32 @ Console = 2
  > let use(): Int32 @ Console = {
  >   let p = (a, b)
  >   let q: (() => Int32 @ Console, Int32) = (a, 1)
  >   0
  > }
  > KEL
  $ diktor --type-check noheadtuple.kel
  a : () => Int32 @ {}
  b : () => Int32 @ {Console}
  use : () => Int32 @ {Console}
  $ cat > noheadmatch.kel <<'KEL'
  > let a(): Int32 @ {} = 1
  > let b(): Int32 @ Console = 2
  > let pick(c: Boolean): () => Int32 @ Console = c match { case true => a case false => b }
  > KEL
  $ diktor --type-check noheadmatch.kel
  a : () => Int32 @ {}
  b : () => Int32 @ {Console}
  pick : (Boolean) => () => Int32 @ {Console}
  $ cat > noheadmatchunann.kel <<'KEL'
  > let a(): Int32 @ {} = 1
  > let b(): Int32 @ Console = 2
  > let pick(c: Boolean) = c match { case true => a case false => b }
  > KEL
  $ diktor --type-check noheadmatchunann.kel
  a : () => Int32 @ {}
  b : () => Int32 @ {Console}
  pick : (Boolean) => () => Int32 @ {Console extends R1}
  $ cat > noheadctor.kel <<'KEL'
  > newtype Cb = Cb(go: () => Unit @ Console)
  > let a(): Unit @ {} = ()
  > let mk(): Cb = Cb(a)
  > KEL
  $ diktor --type-check noheadctor.kel
  a : () => {} @ {}
  mk : () => Cb
  $ cat > noheadperform.kel <<'KEL'
  > effect Reg = { reg: (() => Unit @ Console) => Unit }
  > let a(): Unit @ {} = ()
  > let use(): Unit @ Reg = perform reg(a)
  > KEL
  $ diktor --type-check noheadperform.kel
  a : () => {} @ {}
  use : () => {} @ {Reg}
  $ cat > noheadresume.kel <<'KEL'
  > effect Get = { get: () => () => Unit @ Console }
  > let a(): Unit @ {} = ()
  > let use(): Unit @ Console = {
  >   let g = perform get()
  >   g()
  > } handle {
  >   case get() => resume(a)
  > }
  > KEL
  $ diktor --type-check noheadresume.kel
  a : () => {} @ {}
  use : () => {} @ {Console}

名前の参照でない式も、perform の引数では、操作の型の対応する部分が関数型
なら、閉じた行の末尾を開いてから単一化する。呼び出しの結果 mk() を、1 引数の操作と
2 引数の操作に渡す形は受理する:

  $ cat > nnperform.kel <<'KEL'
  > effect Reg = { reg: (() => Unit @ Console) => Unit }
  > effect Reg2 = { reg2: (() => Unit @ Console, Int32) => Unit }
  > let a(): Unit @ {} = ()
  > let mk(): () => Unit @ {} = a
  > let use(): Unit @ Reg = perform reg(mk())
  > let use2(): Unit @ Reg2 = perform reg2(mk(), 1)
  > KEL
  $ diktor --type-check nnperform.kel
  a : () => {} @ {}
  mk : () => () => {} @ {}
  use : () => {} @ {Reg}
  use2 : () => {} @ {Reg2}

perform の引数に直接書いたタプル式の要素と、フィールドの選択 r.go も、同じように
行の末尾を開く:

  $ cat > nnperformtup.kel <<'KEL'
  > effect Reg = { reg: ((() => Unit @ Console, Int32)) => Unit }
  > effect Reg2 = { reg2: (() => Unit @ Console) => Unit }
  > let a(): Unit @ {} = ()
  > let mk(): () => Unit @ {} = a
  > let use(): Unit @ Reg = perform reg((mk(), 1))
  > let use2(r: {go: () => Unit @ {}}): Unit @ Reg2 = perform reg2(r.go)
  > KEL
  $ diktor --type-check nnperformtup.kel
  a : () => {} @ {}
  mk : () => () => {} @ {}
  use : () => {} @ {Reg}
  use2 : ({go: () => {} @ {}}) => {} @ {Reg2}

resume の引数も、操作の返り値の型が関数型なら行の末尾を開く:

  $ cat > nnresume.kel <<'KEL'
  > effect Get = { get: () => () => Unit @ Console }
  > let a(): Unit @ {} = ()
  > let mk(): () => Unit @ {} = a
  > let use(): Unit @ Console = {
  >   let g = perform get()
  >   g()
  > } handle {
  >   case get() => resume(mk())
  > }
  > KEL
  $ diktor --type-check nnresume.kel
  a : () => {} @ {}
  mk : () => () => {} @ {}
  use : () => {} @ {Console}

perform の引数に直接書いた無名関数の本体は、操作の型の矢印の行を有効なエフェクト行として
推論する。reg の引数の型は () => Unit @ File なので、本体は File.write を起こせる。
内側のハンドラがこの操作を受け取って x を出力する。
本体の行が、本体を調べる前に決まっていることは、末尾の lamrowtup などで確かめる:

  $ cat > lamperform.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Reg = { reg: (() => Unit @ File) => Unit }
  > let main(): Unit @ Console = {
  >   perform reg(fn() => perform File.write("x"))
  > } handle {
  >   case reg(f) => {
  >     { f() } handle { case write(s) => { echoln(s); resume() } }
  >     resume()
  >   }
  > }
  > main()
  > KEL
  $ diktor --type-check lamperform.kel
  main : () => {} @ {Console}
  _ : {}
  $ diktor lamperform.kel
  x

resume の引数に直接書いた無名関数の本体も、操作の返り値の型の矢印の行を有効なエフェクト行
として推論する:

  $ cat > lamresume.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Get = { get: () => () => Unit @ File }
  > let use(): Unit @ {File, Console} = {
  >   let g = perform get()
  >   g()
  > } handle {
  >   case get() => resume(fn() => perform File.write("x"))
  > }
  > KEL
  $ diktor --type-check lamresume.kel
  use : () => {} @ {File, Console}

無名関数がタプル式の要素や別の無名関数の本体の中にあっても、操作の型の
対応する部分の矢印の行を有効なエフェクト行として推論する:

  $ cat > lamnest.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Reg = { reg: ((() => Unit @ File, Int32)) => Unit }
  > effect Reg2 = { reg2: (() => () => Unit @ File) => Unit }
  > let use(): Unit @ {Reg, Console} = perform reg((fn() => perform File.write("x"), 1i32))
  > let use2(): Unit @ {Reg2, Console} = perform reg2(fn() => fn() => perform File.write("x"))
  > KEL
  $ diktor --type-check lamnest.kel
  use : () => {} @ {Reg, Console}
  use2 : () => {} @ {Reg2, Console}

修飾しない操作名 write は、File と Console の両方が宣言しているので、無名関数の本体でも
エフェクト行によらず拒否する:

  $ cat > lamambig.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Reg = { reg: (() => Unit @ {File, Console}) => Unit }
  > let use(): Unit @ {Reg} = perform reg(fn() => perform write("x"))
  > KEL
  $ diktor --type-check lamambig.kel
  ! lamambig.kel:3:47: 型エラー: 操作 write は複数のエフェクト(Console, File)に属します。Console.write、File.write のどれかに修飾してください
  [1]

同じファイルの中では、write を書く位置によらず修飾を求める。lamambigq は、perform の
引数の本体が先に perform Console.write を書く形である。lamambigqr は、resume の引数の
本体が先に echoln を呼び出す形である。lamambigqc は、lamambigq と同じ本体を、仮引数の
型が同じ矢印である関数の呼び出しの実引数に書いた形である:

  $ cat > lamambigq.kel <<'KEL'
  > effect File = { read: () => String, write: (String) => Unit }
  > effect Reg = { reg: (() => Unit @ {Console, File}) => Unit }
  > let use(): Unit @ {Reg} = perform reg(fn() => { perform Console.write("a"); perform write("b") })
  > KEL
  $ diktor --type-check lamambigq.kel
  ! lamambigq.kel:3:77: 型エラー: 操作 write は複数のエフェクト(Console, File)に属します。Console.write、File.write のどれかに修飾してください
  [1]
  $ cat > lamambigqr.kel <<'KEL'
  > effect File = { read: () => String, write: (String) => Unit }
  > effect G = { get: () => () => Unit @ {Console, File} }
  > let use(): Unit = { let f = perform get(); () } handle { case get() => resume(fn() => { echoln("a"); perform write("b") }) }
  > KEL
  $ diktor --type-check lamambigqr.kel
  ! lamambigqr.kel:3:102: 型エラー: 操作 write は複数のエフェクト(Console, File)に属します。Console.write、File.write のどれかに修飾してください
  [1]
  $ cat > lamambigqc.kel <<'KEL'
  > effect File = { read: () => String, write: (String) => Unit }
  > let call(g: () => Unit @ {Console, File}): Unit = ()
  > let use(): Unit = call(fn() => { perform Console.write("a"); perform write("b") })
  > KEL
  $ diktor --type-check lamambigqc.kel
  call : (() => {} @ {Console, File}) => {}
  ! lamambigqc.kel:3:62: 型エラー: 操作 write は複数のエフェクト(Console, File)に属します。Console.write、File.write のどれかに修飾してください
  [1]

操作の型の矢印の行が空なら、無名関数の本体はその空の行を有効なエフェクト行として推論する。
そのため、本体で Console の関数を呼び出すと、関数呼び出しの実引数に書いたときと同じ案内の付いた
型エラーになる:

  $ cat > lampure.kel <<'KEL'
  > effect Reg = { reg: (() => Unit @ {}) => Unit }
  > let use(): Unit @ {Reg, Console} = perform reg(fn() => echoln("x"))
  > KEL
  $ diktor --type-check lampure.kel
  ! lampure.kel:2:56: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

@ {} の関数と @ Console の関数を同じリストに入れて順に呼び出す形は、実行結果まで確かめる:

  $ cat > noheadrun.kel <<'KEL'
  > let echoln_never(): Unit @ {} = ()
  > let a(): Unit @ {} = echoln_never()
  > let b(): Unit @ Console = echoln("b")
  > let rec run_all(fs: List[() => Unit @ Console]): Unit @ Console = fs match {
  >   case Nil => ()
  >   case Cons(f, t) => { f(); run_all(t) }
  > }
  > run_all(Cons(a, Cons(b, Cons(a, Nil))))
  > echoln("done")
  > KEL
  $ diktor --type-check noheadrun.kel
  echoln_never : () => {} @ {}
  a : () => {} @ {}
  b : () => {} @ {Console}
  run_all : (List[() => {} @ {Console}]) => {} @ {Console}
  _ : {}
  _ : {}
  $ diktor noheadrun.kel
  b
  done

条件式の 2 つの節でも同じで、行の違う 2 つの関数を名前で置き、その結果を束縛してから呼び出せる:

  $ cat > noheadif.kel <<'KEL'
  > let pure_f(): Unit @ {} = ()
  > let print_f(): Unit @ Console = echoln("p")
  > let run_it(b: Boolean): Unit @ Console = {
  >   let g = if b then pure_f else print_f
  >   g()
  > }
  > run_it(false)
  > KEL
  $ diktor --type-check noheadif.kel
  pure_f : () => {} @ {}
  print_f : () => {} @ {Console}
  run_it : (Boolean) => {} @ {Console}
  _ : {}
  $ diktor noheadif.kel
  p

型が型変数である仮引数に行の違う 2 つの関数を並べて渡す形、Ref に入れた @ {} の関数を
@ Console の関数で置き換える形、返り値のレコード型のフィールドに @ {} の関数を置く
形も、型検査に通る:

  $ cat > noheadpoly.kel <<'KEL'
  > let a(): Int32 @ {} = 1
  > let b(): Int32 @ Console = 2
  > let pick[A](c: Boolean, x: A, y: A): A = c match { case true => x case false => y }
  > let use(): Int32 @ Console = pick(true, a, b)()
  > KEL
  $ diktor --type-check noheadpoly.kel
  a : () => Int32 @ {}
  b : () => Int32 @ {Console}
  pick : (Boolean, A, A) => A
  use : () => Int32 @ {Console}
  $ cat > noheadref.kel <<'KEL'
  > let a(): Unit @ {} = ()
  > let b(): Unit @ Console = echoln("b")
  > let use(): Unit @ Console = run h {
  >   let r = Ref.new(a)
  >   Ref.set(r, b)
  >   Ref.get(r)()
  > }
  > KEL
  $ diktor --type-check noheadref.kel
  a : () => {} @ {}
  b : () => {} @ {Console}
  use : () => {} @ {Console}
  $ cat > noheadret.kel <<'KEL'
  > let a(): Int32 @ {} = 1
  > let mk(): {go: () => Int32 @ Console} = {go = a}
  > KEL
  $ diktor --type-check noheadret.kel
  a : () => Int32 @ {}
  mk : () => {go: () => Int32 @ {Console}}

ユーザが宣言したクラスのメソッドも、名前で参照すると行の末尾を開くので、エフェクトのある無名関数と同じ
リストに入れられる:

  $ cat > noheadmethod.kel <<'KEL'
  > newtype Box = Box(Int32)
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Box] { let sz(b) = b match { case Box(x) => x } }
  > let xs = Cons(sz, Cons(fn(b: Box) => { echo("y"); 1 }, Nil))
  > KEL
  $ diktor --type-check noheadmethod.kel
  xs : List[(Box) => Int32 @ {Console extends R1}]

pub で @ を省略した関数は @ {} と読み、後ろからの参照では閉じた行として扱われる。
下の 2 つは宣言の順序だけが違う。宣言より前で参照する 1 つ目は、型エラーになる:

  $ cat > pubfwdlist.kel <<'KEL'
  > let use(): Int32 @ Console = {
  >   let xs = Cons(a, Cons(fn() => { echoln("x"); 2 }, Nil))
  >   0
  > }
  > pub let a(): Int32 = 1
  > KEL
  $ diktor --type-check pubfwdlist.kel
  ! pubfwdlist.kel:2:17: 型エラー: 未束縛の変数: a(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  [1]
  $ cat > pubbacklist.kel <<'KEL'
  > pub let a(): Int32 = 1
  > let use(): Int32 @ Console = {
  >   let xs = Cons(a, Cons(fn() => { echoln("x"); 2 }, Nil))
  >   0
  > }
  > KEL
  $ diktor --type-check pubbacklist.kel
  a : () => Int32 @ {}
  use : () => Int32 @ {Console}

名前の参照でない式(ここでは呼び出しの結果)は、関数型を要求する位置に置いたときに行の末尾を開く。
実引数に直接書いたレコード式のフィールド、返り値の型注釈が関数型である本体、仮引数の
型が関数型である実引数に mkp() を置くと、型検査に通る:

  $ cat > nonnamearg.kel <<'KEL'
  > let mkp(): () => Int32 = fn() => 1
  > let b(): Int32 @ Console = { echo("b"); 2 }
  > let take(r: {go: () => Int32 @ Console}): Int32 @ Console = r.go()
  > let use(): Int32 @ Console = take({go = mkp()})
  > KEL
  $ diktor --type-check nonnamearg.kel
  mkp : () => () => Int32 @ {}
  b : () => Int32 @ {Console}
  take : ({go: () => Int32 @ {Console}}) => Int32 @ {Console}
  use : () => Int32 @ {Console}
  $ cat > nonnameret.kel <<'KEL'
  > let mkp(): () => Int32 = fn() => 1
  > let b(): Int32 @ Console = { echo("b"); 2 }
  > let f(): () => Int32 @ Console = mkp()
  > let twice(g: () => Int32 @ Console): Int32 @ Console = g() + g()
  > let use(): Int32 @ Console = twice(mkp())
  > KEL
  $ diktor --type-check nonnameret.kel
  mkp : () => () => Int32 @ {}
  b : () => Int32 @ {Console}
  f : () => () => Int32 @ {Console}
  twice : (() => Int32 @ {Console}) => Int32 @ {Console}
  use : () => Int32 @ {Console}

関数型を要求しない位置に置いた、名前の参照でない式は、行の末尾を開かない(LangSpec §13.2 の 1 つ目の
制限)。コンストラクタの引数に mkp() を置くと、@ Console の b と同じ型にできず、
型エラーになる:

  $ cat > nonnamelist.kel <<'KEL'
  > let mkp(): () => Int32 = fn() => 1
  > let b(): Int32 @ Console = { echo("b"); 2 }
  > let xs = Cons(mkp(), Cons(b, Nil))
  > KEL
  $ diktor --type-check nonnamelist.kel
  mkp : () => () => Int32 @ {}
  b : () => Int32 @ {Console}
  ! nonnamelist.kel:3:10: 型エラー: ラベル Console がありません(行は閉じています)
  [1]

無名関数で包めば型検査に通る(1 つ目の制限を避ける書き方)。mkp()() は呼び出しなので行の末尾を開き、
包んだ無名関数の行は本体から推論される:

  $ cat > nonnameeta.kel <<'KEL'
  > let mkp(): () => Int32 = fn() => 1
  > let b(): Int32 @ Console = { echo("b"); 2 }
  > let xs = Cons(fn() => mkp()(), Cons(b, Nil))
  > KEL
  $ diktor --type-check nonnameeta.kel
  mkp : () => () => Int32 @ {}
  b : () => Int32 @ {Console}
  xs : List[() => Int32 @ {Console extends R1}]

再帰群では、最も外側の矢印に書いた行、pub の関数で省略した行(@ {})、値束縛の型注釈を、
再帰群のどの本体よりも前に環境に置く(LangSpec §6.3)。そのため、前の束縛から、行の違う後ろの
束縛を呼び出せる。pub の再帰群、後ろの束縛が型パラメータを持つ形、両方が持つ形、pub で両方が
持つ形、リージョンの型パラメータを持つ形、値束縛の形を固定する:

  $ cat > recfwdpub.kel <<'KEL'
  > pub let rec f(): Unit @ Print = { println("a"); g() }
  > and g(): Unit = ()
  > KEL
  $ diktor --type-check recfwdpub.kel
  f : () => {} @ {Print}
  g : () => {} @ {}
  $ cat > recfwdtp.kel <<'KEL'
  > let rec f(n: Int32): Int32 @ Print = { println("a"); g(n) }
  > and g[A](n: Int32): Int32 @ {} = n
  > KEL
  $ diktor --type-check recfwdtp.kel
  f : (Int32) => Int32 @ {Print}
  g : (Int32) => Int32 @ {}
  $ cat > recfwdtp2.kel <<'KEL'
  > let rec f[A](x: A, n: Int32): Int32 @ Print = { println("a"); g(n) }
  > and g[B](n: Int32): Int32 @ {} = n
  > KEL
  $ diktor --type-check recfwdtp2.kel
  f : (A, Int32) => Int32 @ {Print}
  g : (Int32) => Int32 @ {}
  $ cat > recfwdpubtp.kel <<'KEL'
  > module M {
  >   pub let rec f[A](x: A, n: Int32): Int32 @ Print = { println("a"); g(n) }
  >   and g[B](n: Int32): Int32 = n
  > }
  > KEL
  $ diktor --type-check recfwdpubtp.kel
  M.f : (A, Int32) => Int32 @ {Print}
  M.g : (Int32) => Int32 @ {}
  $ cat > recfwdheap.kel <<'KEL'
  > let rec f[h](r: Ref[h, Int32], n: Int32): Int32 @ {Heap[h], Print} = { println("a"); g(n) }
  > and g[k](n: Int32): Int32 @ {} = n
  > KEL
  $ diktor --type-check recfwdheap.kel
  f : (Ref[h, Int32], Int32) => Int32 @ {Heap[h], Print}
  g : (Int32) => Int32 @ {}
  $ cat > recfwdval.kel <<'KEL'
  > let rec a: (Int32) => Int32 @ {Console, Print} = fn(n) => b(n)
  > and b: (Int32) => Int32 @ Console = fn(n) => { echo("b"); n }
  > KEL
  $ diktor --type-check recfwdval.kel
  a : (Int32) => Int32 @ {Console, Print}
  b : (Int32) => Int32 @ {Console}

行の末尾を開いて一致するのは、閉じた行のラベルが呼び出し元の行に含まれるときだけである。@ Print と @ {} の
束縛が互いを呼び出す形は、型パラメータの有無によらず、@ {} の束縛の本体で型エラーになる:

  $ cat > recrejmutual.kel <<'KEL'
  > let rec f(n: Int32): Unit @ Print = { println("a"); g(n) }
  > and g(n: Int32): Unit @ {} = f(n)
  > KEL
  $ diktor --type-check recrejmutual.kel
  ! recrejmutual.kel:2:30: 型エラー: ラベル Print がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]
  $ cat > recrejmutualtp.kel <<'KEL'
  > let rec f[A](x: A): A @ Print = { println("a"); g(x) }
  > and g[B](y: B): B @ {} = f(y)
  > KEL
  $ diktor --type-check recrejmutualtp.kel
  ! recrejmutualtp.kel:2:26: 型エラー: ラベル Print がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

完全なシグネチャ(各引数と返り値の型と、最も外側の行を注釈した束縛。LangSpec §6.3)を持つ束縛は、
再帰群の中からも、群の外からと同じ一般化した型で参照する(§6.3)。そのため、前の束縛が、自分の型パラメータの
型の値を、後ろの束縛の型パラメータの位置に渡す形は、束縛を書いた順序によらず型検査に通る(recrejtpflow と
rectpflowrev)。後ろの束縛が完全なシグネチャを持たないとき(recrejtpflowinc。g の最も外側の @ を省く)は、
前の束縛からの参照が単相なので、型エラーになる:

  $ cat > recrejtpflow.kel <<'KEL'
  > let rec f[A](x: A): Unit @ Print = { println("f"); g(x) }
  > and g[A](x: A): Unit @ {} = ()
  > with_stdout(fn() => f(1))
  > KEL
  $ diktor --type-check recrejtpflow.kel
  f : (A) => {} @ {Print}
  g : (A) => {} @ {}
  _ : {}
  $ cat > recrejtpflowinc.kel <<'KEL'
  > let rec f[A](x: A): Unit @ Print = { println("f"); g(x) }
  > and g[A](x: A): Unit = ()
  > with_stdout(fn() => f(1))
  > KEL
  $ diktor --type-check recrejtpflowinc.kel
  ! recrejtpflowinc.kel:2:5: 型エラー: スコープ付きの型が一致しません: ς1 と ς2(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。f の型パラメータ A が g の型に現れるようになっています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3)
  [1]
  $ cat > rectpflowrev.kel <<'KEL'
  > let rec g[A](x: A): Unit @ {} = ()
  > and f[A](x: A): Unit @ Print = { println("f"); g(x) }
  > with_stdout(fn() => f(1))
  > KEL
  $ diktor --type-check rectpflowrev.kel
  g : (A) => {} @ {}
  f : (A) => {} @ {Print}
  _ : {}

行変数も型パラメータなので、同じ規則に従う。recrowfwd と recrowclosed は、最も外側の行に行変数を
書いた後ろの束縛 b を、行を注釈した前の束縛 a の本体で呼び出す形である。b は完全なシグネチャを持つので、
呼び出しのたびに b の行変数が具体化され、型検査に通る(a の行は、recrowfwd では自分の行変数 E を含み、
recrowclosed では閉じている)。recrowrev は recrowfwd を逆の順に書いた形である。recrowmutual と
recrowmutualrev は、最も外側の行に行変数を書いた 2 つの束縛が本体で互いを呼び出す形を、2 通りの順序で
書いたものである。どれも型検査に通る:

  $ cat > recrowfwd.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = b(n)
  > and b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > KEL
  $ diktor --type-check recrowfwd.kel
  a : (Int32) => Int32 @ {Console extends R1}
  b : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowclosed.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = b(n)
  > and b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > KEL
  $ diktor --type-check recrowclosed.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowrev.kel <<'KEL'
  > let rec b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > and a[E](n: Int32): Int32 @ {Console extends E} = b(n)
  > KEL
  $ diktor --type-check recrowrev.kel
  b : (Int32) => Int32 @ {Console extends R1}
  a : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowmutual.kel <<'KEL'
  > let rec b[F](n: Int32): Int32 @ {Console extends F} = n match { case 0 => 0 case m => a(m - 1) }
  > and a[E](n: Int32): Int32 @ {Console extends E} = b(n)
  > KEL
  $ diktor --type-check recrowmutual.kel
  b : (Int32) => Int32 @ {Console extends R1}
  a : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowmutualrev.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = b(n)
  > and b[F](n: Int32): Int32 @ {Console extends F} = n match { case 0 => 0 case m => a(m - 1) }
  > KEL
  $ diktor --type-check recrowmutualrev.kel
  a : (Int32) => Int32 @ {Console extends R1}
  b : (Int32) => Int32 @ {Console extends R1}

recrowclosedmut は、行変数を取る a を前に、閉じた行の b を後ろに書いて互いを呼び出す形で、
recrowclosedmutrev は同じ 2 つの束縛を逆の順に書いた形である。どちらも型検査に通る。
recrowone と recrowonerev は、行変数を取る a と、行を注釈しない b が互いを呼び出す形を、2 通りの順序で
書いたもので、どちらも型検査に通る。b は完全なシグネチャを持たないので、a から b への参照は単相で、
a の行変数が b の推論した型に現れる。recrowoneprint は、recrowone の b の本体が、a の行にない Print を
起こす形で、型エラーになる。b の型に現れる a の行変数に、Print を追加できないからである。
recrowonews は、b が with_stdout の中で a を呼び出す形である。b から a への参照は、a の完全なシグネチャを
具体化するので、with_stdout の中の呼び出しの行は a の行変数とつながらず、型検査に通る。
a が b を呼び出さない recrowonewsnocall も型検査に通る:

  $ cat > recrowclosedmut.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = n match { case 0 => 0 case m => b(m - 1) }
  > and b(n: Int32): Int32 @ Console = { echo("b"); a(n) }
  > KEL
  $ diktor --type-check recrowclosedmut.kel
  a : (Int32) => Int32 @ {Console extends R1}
  b : (Int32) => Int32 @ {Console}
  $ cat > recrowclosedmutrev.kel <<'KEL'
  > let rec b(n: Int32): Int32 @ Console = { echo("b"); a(n) }
  > and a[E](n: Int32): Int32 @ {Console extends E} = n match { case 0 => 0 case m => b(m - 1) }
  > KEL
  $ diktor --type-check recrowclosedmutrev.kel
  b : (Int32) => Int32 @ {Console}
  a : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowone.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = n match { case 0 => 0 case m => b(m - 1) }
  > and b(n: Int32) = { echo("b"); a(n) }
  > let use(): Int32 @ {Console, Print} = { println("p"); a(1) + b(2) }
  > KEL
  $ diktor --type-check recrowone.kel
  a : (Int32) => Int32 @ {Console extends R1}
  b : (Int32) => Int32 @ {Console extends R1}
  use : () => Int32 @ {Console, Print}
  $ cat > recrowonerev.kel <<'KEL'
  > let rec b(n: Int32) = { echo("b"); a(n) }
  > and a[E](n: Int32): Int32 @ {Console extends E} = n match { case 0 => 0 case m => b(m - 1) }
  > let use(): Int32 @ {Console, Print} = { println("p"); a(1) + b(2) }
  > KEL
  $ diktor --type-check recrowonerev.kel
  b : (Int32) => Int32 @ {Console extends R1}
  a : (Int32) => Int32 @ {Console extends R1}
  use : () => Int32 @ {Console, Print}
  $ cat > recrowoneprint.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = n match { case 0 => 0 case m => b(m - 1) }
  > and b(n: Int32) = { println("b"); a(n) }
  > KEL
  $ diktor --type-check recrowoneprint.kel
  ! recrowoneprint.kel:2:5: 型エラー: 行 ς1 は注釈で固定された行変数なので、ラベル Print を追加できません(注釈側に Print を(必要なら引数つきで)書き足してください)
  [1]
  $ cat > recrowonews.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = n match { case 0 => 0 case m => b(m - 1) }
  > and b(n: Int32) = with_stdout(fn() => a(n))
  > KEL
  $ diktor --type-check recrowonews.kel
  a : (Int32) => Int32 @ {Console extends R1}
  b : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowonewsnocall.kel <<'KEL'
  > let rec a[E](n: Int32): Int32 @ {Console extends E} = n
  > and b(n: Int32) = with_stdout(fn() => a(n))
  > KEL
  $ diktor --type-check recrowonewsnocall.kel
  a : (Int32) => Int32 @ {Console extends R1}
  b : (Int32) => Int32 @ {Console extends R1}

recrowargpure、recrowargeff、recrowargext、recrowargown では、後ろの束縛 b が、行変数 F を
引数の関数型の行に書く。recrowargpure は、エフェクトを起こさない無名関数を渡す。recrowargeff は、
Console を起こす無名関数を渡す。recrowargext は引数の行を {Console extends F} にした形である。
この 3 つの b は完全なシグネチャを持つので、呼び出しのたびに F が具体化され、どれも型検査に通る。
recrowargown の b は、最も外側の @ を省いているので完全なシグネチャを持たない。a からの参照は単相で、
a が自分の行変数 E を持つ関数を渡して F を E に決めるので、型エラーになる。recrowlam は、最も外側の行に
F を書いた b を、型を注釈しない無名関数の中で呼び出し、その無名関数を呼び出さない形である。その無名関数を
呼び出す recrowlamcall、行を Console と注釈した引数に渡す recrowlamkeep、行を {Console extends R} と
注釈した引数に渡す recrowlamkeepopen とともに、どれも型検査に通る:

  $ cat > recrowargpure.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = b(fn() => n)
  > and b[F](f: () => Int32 @ F): Int32 @ Console = { echo("b"); 0 }
  > KEL
  $ diktor --type-check recrowargpure.kel
  a : (Int32) => Int32 @ {Console}
  b : (() => Int32) => Int32 @ {Console}
  $ cat > recrowargeff.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = b(fn() => { echo("x"); n })
  > and b[F](f: () => Int32 @ F): Int32 @ Console = { echo("b"); 0 }
  > KEL
  $ diktor --type-check recrowargeff.kel
  a : (Int32) => Int32 @ {Console}
  b : (() => Int32) => Int32 @ {Console}
  $ cat > recrowargext.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = b(fn() => { echo("x"); n })
  > and b[F](f: () => Int32 @ {Console extends F}): Int32 @ Console = { echo("b"); 0 }
  > KEL
  $ diktor --type-check recrowargext.kel
  a : (Int32) => Int32 @ {Console}
  b : (() => Int32 @ {Console extends R1}) => Int32 @ {Console}
  $ cat > recrowargown.kel <<'KEL'
  > let rec a[E](f: () => Int32 @ E): Int32 @ E = b(f)
  > and b[F](g: () => Int32 @ F): Int32 = 0
  > KEL
  $ diktor --type-check recrowargown.kel
  ! recrowargown.kel:2:5: 型エラー: スコープ付きの型が一致しません: ς1 と ς2(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。a の型パラメータ E が b の型に現れるようになっています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3)
  [1]
  $ cat > recrowlam.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = { let g = fn() => b(n); n }
  > and b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > KEL
  $ diktor --type-check recrowlam.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowlamcall.kel <<'KEL'
  > let rec a(n: Int32): Int32 @ Console = { let g = fn() => b(n); g() }
  > and b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > KEL
  $ diktor --type-check recrowlamcall.kel
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowlamkeep.kel <<'KEL'
  > let keep(f: () => Int32 @ Console): Int32 = 0
  > let rec a(n: Int32): Int32 @ Console = keep(fn() => b(n))
  > and b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > KEL
  $ diktor --type-check recrowlamkeep.kel
  keep : (() => Int32 @ {Console}) => Int32
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console extends R1}
  $ cat > recrowlamkeepopen.kel <<'KEL'
  > let keep[R](f: () => Int32 @ {Console extends R}): Int32 = 0
  > let rec a(n: Int32): Int32 @ Console = keep(fn() => b(n))
  > and b[F](n: Int32): Int32 @ {Console extends F} = { echo("b"); n }
  > KEL
  $ diktor --type-check recrowlamkeepopen.kel
  keep : (() => Int32 @ {Console extends R1}) => Int32
  a : (Int32) => Int32 @ {Console}
  b : (Int32) => Int32 @ {Console extends R1}

pub let rec の値束縛で、型注釈の先頭の @ を省略すると @ {} と読む(上の pubrecval)。本体が
エフェクトを起こすと、let の値束縛と同じく、pub の規則を明記した型エラーになる:

  $ cat > pubrecvalimpure.kel <<'KEL'
  > module M {
  >   pub let rec k: (Int32) => Int32 = fn(n) => { echo("x"); n }
  > }
  > KEL
  $ diktor --type-check pubrecvalimpure.kel
  ! pubrecvalimpure.kel:2:15: 型エラー: pub な宣言はエフェクトを起こせません(@ を明示するか pub を外してください。元の報告: ラベル Console がありません(行は閉じています))
  [1]

値束縛 k は、初期化式が構文上の値でなく、型注釈の最も外側の @ を省略している。組み込みの Show のインスタンスで、
この k をメソッドの本体から呼び出す形も、型検査に通る。
k の行は、初期化式の閉じた行 {} に決まる。組み込みの Show のメソッドの行も
閉じた {} である:

  $ cat > instmonorow.kel <<'KEL'
  > newtype N = N(Int32)
  > let mk(d: Int32): (N) => String @ {} = fn(x) => "n"
  > let k: (N) => String = mk(0)
  > type instance Show[N] { let show(x: N): String = k(x) }
  > echoln(show(N(1)))
  > KEL
  $ diktor --type-check instmonorow.kel
  mk : (Int32) => (N) => String @ {}
  k : (N) => String @ {}
  _ : {}

使用時に行を開く規則で開いた行の末尾が、一般化しない束縛の型の最も外側の行として、束縛の終わりまで
どの行とも一致しないまま残ったときは、閉じた行に戻す。型注釈の最も外側の @ を省略した、初期化式が構文上の値でない
値束縛 k も、型注釈のない k も、初期化式の閉じた行 {} が束縛の型になり、行の違う 2 つの
文脈から呼び出せる:

  $ cat > recloseann.kel <<'KEL'
  > newtype N = N(Int32)
  > let mk(d: Int32): (N) => String @ {} = fn(x) => "n"
  > let k: (N) => String = mk(0)
  > let a(): String @ Console = k(N(1))
  > let b(): String @ Print = k(N(1))
  > KEL
  $ diktor --type-check recloseann.kel
  mk : (Int32) => (N) => String @ {}
  k : (N) => String @ {}
  a : () => String @ {Console}
  b : () => String @ {Print}
  $ cat > recloseplain.kel <<'KEL'
  > newtype N = N(Int32)
  > let mk(d: Int32): (N) => String @ {} = fn(x) => "n"
  > let k = mk(0)
  > let a(): String @ Console = k(N(1))
  > let b(): String @ Print = k(N(1))
  > KEL
  $ diktor --type-check recloseplain.kel
  mk : (Int32) => (N) => String @ {}
  k : (N) => String @ {}
  a : () => String @ {Console}
  b : () => String @ {Print}

そのような k を呼び出す、型注釈のない関数 u の行も、k の閉じた行に決まるので一般化され、u を
2 つの文脈から呼び出せる。パターンで取り出した関数を束縛する形も同じである:

  $ cat > reclosefn.kel <<'KEL'
  > newtype N = N(Int32)
  > let mk(d: Int32): (N) => String @ {} = fn(x) => "n"
  > let k: (N) => String = mk(0)
  > let u(x: N) = k(x)
  > let a(): String @ Console = u(N(1))
  > let b(): String @ Print = u(N(1))
  > echoln(a())
  > KEL
  $ diktor reclosefn.kel
  n
  $ cat > reclosepat.kel <<'KEL'
  > newtype Box = Box(go: (Int32) => Int32)
  > let pk(x: Int32): Int32 @ {} = x
  > let k = Box(pk) match { case Box(f) => f }
  > let u(x: Int32) = k(x)
  > let u1(): Int32 @ Console = u(1)
  > let u2(): Int32 @ Print = u(2)
  > echoln(show(u1()))
  > KEL
  $ diktor reclosepat.kel
  1

インスタンスの実装の最も外側の行が閉じていれば、行の末尾を開いてから宣言の行と一致させる。
宣言の行 {Print, Console} に含まれる Print だけを起こす実装を、閉じた行の注釈で書ける:

  $ cat > instrowsub.kel <<'KEL'
  > let pp(x: Int32): Int32 @ Print = { println("p"); x }
  > type class C[T] { val m: (T) => Int32 @ {Print, Console} }
  > type instance C[Int32] { let m(x: Int32): Int32 @ Print = pp(x) }
  > let u(): Unit @ {Print, Console} = echoln(show(m(1)))
  > with_stdout(fn() => u())
  > KEL
  $ diktor instrowsub.kel
  p
  1

effect の操作の型の**先頭**の矢印に @ は書けない。書くと、宣言の位置で型エラーになる(LangSpec §13.2)。
操作を perform した文脈の行は、操作を処理する handle の位置で決まるので、ここに書いた行を読む検査がないからである。
診断は @ の右に書いた行を指す。
検査は行を読む前に行うので、宣言されていないエフェクトを書いても(ophead2)、同じ診断になる。
ophead.kel は、先頭の矢印に @ Print と書いているので、型検査に通らない:

  $ cat > ophead.kel <<'KEL'
  > effect Weird = { op: (String) => Unit @ Print }
  > let f(): Unit @ Weird = perform op("a")
  > KEL
  $ diktor --type-check ophead.kel
  ! ophead.kel:1:41: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]

  $ printf 'effect Weird = { op: (String) => Unit @ Undeclared }\n' > ophead2.kel
  $ diktor --type-check ophead2.kel
  ! ophead2.kel:1:41: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]

標準環境の Console も操作 write を宣言しているので、write を宣言したファイルでは、行に自分のエフェクトしかない関数の中でも
修飾を求める(opown)。Console の write のつもりで書いた perform write も同じである(opstd)。
print と write を宣言しても、標準環境の関数は、標準環境のエフェクトの操作を指したまま動く(opprelude):

  $ cat > opown.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > let g(): Unit @ File = perform write("x")
  > g() handle { case File.write(s) => { echoln(s); resume() } }
  > KEL
  $ diktor opown.kel; echo "exit: $?"
  ! opown.kel:2:24: 型エラー: 操作 write は複数のエフェクト(Console, File)に属します。Console.write、File.write のどれかに修飾してください
  exit: 1
  $ cat > opstd.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > perform write("x\n")
  > KEL
  $ diktor opstd.kel; echo "exit: $?"
  ! opstd.kel:2:1: 型エラー: 操作 write は複数のエフェクト(Console, File)に属します。Console.write、File.write のどれかに修飾してください
  exit: 1
  $ cat > opprelude.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect P2 = { print: (String) => Unit }
  > echoln("a")
  > println("b") handle { case Print.print(s) => { echo(s); resume() } }
  > with_stdout { println("c") }
  > let r = finally_(fn() => echoln("d"), fn() => 3)
  > echoln(show(r))
  > KEL
  $ diktor opprelude.kel; echo "exit: $?"
  a
  b
  c
  d
  3
  exit: 0

実引数に書いた無名関数の本体の行は、本体を調べる前に、仮引数の型の矢印の行に決まる(LangSpec §13.3)。
そのため、その行にない Console を起こす echoln は、本体の中の echoln の位置でエラーになる。
タプルの要素(lamrowtup)、入れ子の無名関数(lamrownest)、resume の引数(lamrowresume)でも同じである:

  $ cat > lamrowtup.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Reg = { reg: ((() => Unit @ File, Int32)) => Unit }
  > let use(): Unit @ {Reg, Console} =
  >   perform reg((fn() => { echoln("x"); perform File.write("y") }, 1i32))
  > KEL
  $ diktor --type-check lamrowtup.kel; echo "exit: $?"
  ! lamrowtup.kel:4:26: 型エラー: ラベル Console がありません(行は閉じています)
  exit: 1
  $ cat > lamrownest.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Reg2 = { reg2: (() => () => Unit @ File) => Unit }
  > let use(): Unit @ {Reg2, Console} =
  >   perform reg2(fn() => fn() => { echoln("x"); perform File.write("y") })
  > KEL
  $ diktor --type-check lamrownest.kel; echo "exit: $?"
  ! lamrownest.kel:4:34: 型エラー: ラベル Console がありません(行は閉じています)
  exit: 1
  $ cat > lamrowresume.kel <<'KEL'
  > effect File = { write: (String) => Unit }
  > effect Get = { get: () => () => Unit @ File }
  > let use(): Unit @ {File, Console} = { let g = perform get(); g() } handle {
  >   case get() => resume(fn() => { echoln("x"); perform File.write("y") })
  > }
  > KEL
  $ diktor --type-check lamrowresume.kel; echo "exit: $?"
  ! lamrowresume.kel:4:34: 型エラー: ラベル Console がありません(行は閉じています)
  exit: 1

診断が勧める修飾名のとおりに書き直すと、型検査に通る。
操作名が曖昧なとき:

  $ cat > adviceop.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let q(): Int32 @ {A, B} = perform ask()
  > KEL
  $ diktor adviceop.kel
  ! adviceop.kel:3:27: 型エラー: 操作 ask は複数のエフェクト(A, B)に属します。A.ask、B.ask のどれかに修飾してください
  [1]
  $ cat > adviceop2.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let q(): Int32 @ {A, B} = perform A.ask()
  > echoln(show((q() handle { case A.ask() => resume(1) }) handle { case B.ask() => resume(2) }))
  > KEL
  $ diktor adviceop2.kel
  1

handle の対象エフェクトが曖昧なとき:

  $ cat > advicehandle.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let q(): Int32 @ A = perform A.ask()
  > echoln(show(q() handle { case ask() => resume(1) }))
  > KEL
  $ diktor advicehandle.kel
  ! advicehandle.kel:4:13: 型エラー: handle の対象エフェクトが曖昧です(A, B)。A.ask のように修飾してください
  [1]
  $ cat > advicehandle2.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let q(): Int32 @ A = perform A.ask()
  > echoln(show(q() handle { case A.ask() => resume(1) }))
  > KEL
  $ diktor advicehandle2.kel
  1

module の中の値と型を、修飾せずに書いたとき:

  $ cat > adviceval.kel <<'KEL'
  > module M {
  >   pub let f(x: Int32): Int32 = x + 1
  >   pub newtype T = T(Int32)
  > }
  > echoln(show(f(1)))
  > KEL
  $ diktor adviceval.kel
  ! adviceval.kel:5:13: 型エラー: 未束縛の変数: f(M.f と修飾してください)
  [1]
  $ cat > adviceval2.kel <<'KEL'
  > module M {
  >   pub let f(x: Int32): Int32 = x + 1
  >   pub newtype T = T(Int32)
  > }
  > echoln(show(M.f(1)))
  > KEL
  $ diktor adviceval2.kel
  2
  $ cat > advicetype.kel <<'KEL'
  > module M {
  >   pub let f(x: Int32): Int32 = x + 1
  >   pub newtype T = T(Int32)
  > }
  > let h(x: T): Int32 = 1
  > KEL
  $ diktor advicetype.kel
  ! advicetype.kel:5:10: 型エラー: 未知の型: T(M.T と修飾してください)
  [1]
  $ cat > advicetype2.kel <<'KEL'
  > module M {
  >   pub let f(x: Int32): Int32 = x + 1
  >   pub newtype T = T(Int32)
  > }
  > let h(x: M.T): Int32 = x match { case T(n) => n }
  > echoln(show(h(T(3))))
  > KEL
  $ diktor advicetype2.kel
  3

module が後ろで宣言する値と同じ綴りの使用は、前のトップレベルの宣言を指す。修飾すれば module の値を指すので、宣言より前では型エラーになる:

  $ cat > adviceboth.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > module M {
  >   let k(x: Int32): Int32 = f(x)
  >   let f(x: Int32): Int32 = x + 10
  >   pub let g(x: Int32): Int32 = k(x)
  > }
  > echoln(show(M.g(1)))
  > KEL
  $ diktor adviceboth.kel
  1
  $ cat > adviceboth2.kel <<'KEL'
  > let f(x: Int32): Int32 = x
  > module M {
  >   let k(x: Int32): Int32 = M.f(x)
  >   let f(x: Int32): Int32 @ {} = x + 10
  >   pub let g(x: Int32): Int32 = k(x)
  > }
  > echoln(show(M.g(1)))
  > KEL
  $ diktor adviceboth2.kel
  ! adviceboth2.kel:3:28: 型エラー: 未束縛の変数: M.f(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  [1]

型の表示は、1 回しか現れない行変数だけの行を @ ごと省く(LangSpec §13.1)。その表示を注釈に写すと、
入れ子の矢印では @ {} と読むので、エフェクトを起こす関数を渡せなくなる:

  $ cat > copyshown.kel <<'KEL'
  > let skip[E](f: () => Unit @ E): Unit = ()
  > skip(fn() => echoln("unused"))
  > let copy: (() => {}) => {} = skip
  > copy(fn() => echoln("unused"))
  > KEL
  $ diktor --type-check copyshown.kel
  skip : (() => {}) => {}
  _ : {}
  copy : (() => {} @ {}) => {}
  ! copyshown.kel:4:14: 型エラー: ラベル Console がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

effect の操作の型の先頭の矢印の @ は、どの書き方でも型エラーになる(LangSpec §13.2)。
空の行 @ {} も書けない(opheadempty)。
返り値の型を括弧で包んだ矢印にして、その外に @ を書くと、@ は先頭の矢印に付く(opheadret)。
操作の型の全体を括弧で包んでも、中の @ は先頭の矢印に付く(opheadparen)。
先頭の矢印に @ を書いた操作が 2 個あれば、先に書いた操作を報告する(opheadtwo)。
型検査だけのときも、実行のときも、同じ診断で終了コード 1 になる:

  $ cat > opheadempty.kel <<'KEL'
  > type Text = String
  > effect Quiet = { say: (Text) => Unit @ {} }
  > let f(): Unit @ Quiet = perform say("a")
  > f() handle { case say(s) => { echoln(s); resume() } }
  > KEL
  $ cat > opheadret.kel <<'KEL'
  > effect Later = { op: (String) => (() => Unit) @ Console }
  > echoln("yes")
  > KEL
  $ cat > opheadparen.kel <<'KEL'
  > effect Wrapped = { op: ((String) => Unit @ Console) }
  > echoln("yes")
  > KEL
  $ cat > opheadtwo.kel <<'KEL'
  > effect Two = {
  >   first: () => Unit,
  >   second: (Int32) => Int32 @ Console,
  >   third: () => Unit @ Print
  > }
  > echoln("yes")
  > KEL
  $ cat > opheadrun.kel <<'KEL'
  > effect Weird = { op: (String) => Unit @ Print }
  > let f(): Unit @ Weird = perform op("a")
  > f() handle { case op(s) => { echoln(s); resume() } }
  > echoln("yes")
  > KEL
  $ diktor --type-check opheadempty.kel
  ! opheadempty.kel:2:40: 型エラー: 操作 say の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor opheadempty.kel
  ! opheadempty.kel:2:40: 型エラー: 操作 say の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --type-check opheadret.kel
  ! opheadret.kel:1:49: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor opheadret.kel
  ! opheadret.kel:1:49: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --type-check opheadparen.kel
  ! opheadparen.kel:1:44: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor opheadparen.kel
  ! opheadparen.kel:1:44: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --type-check opheadtwo.kel
  ! opheadtwo.kel:3:30: 型エラー: 操作 second の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --type-check opheadrun.kel
  ! opheadrun.kel:1:41: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor opheadrun.kel
  ! opheadrun.kel:1:41: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]

予約された操作名の診断は、この診断より先に出る(opheadreserved)。
矢印でない型の診断とこの診断は、操作を書いた順に調べて、先に当たったものを報告する(opheadnotarrow)。
操作名の重複の診断は、すべての操作の型を調べた後に出るので、この診断より後になる(opheaddup):

  $ printf 'effect Bad = { return: () => Unit @ Print }\n' > opheadreserved.kel
  $ printf 'effect Bad = { one: Int32, two: () => Unit @ Print }\n' > opheadnotarrow.kel
  $ printf 'effect Bad = { one: () => Unit @ Print, one: () => Unit }\n' > opheaddup.kel
  $ diktor --type-check opheadreserved.kel
  ! opheadreserved.kel:1:24: 型エラー: 操作名 return は予約されています(handle の return 節と衝突するため宣言できません)
  [1]
  $ diktor --type-check opheadnotarrow.kel
  ! opheadnotarrow.kel:1:21: 型エラー: 操作 one の型は矢印型でなければなりません
  [1]
  $ diktor --type-check opheaddup.kel
  ! opheaddup.kel:1:34: 型エラー: 操作 one の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]

対話的な実行でも同じ診断になり、その入力だけを捨てて続ける:

  $ printf 'effect Weird = { op: (String) => Unit @ Print }\neffect Fine = { op: (String) => Unit }\nlet f(): Unit @ Fine = perform op("a")\n' | diktor --repl
  ! <stdin>:1:41: 型エラー: 操作 op の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  f : () => {} @ {Fine} = <fn>

先頭の矢印に @ を書かない操作は、これまでどおり受理する。
引数の中の矢印の @ と、返り値の型に括弧なしで書いた矢印の @(get。@ は内側の矢印に付く)、
返り値を括弧で包んだ矢印の中の @(wrap)は、入れ子の矢印の規則で読む:

  $ cat > opheadok.kel <<'KEL'
  > effect Keep = {
  >   plain: (String) => Unit,
  >   spawn: (() => Unit @ Console) => Unit,
  >   get: () => () => Unit @ Console,
  >   wrap: (String) => (() => Unit @ Console),
  >   both: (() => Unit @ Console) => () => Unit @ Console
  > }
  > let hello(): Unit @ Console = echoln("get")
  > let go(): Unit @ {Keep, Console} = {
  >   perform plain("plain")
  >   perform spawn(fn() => echoln("spawn"))
  >   let g = perform get()
  >   g()
  >   let w = perform wrap("wrap")
  >   w()
  >   let b = perform both(fn() => echoln("both"))
  >   b()
  > }
  > go() handle {
  >   case plain(s) => { echoln(s); resume() }
  >   case spawn(f) => { f(); resume() }
  >   case get() => resume(hello)
  >   case wrap(s) => resume(fn() => echoln(s))
  >   case both(f) => resume(f)
  > }
  > KEL
  $ diktor --type-check opheadok.kel
  hello : () => {} @ {Console}
  go : () => {} @ {Keep, Console}
  _ : {}
  $ diktor opheadok.kel
  plain
  spawn
  get
  wrap
  both

名前の参照でない式を、関数型を要求しない位置に置くための書き方(LangSpec §13.2 の 1 つ目の制限)。
コンストラクタの引数に mk() を直接置くと、行の末尾を開かないので型エラーになる:

  $ cat > nonnamector.kel <<'KEL'
  > newtype Box(() => Unit @ Console)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let b = Box(mk())
  > echoln("use")
  > b match { case Box(f) => { f(); f() } }
  > KEL
  $ diktor nonnamector.kel
  ! nonnamector.kel:3:9: 型エラー: ラベル Console がありません(行は閉じています)(コンストラクタ Box のフィールドの行です。newtype のフィールドの矢印は書いたとおりに読み、@ の省略は @ {} — 純粋 — です。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

名前に束縛してから置く書き方と、仮引数の型が関数型である関数に渡す書き方は、
mk() を 1 回だけ評価する。build は use より前に 1 回出る:

  $ cat > nonnamebind.kel <<'KEL'
  > newtype Box(() => Unit @ Console)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let b = { let g = mk(); Box(g) }
  > echoln("use")
  > b match { case Box(f) => { f(); f() } }
  > KEL
  $ diktor nonnamebind.kel
  build
  use
  $ cat > nonnameparam.kel <<'KEL'
  > newtype Box(() => Unit @ Console)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let wrap(f: () => Unit @ Console): Box = Box(f)
  > let b = wrap(mk())
  > echoln("use")
  > b match { case Box(f) => { f(); f() } }
  > KEL
  $ diktor nonnameparam.kel
  build
  use

無名関数で包む書き方は、mk() の評価を、包んだ無名関数の呼び出しまで遅らせ、
呼び出すたびに評価し直す。build は use より後に、呼び出しの回数だけ出る:

  $ cat > nonnamethunk.kel <<'KEL'
  > newtype Box(() => Unit @ Console)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let b = Box(fn() => mk()())
  > echoln("use")
  > b match { case Box(f) => { f(); f() } }
  > KEL
  $ diktor nonnamethunk.kel
  use
  build
  build

フィールドの行を型パラメータにした型では、行を開かずに、フィールドの行が実引数の行に決まる。
mk() は 1 回だけ評価され、値の型は Box[{}] になる:

  $ cat > nonnamerowparam.kel <<'KEL'
  > newtype Box[E: EffectRow](() => Unit @ E)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let b = Box(mk())
  > echoln("use")
  > b match { case Box(f) => { f(); f() } }
  > KEL
  $ diktor --type-check nonnamerowparam.kel
  mk : () => (() => {} @ {}) @ {Console}
  b : Box[{}]
  _ : {}
  _ : {}
  $ diktor nonnamerowparam.kel
  build
  use

束縛は、束縛を書いた位置で評価する。タプルの前の要素より先に束縛すると、build が a より前に出る。
仮引数の型が関数型である関数に渡す書き方は、式の位置を変えないので、a が先に出る:

  $ cat > nonnameorder.kel <<'KEL'
  > let a(): Int32 @ Console = { echoln("a"); 1 }
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let loud(): Unit @ Console = echoln("loud")
  > let p = { let g = mk(); (a(), if true then g else loud) }
  > echoln("use")
  > KEL
  $ diktor nonnameorder.kel
  build
  a
  use
  $ cat > nonnameorder2.kel <<'KEL'
  > let a(): Int32 @ Console = { echoln("a"); 1 }
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let loud(): Unit @ Console = echoln("loud")
  > let open(f: () => Unit @ Console): () => Unit @ Console = f
  > let p = (a(), if true then open(mk()) else loud)
  > echoln("use")
  > KEL
  $ diktor nonnameorder2.kel
  a
  build
  use

無名関数で包むと、mk() が起こすエフェクトも、包んだ無名関数の行に入る。
フィールドの行に Console がなければ、名前に束縛する書き方は型検査に通り、包む書き方は通らない:

  $ cat > nonnamebindeff.kel <<'KEL'
  > effect Foo = { foo: () => Unit }
  > newtype Box(() => Unit @ Foo)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let b = { let g = mk(); Box(g) }
  > echoln("use")
  > (b match { case Box(f) => { f(); f() } }) handle { case foo() => resume(()) }
  > KEL
  $ diktor nonnamebindeff.kel
  build
  use
  $ cat > nonnamethunkeff.kel <<'KEL'
  > effect Foo = { foo: () => Unit }
  > newtype Box(() => Unit @ Foo)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let b = Box(fn() => mk()())
  > KEL
  $ diktor nonnamethunkeff.kel
  ! nonnamethunkeff.kel:4:9: 型エラー: ラベル Console がありません(行は閉じています)(コンストラクタ Box のフィールドの行です。newtype のフィールドの矢印は書いたとおりに読み、@ の省略は @ {} — 純粋 — です。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

関数の行のラベルがフィールドの行に含まれていなければ、どの書き方でも型検査に通らない:

  $ cat > nonnamerev.kel <<'KEL'
  > newtype Box(() => Unit @ {})
  > let mk(): (() => Unit @ Console) @ Console = { echoln("build"); fn() => echoln("x") }
  > let b = { let g = mk(); Box(g) }
  > KEL
  $ diktor nonnamerev.kel
  ! nonnamerev.kel:3:25: 型エラー: ラベル Console がありません(行は閉じています)(コンストラクタ Box のフィールドの行です。newtype のフィールドの矢印は書いたとおりに読み、@ の省略は @ {} — 純粋 — です。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]
  $ cat > nonnamerev2.kel <<'KEL'
  > newtype Box(() => Unit @ {})
  > let mk(): (() => Unit @ Console) @ Console = { echoln("build"); fn() => echoln("x") }
  > let wrap(f: () => Unit @ {}): Box = Box(f)
  > let b = wrap(mk())
  > KEL
  $ diktor nonnamerev2.kel
  ! nonnamerev2.kel:4:14: 型エラー: ラベル Console がありません(行は閉じています)
  [1]
  $ cat > nonnamerev3.kel <<'KEL'
  > newtype Box(() => Unit @ {})
  > let mk(): (() => Unit @ Console) @ Console = { echoln("build"); fn() => echoln("x") }
  > let b = Box(fn() => mk()())
  > KEL
  $ diktor nonnamerev3.kel
  ! nonnamerev3.kel:3:9: 型エラー: ラベル Console がありません(行は閉じています)(コンストラクタ Box のフィールドの行です。newtype のフィールドの矢印は書いたとおりに読み、@ の省略は @ {} — 純粋 — です。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

フィールドの行を型パラメータにした型の値は、実引数の行を型引数に持つ。
Box(mk()) の型は Box[{}] なので、Box[{Console}] を要求する位置には置けない:

  $ cat > nonnamerowparam2.kel <<'KEL'
  > newtype Box[E: EffectRow](() => Unit @ E)
  > let mk(): (() => Unit @ {}) @ Console = { echoln("build"); fn() => () }
  > let use(b: Box[{Console}]): Unit @ Console = b match { case Box(f) => f() }
  > use(Box(mk()))
  > KEL
  $ diktor --type-check nonnamerowparam2.kel
  mk : () => (() => {} @ {}) @ {Console}
  use : (Box[{Console}]) => {} @ {Console}
  ! nonnamerowparam2.kel:4:5: 型エラー: ラベル Console がありません(行は閉じています)
  [1]
