LangSpec が、2 つ以上の種類の位置に 1 つの規則を当てはめると書いている文のテストである。
同じ内容を位置の種類ごとに書いたプログラムを作り、型検査の表示、警告、診断、実行の結果が同じになることを確かめる。
片方のプログラムは、もう片方から sed で作る。2 つの結果は diff で比べ、違いがなければ何も出力しない。

== { case ... } と match(LangSpec §5.5、§11.2)

{ case ... } の節には match と同じ規則を適用する。網羅性の検査と、構造的ヴァリアントの照合対象の行を閉じる規則も同じである。
dcase は、節の並びを { case ... } に書く。網羅漏れ、到達できない節、ガード付きの節、行を閉じる節の並び、行を開いたままにする節の並び、
値を持たない型を照合する 2 つの節を含む。dmatch は、同じ節の並びを match に書き直したものである:

  $ cat > dcase.kel <<'EOF'
  > type Shape = {kind: #Circle | #Square | #Dot, size: Option[Int32]}
  > newtype Absurd = MkA(Never)
  > let apply[A, B](x: A, f: (A) => B): B = f(x)
  > let area(s: Shape): Int32 = apply(s) {
  >   case {kind = #Circle, size = Some(n)} => n
  >   case {kind = #Square, size = _} => 4
  >   case {kind = #Circle, size = Some(m)} => m + 1
  >   case {size = None, kind = k} if false => 0
  > }
  > let closed(v) = apply(v) {
  >   case #A => 1
  >   case #B(n) => n
  > }
  > let opened(v) = apply(v) {
  >   case #A => 1
  >   case _ => 0
  > }
  > let guarded(v) = apply(v) {
  >   case #A => 1
  >   case #B(n) if n > 0 => n
  > }
  > let dead(a: Absurd): Int32 = apply(a) {
  >   case MkA(x) => 1
  >   case y => 2
  > }
  > let pair(t: (Boolean, Option[Boolean])): Int32 = apply(t) {
  >   case (true, Some(b)) => 1
  >   case (false, _) => 2
  > }
  > echoln(show(area({kind = #Square, size = None}) + closed(#B(2)) + opened(#C) + guarded(#A) + pair((false, None))))
  > EOF
  $ sed 's/apply(\([a-z]*\)) {/\1 match {/' dcase.kel > dmatch.kel
  $ grep -c ' match {' dmatch.kel
  6
  $ diktor --type-check dcase.kel > dcase.out 2>&1
  $ cat dcase.out
  apply : (A, (A) => B @ {}) => B
  area : ({kind: #Circle | #Square | #Dot, size: Option[Int32]}) => Int32
  ⚠ match が非網羅的です。たとえば {kind = #Dot(_), size = None} が漏れています
  ⚠ 第 3 節は到達不能です(冗長)
  closed : (#A | #B(Int32)) => Int32
  opened : (#A | R1) => Int32
  guarded : (#A | #B(Int32)) => Int32
  ⚠ match が非網羅的です。たとえば #B(_) が漏れています
  dead : (Absurd) => Int32
  ⚠ 第 1 節は到達不能です(冗長)
  ⚠ 第 2 節は到達不能です(冗長)
  pair : ((Boolean, Option[Boolean])) => Int32
  ⚠ match が非網羅的です。たとえば (true, None) が漏れています
  _ : {}
  $ diktor --type-check dmatch.kel 2>&1 | diff dcase.out -
  $ diktor dcase.kel 2>/dev/null
  9
  $ diktor dmatch.kel 2>/dev/null
  9

== 穴と、再開しない操作の perform(LangSpec §5.6、§13.3)

型検査は、穴も、再開しない操作の perform の式も、周囲が要求する型の式として扱う。
dfail は、再開しない操作の perform を、節の本体、if の枝、演算子の引数、レコードのフィールド、関数の引数、要求する型のない位置、
型注釈のない値束縛、型を注釈した値束縛、節のない match の照合対象、if の条件、呼び出される式、フィールドの選択の対象に書く。
dhole は、その perform を穴に書き直したものである。2 つの型の表示は、perform が加える行 {Fail extends R1} のほかは同じである:

  $ cat > dfail.kel <<'EOF'
  > effect Fail = { fail: (String) => Never }
  > type Pt = {x: Int32, y: Int32}
  > let arm(o: Option[Int32]): Int32 = o match {
  >   case Some(n) => n
  >   case None => perform fail("arm")
  > }
  > let branch(b: Boolean) = if b then "s" else perform fail("branch")
  > let operand(n: Int32) = n + perform fail("operand")
  > let field(n: Int32): Pt = {x = n, y = perform fail("field")}
  > let argument(f: (Pt) => String) = f(perform fail("argument"))
  > let free() = perform fail("free")
  > let bound(): Int32 = {
  >   let v = perform fail("bound")
  >   v
  > }
  > let annotated(): Int32 = {
  >   let v: Never = perform fail("annotated")
  >   v match {}
  > }
  > let scrutinee(): Int32 = (perform fail("scrutinee")) match {}
  > let condition(n: Int32): Int32 = if perform fail("condition") then n else 0
  > let callee(n: Int32): Int32 = (perform fail("callee"))(n)
  > let selected(n: Int32): Int32 = (perform fail("selected")).x + n
  > let caught(f: () => String @ Fail): String = f() handle { case fail(m) => "fail: " + m }
  > echoln(caught(fn() => show(arm(Some(1)))))
  > echoln(caught(fn() => branch(true)))
  > echoln(caught(fn() => show(arm(None))))
  > EOF
  $ sed 's/perform fail("[a-z]*")/???/' dfail.kel > dhole.kel
  $ grep -c '???' dhole.kel
  12
  $ diktor --type-check dfail.kel
  arm : (Option[Int32]) => Int32 @ {Fail extends R1}
  branch : (Boolean) => String @ {Fail extends R1}
  operand : (Int32) => Int32 @ {Fail extends R1}
  field : (Int32) => {x: Int32, y: Int32} @ {Fail extends R1}
  argument : (({x: Int32, y: Int32}) => String @ {}) => String @ {Fail extends R1}
  free : () => A @ {Fail extends R1}
  bound : () => Int32 @ {Fail extends R1}
  annotated : () => Int32 @ {Fail extends R1}
  scrutinee : () => Int32 @ {Fail extends R1}
  condition : (Int32) => Int32 @ {Fail extends R1}
  callee : (Int32) => Int32 @ {Fail extends R1}
  selected : (Int32) => Int32 @ {Fail extends R1}
  caught : (() => String @ {Fail}) => String
  _ : {}
  _ : {}
  _ : {}
  $ diktor --type-check dfail.kel 2>&1 | sed 's/ @ {Fail extends R1}$//' > dfail.out
  $ diktor --type-check dhole.kel 2>&1 | diff dfail.out -

実行すると、perform はハンドラの操作節に移り、穴は実行時エラーになる。どちらも、評価がその式に達するまでは起きない:

  $ diktor dfail.kel
  1
  s
  fail: arm
  $ diktor dhole.kel 2>/dev/null
  1
  s
  [3]

制約の付いた型変数が決まらないときの診断も同じである。dfailc は、Never にインスタンスを持つクラスのメソッドの引数に
perform を直接書き、dholec は同じ位置に穴を書く:

  $ cat > dfailc.kel <<'EOF'
  > effect Fail = { fail: (String) => Never }
  > type class Describe[A] { val describe: (A) => String }
  > type instance Describe[Never] { let describe(n: Never) = n match {} }
  > let f(): String = describe(perform fail("class"))
  > EOF
  $ sed 's/perform fail("[a-z]*")/???/' dfailc.kel > dholec.kel
  $ diktor --type-check dfailc.kel 2>&1 | sed 's/^! [^ ]* //'
  型エラー: 曖昧な制約: Describe を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  $ diktor --type-check dholec.kel 2>&1 | sed 's/^! [^ ]* //'
  型エラー: 曖昧な制約: Describe を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)

== 省略した @(LangSpec §13.2、§15.2、§16)

入れ子の矢印では、@ を省略すると @ {} と同じ意味になる。この規則は、関数の引数と返り値の中の矢印、レコードとタプルの要素、
コンストラクタのフィールド、型エイリアスの中の矢印に適用する。dexp は、この 6 つの位置の矢印に @ {} を書く。
domit は、その @ {} を省略したものである:

  $ cat > dexp.kel <<'EOF'
  > type Cb = (Int32) => Int32 @ {}
  > newtype Box = MkBox((Int32) => Int32 @ {})
  > let arg(f: (Int32) => Int32 @ {}): Int32 = f(1)
  > let ret(n: Int32): (Int32) => Int32 @ {} = fn(m) => m + n
  > let field(r: {f: (Int32) => Int32 @ {}, n: Int32}): Int32 = r.f(r.n)
  > let elem(t: ((Int32) => Int32 @ {}, Int32)): Int32 = t._0(t._1)
  > let ctor(b: Box): Int32 = b match { case MkBox(f) => f(1) }
  > let alias(f: Cb): Int32 = f(1)
  > let inc(n: Int32) = n + 1
  > echoln(show(arg(inc) + ret(1)(1) + field({f = inc, n = 1}) + elem((inc, 1)) + ctor(MkBox(inc)) + alias(inc)))
  > EOF
  $ sed 's/) => Int32 @ {}/) => Int32/' dexp.kel > domit.kel
  $ grep -c '@' domit.kel
  0
  [1]
  $ diktor --type-check dexp.kel > dexp.out 2>&1
  $ cat dexp.out
  arg : ((Int32) => Int32 @ {}) => Int32
  ret : (Int32) => (Int32) => Int32 @ {}
  field : ({f: (Int32) => Int32 @ {}, n: Int32}) => Int32
  elem : (((Int32) => Int32 @ {}, Int32)) => Int32
  ctor : (Box) => Int32
  alias : ((Int32) => Int32 @ {}) => Int32
  inc : (Int32) => Int32
  _ : {}
  $ diktor --type-check domit.kel 2>&1 | diff dexp.out -
  $ diktor dexp.kel
  12
  $ diktor domit.kel
  12

エフェクトを起こす関数は、6 つの位置のどれにも渡せない。@ {} を書いても省略しても、診断は同じである。
各行は、位置を除いた診断の、最初の括弧より前の部分と、その診断になったプログラムの数である。
返り値の位置の 2 本だけが、返り値の型の診断になる:

  $ for u in 'let use() = arg(loud)' 'let use(n: Int32): (Int32) => Int32 @ {} = loud' 'let use() = field({f = loud, n = 1})' 'let use() = elem((loud, 1))' 'let use() = MkBox(loud)' 'let use() = alias(loud)'; do
  >   { sed '$d' dexp.kel; printf 'let loud(n: Int32): Int32 @ Console = { echoln("loud"); n }\n%s\n' "$u"; } > duse1.kel
  >   sed 's/) => Int32 @ {}/) => Int32/' duse1.kel > duse2.kel
  >   for f in duse1 duse2; do diktor --type-check $f.kel 2>&1 | grep '^!' | sed 's/^! [^ ]* //' | cut -d '(' -f 1; done
  > done | LC_ALL=C sort | uniq -c | sed 's/^ *//'
  10 型エラー: ラベル Console がありません
  2 型エラー: 注釈された返り値型を満たしません

最も外側の矢印で @ を省略した pub let の注釈、型クラスのメソッド、標準環境のシグネチャは、どれも @ {} と読む。
douter は、3 つを一般化しない値束縛に入れる。どの束縛も @ {} と表示され、行の違う 2 つの文脈から呼び出せる:

  $ cat > douter.kel <<'EOF'
  > module M {
  >   pub let twice(n: Int32): Int32 = n + n
  >   pub let twiceE(n: Int32): Int32 @ {} = n + n
  > }
  > type class Twice[A] {
  >   val tw: (A) => A
  >   val twE: (A) => A @ {}
  > }
  > type instance Twice[Int32] {
  >   let tw(n) = n + n
  >   let twE(n) = n + n
  > }
  > let idf[T](f: T): T = f
  > let arr: Array[Int32] = run h { MutableArray.freeze(MutableArray.new(3, 7)) }
  > let viaPub = idf(M.twice)
  > let viaPubE = idf(M.twiceE)
  > let viaMethod: (Int32) => Int32 = idf(tw)
  > let viaMethodE: (Int32) => Int32 = idf(twE)
  > let viaStd = idf(Array.length)
  > let inConsole(): Int32 @ Console = viaPub(1) + viaPubE(1) + viaMethod(1) + viaMethodE(1) + viaStd(arr)
  > let inPrint(): Int32 @ Print = viaPub(1) + viaPubE(1) + viaMethod(1) + viaMethodE(1) + viaStd(arr)
  > echoln(show(inConsole()))
  > EOF
  $ diktor --type-check douter.kel 2>&1 | grep '^via'
  viaPub : (Int32) => Int32 @ {}
  viaPubE : (Int32) => Int32 @ {}
  viaMethod : (Int32) => Int32 @ {}
  viaMethodE : (Int32) => Int32 @ {}
  viaStd : (Array[_A]) => Int32 @ {}
  $ diktor douter.kel
  11

== 同じファイルで宣言したエフェクトと、import したエフェクト(LangSpec §13.3、§13.4、§15.4)

import で束縛したエフェクトの操作は、同じファイルでエフェクトを宣言した場合と同じ規則で、修飾せずに使える。
修飾した操作節があるハンドラは、修飾していない操作節も同じエフェクトの操作として扱う。
dsame は、2 つのエフェクトを自分で宣言し、修飾しない perform、修飾しない操作節だけのハンドラ、修飾した節と修飾しない節を混ぜたハンドラを書く。
dimp は、宣言の 2 行を import に置き換えたものである:

  $ mkdir -p dimport
  $ cat > dimport/dsame.kel <<'EOF'
  > effect Ask = { ask: () => Int32, tell: (Int32) => Unit }
  > effect Other = { peek: () => Int32 }
  > let body(): Int32 @ {Ask, Other} = {
  >   perform tell(perform ask() + perform peek())
  >   perform Ask.ask()
  > }
  > let plain(): Int32 @ {Other, Console} = body() handle {
  >   case ask() => resume(1)
  >   case tell(n) => { echoln("tell " + show(n)); resume(()) }
  > }
  > let mixed(): Int32 @ {Other, Console} = body() handle {
  >   case Ask.ask() => resume(2)
  >   case tell(n) => { echoln("tell " + show(n)); resume(()) }
  > }
  > echoln(show(plain() handle { case peek() => resume(10) }))
  > echoln(show(mixed() handle { case Other.peek() => resume(20) }))
  > EOF
  $ printf 'pub effect Ask = { ask: () => Int32, tell: (Int32) => Unit }\npub effect Other = { peek: () => Int32 }\n' > dimport/lib.kel
  $ { printf 'from "./lib" import { Ask, Other }\n'; sed 1,2d dimport/dsame.kel; } > dimport/dimp.kel
  $ (cd dimport && diktor --type-check dsame.kel > dsame.out 2>&1; cat dsame.out)
  body : () => Int32 @ {Ask, Other}
  plain : () => Int32 @ {Other, Console}
  mixed : () => Int32 @ {Other, Console}
  _ : {}
  _ : {}
  $ (cd dimport && diktor --type-check dimp.kel 2>&1 | diff dsame.out -)
  $ (cd dimport && diktor dsame.kel)
  tell 11
  1
  tell 22
  2
  $ (cd dimport && diktor dimp.kel)
  tell 11
  1
  tell 22
  2

同じ名前の操作を宣言するエフェクトが 2 つ見えると、修飾しない perform と、修飾しない操作節だけのハンドラが型エラーになる。
2 つのエフェクトを自分で宣言しても、両方を import しても、片方だけを import しても、診断は同じである。
各行は、位置を除いた診断と、その診断になったプログラムの数である:

  $ printf 'pub effect Ask = { ask: () => Int32 }\n' > dimport/liba.kel
  $ printf 'pub effect Again = { ask: () => Int32 }\n' > dimport/libb.kel
  $ for u in 'let f() = perform ask()' 'let g(k: () => Int32 @ Ask): Int32 = k() handle { case ask() => resume(1) }'; do
  >   printf 'effect Ask = { ask: () => Int32 }\neffect Again = { ask: () => Int32 }\n%s\n' "$u" > dimport/dup1.kel
  >   printf 'from "./liba" import Ask\nfrom "./libb" import Again\n%s\n' "$u" > dimport/dup2.kel
  >   printf 'from "./liba" import Ask\neffect Again = { ask: () => Int32 }\n%s\n' "$u" > dimport/dup3.kel
  >   for f in dup1 dup2 dup3; do (cd dimport && diktor --type-check $f.kel 2>&1 | sed 's/^! [^ ]* //'); done
  > done | LC_ALL=C sort | uniq -c | sed 's/^ *//'
  3 型エラー: handle の対象エフェクトが曖昧です(Ask, Again)。Ask.ask のように修飾してください
  3 型エラー: 操作 ask は複数のエフェクト(Ask, Again)に属します。Ask.ask、Again.ask のどれかに修飾してください

修飾した操作節に書き直すと、3 つの書き方のどれも型検査に通る:

  $ for f in dup1 dup2 dup3; do
  >   sed 's/case ask()/case Ask.ask()/' dimport/$f.kel > dimport/q$f.kel
  >   (cd dimport && diktor --type-check q$f.kel)
  > done
  g : (() => Int32 @ {Ask}) => Int32
  g : (() => Int32 @ {Ask}) => Int32
  g : (() => Int32 @ {Ask}) => Int32

修飾していない操作節のパターンも、修飾した節と同じ規則で、エフェクトの宣言に書いた引数の型と照合する。
レコードのパターンのラベルの順と、宣言の引数の型のラベルの順は、結果に影響しない(LangSpec §18.3)。
drec は、レコードを引数に取る操作を、修飾しない操作節だけのハンドラと、修飾した節と修飾しない節を混ぜたハンドラで処理する。
drecp はパターンのラベルの順を、drect は宣言の型のラベルの順を入れ替えたものである。
dreci と drecip は、宣言の 2 行を、型のラベルの順が違う宣言の import に置き換えたものである:

  $ cat > dimport/drec.kel <<'EOF'
  > effect Log = { put: ({level: Int32, text: String}) => Unit, last: () => Int32 }
  > effect Other = { peek: () => Int32 }
  > let body(): Int32 @ {Log, Other} = {
  >   perform put({level = perform peek(), text = "a"})
  >   perform put({text = "b", level = 2})
  >   perform Log.last()
  > }
  > let plain(): Int32 @ {Other, Console} = body() handle {
  >   case put({level = l, text = t}) => { echoln(t + show(l)); resume(()) }
  >   case last() => resume(1)
  > }
  > let mixed(): Int32 @ {Other, Console} = body() handle {
  >   case Log.last() => resume(2)
  >   case put({level = l, text = t}) => { echoln(t + show(l)); resume(()) }
  > }
  > echoln(show(plain() handle { case peek() => resume(10) }))
  > echoln(show(mixed() handle { case Other.peek() => resume(20) }))
  > EOF
  $ sed 's/{level = l, text = t}/{text = t, level = l}/' dimport/drec.kel > dimport/drecp.kel
  $ sed 's/{level: Int32, text: String}/{text: String, level: Int32}/' dimport/drec.kel > dimport/drect.kel
  $ printf 'pub effect Log = { put: ({text: String, level: Int32}) => Unit, last: () => Int32 }\npub effect Other = { peek: () => Int32 }\n' > dimport/librec.kel
  $ { printf 'from "./librec" import { Log, Other }\n'; sed 1,2d dimport/drec.kel; } > dimport/dreci.kel
  $ { printf 'from "./librec" import { Log, Other }\n'; sed 1,2d dimport/drecp.kel; } > dimport/drecip.kel
  $ (cd dimport && diktor --type-check drec.kel > drec.out 2>&1; cat drec.out)
  body : () => Int32 @ {Log, Other}
  plain : () => Int32 @ {Other, Console}
  mixed : () => Int32 @ {Other, Console}
  _ : {}
  _ : {}
  $ (cd dimport && diktor drec.kel > drec.run 2>&1; cat drec.run)
  a10
  b2
  1
  a20
  b2
  2
  $ for f in drecp drect dreci drecip; do
  >   (cd dimport && diktor --type-check $f.kel 2>&1 | diff drec.out - && diktor $f.kel 2>&1 | diff drec.run -)
  > done
