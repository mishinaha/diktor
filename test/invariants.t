意味を変えない変換(LangSpec §18)。
各ブロックは、変換の前と後の 2 つのファイルを実行し、標準出力のバイト列と終了コードを比較する。
inv は、両方が一致すれば same: exit N を、どちらかが違えば differ: exit N / M を出力する。
診断と警告のメッセージは名前と位置を含むので比較しない(§18 の「評価の結果」の定義)。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"
  $ inv() { diktor "$1" > "$1.out" 2> /dev/null; a=$?; diktor "$2" > "$2.out" 2> /dev/null; b=$?; if [ $a = $b ] && cmp -s "$1.out" "$2.out"; then echo "same: exit $a"; else echo "differ: exit $a / $b"; fi; }

§18.1 束縛の名前を変える変換。関数、値、引数、パターンの変数、型パラメータ、行変数の名前を一斉に変える。
inv が比較するのは、実行したときの標準出力と終了コードだけである:

  $ cat > alpha_a.kel <<'KEL'
  > let apply[A, B, E](f: (A) => B @ E, x: A): B @ E = f(x)
  > let twice[E](f: () => Unit @ E): Unit @ E = { f(); f() }
  > let rec len[A](xs: List[A]): Int32 = xs match { case Nil => 0 case Cons(_, t) => 1 + len(t) }
  > let total = {
  >   let n = apply(fn(v) => v + 1, 41)
  >   let m = len(Cons(n, Cons(n, Nil)))
  >   n + m
  > }
  > twice { echoln(show(total)) }
  > KEL
  $ cat > alpha_b.kel <<'KEL'
  > let call[X, Y, Q](g: (X) => Y @ Q, y: X): Y @ Q = g(y)
  > let double[Rw](h: () => Unit @ Rw): Unit @ Rw = { h(); h() }
  > let rec count[T](ys: List[T]): Int32 = ys match { case Nil => 0 case Cons(_, rest) => 1 + count(rest) }
  > let sum_ = {
  >   let a = call(fn(w) => w + 1, 41)
  >   let b = count(Cons(a, Cons(a, Nil)))
  >   a + b
  > }
  > double { echoln(show(sum_)) }
  > KEL
  $ inv alpha_a.kel alpha_b.kel
  same: exit 0
  $ cat alpha_a.kel.out
  44
  44

§18.1 のフィールドの省略記法(punning)。{a,} の a はラベルと変数を兼ねるので、{a = a,} の形に展開してから、
変数の側の名前だけを b に変える:

  $ cat > alphapun_a.kel <<'KEL'
  > let a = 1
  > let r = {a,}
  > echoln(show(r.a))
  > KEL
  $ cat > alphapun_b.kel <<'KEL'
  > let b = 1
  > let r = {a = b}
  > echoln(show(r.a))
  > KEL
  $ inv alphapun_a.kel alphapun_b.kel
  same: exit 0

§18.2 依存のない宣言の並べ替え。型、関数、値の宣言を、参照の向きを保たずに入れ替える。
式文は動かさない:

  $ cat > reorder_a.kel <<'KEL'
  > newtype Shape = Circle(Float64) | Square(Float64)
  > let area(s: Shape): Float64 = s match { case Circle(r) => r * r * 3.0 case Square(a) => a * a }
  > let unit_sq = Square(1.0)
  > let label = "area"
  > echoln(label + " " + show(area(unit_sq)))
  > KEL
  $ cat > reorder_b.kel <<'KEL'
  > let label = "area"
  > newtype Shape = Circle(Float64) | Square(Float64)
  > let unit_sq = Square(1.0)
  > let area(s: Shape): Float64 = s match { case Circle(r) => r * r * 3.0 case Square(a) => a * a }
  > echoln(label + " " + show(area(unit_sq)))
  > KEL
  $ inv reorder_a.kel reorder_b.kel
  same: exit 0

§18.2。型の宣言は、間に値の宣言を挟んでも、後ろで宣言する型を参照できる(§6.4):

  $ cat > reordertype_a.kel <<'KEL'
  > type A = B
  > newtype B = B(Int32)
  > let x = 1
  > let y: A = B(x)
  > echoln("ok")
  > KEL
  $ cat > reordertype_b.kel <<'KEL'
  > type A = B
  > let x = 1
  > newtype B = B(Int32)
  > let y: A = B(x)
  > echoln("ok")
  > KEL
  $ inv reordertype_a.kel reordertype_b.kel
  same: exit 0

§18.2 の再帰群の中の順序。型注釈のない f が、後ろに書いた、閉じた行を持つ g を呼ぶ。
再帰群のシグネチャを先に置くので、どちらの順序でも受理する:

  $ cat > reorderrec_a.kel <<'KEL'
  > let rec f() = { println("a"); g() }
  > and g(): Unit @ {} = ()
  > with_stdout(f)
  > KEL
  $ cat > reorderrec_b.kel <<'KEL'
  > let rec g(): Unit @ {} = ()
  > and f() = { println("a"); g() }
  > with_stdout(f)
  > KEL
  $ inv reorderrec_a.kel reorderrec_b.kel
  same: exit 0

再帰群の束縛の順序。f[A] の本体が、g[A] の型パラメータを f の A に決める。
g は完全なシグネチャを持つので、群の中からも一般化した型で参照され、f を先に書いても後に書いても受理される(§6.3):

  $ cat > reorderrectp_a.kel <<'KEL'
  > let rec f[A](x: A): Unit @ Print = { println("f"); g(x) }
  > and g[A](x: A): Unit @ {} = ()
  > with_stdout(fn() => f(1))
  > KEL
  $ cat > reorderrectp_b.kel <<'KEL'
  > let rec g[A](x: A): Unit @ {} = ()
  > and f[A](x: A): Unit @ Print = { println("f"); g(x) }
  > with_stdout(fn() => f(1))
  > KEL
  $ inv reorderrectp_a.kel reorderrectp_b.kel
  same: exit 0

§18.2 が挙げる、受理が順序で変わる例。§18.2 は受理を保証しない。2 つの宣言は互いを参照しないが、一般化しない束縛 r を共有する。
a の宣言(r(1))を先に書くと、その宣言の終わりの既定化で r の型が (Int32) => Int32 に決まり(§4.2)、b の宣言が型エラーになる:

  $ cat > weakorder_a.kel <<'KEL'
  > let idf[A](x: A): A = x
  > let r = idf(fn(y) => y)
  > let a = r(1)
  > let b: Int64 = r(2)
  > echoln(show(a) + show(b))
  > KEL
  $ cat > weakorder_b.kel <<'KEL'
  > let idf[A](x: A): A = x
  > let r = idf(fn(y) => y)
  > let b: Int64 = r(2)
  > let a = r(1)
  > echoln(show(a) + show(b))
  > KEL
  $ inv weakorder_a.kel weakorder_b.kel
  differ: exit 1 / 0

§18.2 の条件 1 が除く形。1 つ目の組(a と b)では、f が後ろの値 g を参照するので、v と g をどちらの順に並べても型エラーになる(§6.4)。
2 つ目の組(c と d)では、v の初期化式が、値束縛 k の初期化式と use の本体をたどった先で、インスタンスを使う:

  $ cat > reorderindirect_a.kel <<'KEL'
  > let f(): Int32 = g()
  > let v: Int32 = f()
  > let g(): Int32 @ {} = 42
  > echoln(show(v))
  > KEL
  $ cat > reorderindirect_b.kel <<'KEL'
  > let f(): Int32 = g()
  > let g(): Int32 @ {} = 42
  > let v: Int32 = f()
  > echoln(show(v))
  > KEL
  $ inv reorderindirect_a.kel reorderindirect_b.kel
  same: exit 1
  $ cat > reorderindirect_c.kel <<'KEL'
  > newtype L(String)
  > type class R[A] { val r: (A) => String }
  > let use(x: L): String = r(x)
  > let k = use
  > let v: String = k(L("a"))
  > type instance R[L] { let r(x) = x match { case L(s) => s } }
  > echoln(v)
  > KEL
  $ cat > reorderindirect_d.kel <<'KEL'
  > newtype L(String)
  > type class R[A] { val r: (A) => String }
  > let use(x: L): String = r(x)
  > let k = use
  > type instance R[L] { let r(x) = x match { case L(s) => s } }
  > let v: String = k(L("a"))
  > echoln(v)
  > KEL
  $ inv reorderindirect_c.kel reorderindirect_d.kel
  differ: exit 3 / 0

§18.2 の条件 1 が、インスタンス宣言について入れ替えの対象から外す形。
v の初期化式は、use の本体のメソッド呼び出しを通してインスタンスを使うので、インスタンス宣言と入れ替えられない:

  $ cat > reorderinst_a.kel <<'KEL'
  > newtype L(String)
  > type class R[A] { val r: (A) => String }
  > let use(x: L): String = r(x)
  > let v: String = use(L("a"))
  > type instance R[L] { let r(x) = x match { case L(s) => s } }
  > echoln(v)
  > KEL
  $ cat > reorderinst_b.kel <<'KEL'
  > newtype L(String)
  > type class R[A] { val r: (A) => String }
  > let use(x: L): String = r(x)
  > type instance R[L] { let r(x) = x match { case L(s) => s } }
  > let v: String = use(L("a"))
  > echoln(v)
  > KEL
  $ inv reorderinst_a.kel reorderinst_b.kel
  differ: exit 3 / 0

§18.2 が対象にしない、ブロックの最後の文。最後の文の値がブロックの値になる(§5.4):

  $ cat > reorderlast_a.kel <<'KEL'
  > let v: Int32 = { let g(n: Int32): Int32 = n; 5 }
  > echoln(show(v))
  > KEL
  $ cat > reorderlast_b.kel <<'KEL'
  > let v: Int32 = { 5; let g(n: Int32): Int32 = n }
  > echoln(show(v))
  > KEL
  $ inv reorderlast_a.kel reorderlast_b.kel
  differ: exit 0 / 1

§18.3 ラベルの順序。レコード型、レコードのパターン、構造的ヴァリアント型で入れ替える。レコード式のフィールドも入れ替えているが、その入れ替えは §18.3 の変換に含まれない。この例では結果が変わらない:

  $ cat > label_a.kel <<'KEL'
  > let p: {x: Int32, y: String} = {x = 1, y = "s"}
  > let f[R](r: {x: Int32, y: String extends R}): String = r.y + show(r.x)
  > let v: #A(Int32) | #B = #A(1)
  > let {x, y} = {x = 1, y = 2}
  > echoln(f(p) + show(x + y) + (v match { case #A(n) => show(n) case #B => "b" }))
  > KEL
  $ cat > label_b.kel <<'KEL'
  > let p: {y: String, x: Int32} = {y = "s", x = 1}
  > let f[R](r: {y: String, x: Int32 extends R}): String = r.y + show(r.x)
  > let v: #B | #A(Int32) = #A(1)
  > let {y, x} = {x = 1, y = 2}
  > echoln(f(p) + show(x + y) + (v match { case #A(n) => show(n) case #B => "b" }))
  > KEL
  $ inv label_a.kel label_b.kel
  same: exit 0
  $ cat label_a.kel.out
  s131

コンストラクタの名前付き引数の順序の入れ替えは、§18.3 の変換に含まれない。引数の式がエフェクトを起こさないこの例では、結果が変わらない:

  $ cat > labelnamed_a.kel <<'KEL'
  > newtype P = P(a: Int32, b: String)
  > let p = P(a = 1, b = "x")
  > echoln(p match { case P(a, b) => b + show(a) })
  > KEL
  $ cat > labelnamed_b.kel <<'KEL'
  > newtype P = P(a: Int32, b: String)
  > let p = P(b = "x", a = 1)
  > echoln(p match { case P(a, b) => b + show(a) })
  > KEL
  $ inv labelnamed_a.kel labelnamed_b.kel
  same: exit 0

§18.3 のエフェクト行のラベルの順序。同じ操作名を持つ 2 つのエフェクトは、行に書いた順序では選ばれず、修飾が必要である。
そのため、どちらの順序でも型検査に通らない:

  $ cat > labelrow_a.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let q(): Int32 @ {A, B} = perform ask()
  > let r = ((q() handle { case A.ask() => resume(1) }) handle { case B.ask() => resume(2) })
  > echoln(show(r))
  > KEL
  $ cat > labelrow_b.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let q(): Int32 @ {B, A} = perform ask()
  > let r = ((q() handle { case A.ask() => resume(1) }) handle { case B.ask() => resume(2) })
  > echoln(show(r))
  > KEL
  $ inv labelrow_a.kel labelrow_b.kel
  same: exit 1

§18.3 が対象にしない形。レコード式に書いたフィールドの順序は、評価の順序を決める(§7.2)。
フィールドの式がエフェクトを起こすと、出力が変わる:

  $ cat > evalorder_a.kel <<'KEL'
  > let n(s: String): Int32 @ Console = { echo(s); 1 }
  > let p = {x = n("x"), y = n("y")}
  > echoln("")
  > KEL
  $ cat > evalorder_b.kel <<'KEL'
  > let n(s: String): Int32 @ Console = { echo(s); 1 }
  > let p = {y = n("y"), x = n("x")}
  > echoln("")
  > KEL
  $ inv evalorder_a.kel evalorder_b.kel
  differ: exit 0 / 0
  $ cat evalorder_a.kel.out evalorder_b.kel.out
  xy
  yx

§18.4 型エイリアスへの置換。
値束縛の注釈に書いた矢印をエイリアスに置き換えても、@ Console の文脈から呼び出せる:

  $ cat > alias_a.kel <<'KEL'
  > let k: (Int32) => Int32 = fn(x) => x
  > let use(): Int32 @ Console = k(1)
  > echoln(show(use()))
  > KEL
  $ cat > alias_b.kel <<'KEL'
  > type F = (Int32) => Int32
  > let k: F = fn(x) => x
  > let use(): Int32 @ Console = k(1)
  > echoln(show(use()))
  > KEL
  $ inv alias_a.kel alias_b.kel
  same: exit 0

§18.4。エフェクト行のエイリアスと、行を受け取る型パラメータを持つエイリアス:

  $ cat > aliasrow_a.kel <<'KEL'
  > let f(): Unit @ {Print, Console} = { println("p"); echoln("c") }
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > let run_cb[E](c: Cb[E]): Unit @ E = c match { case Cb(g) => g() }
  > with_stdout(f)
  > run_cb(Cb(fn() => echoln("cb")))
  > KEL
  $ cat > aliasrow_b.kel <<'KEL'
  > type Out: EffectRow = {Print, Console}
  > type Fn[E: EffectRow] = () => Unit @ E
  > let f(): Unit @ Out = { println("p"); echoln("c") }
  > newtype Cb[E: EffectRow] = Cb(Fn[E])
  > let run_cb[E](c: Cb[E]): Unit @ E = c match { case Cb(g) => g() }
  > with_stdout(f)
  > run_cb(Cb(fn() => echoln("cb")))
  > KEL
  $ inv aliasrow_a.kel aliasrow_b.kel
  same: exit 0

§18.4。型宣言のグループの中では、後ろで宣言するエイリアスに {} を渡す位置も置き換えられる。
処理系は {} を、エイリアスのパラメータに書いたカインドの注釈(E: EffectRow)に従って、空のエフェクト行と解釈する(§3.2):

  $ cat > aliasfwd_a.kel <<'KEL'
  > newtype Box = Box(() => Unit @ {})
  > type Use = (Int32) => Unit @ {}
  > let u: Use = fn(x) => ()
  > Box(fn() => u(1)) match { case Box(g) => g() }
  > echoln("ok")
  > KEL
  $ cat > aliasfwd_b.kel <<'KEL'
  > newtype Box = Box(Th[{}])
  > type Use = A[{}]
  > type Th[E: EffectRow] = () => Unit @ E
  > type A[E: EffectRow] = (Int32) => Unit @ E
  > let u: Use = fn(x) => ()
  > Box(fn() => u(1)) match { case Box(g) => g() }
  > echoln("ok")
  > KEL
  $ inv aliasfwd_a.kel aliasfwd_b.kel
  same: exit 0

注釈を書かないパラメータのカインドは、本体で @ の右に使っていても Type である(§3.2)。
注釈のない Th と A は、宣言が型エラーになるので、この形には置き換えられない:

  $ cat > aliasfwdtype.kel <<'KEL'
  > newtype Box = Box(Th[{}])
  > type Use = A[{}]
  > type Th[E] = () => Unit @ E
  > type A[E] = (Int32) => Unit @ E
  > let u: Use = fn(x) => ()
  > Box(fn() => u(1)) match { case Box(g) => g() }
  > echoln("ok")
  > KEL
  $ inv aliasfwd_a.kel aliasfwdtype.kel
  differ: exit 0 / 1
  $ diktor --type-check aliasfwdtype.kel | grep 型エラー
  ! aliasfwdtype.kel:3:27: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)

§18.4 の例外のうち、pub のない値束縛で注釈の先頭に書いた矢印。この位置で省略した @ は、本体からの推論を表す。
エイリアスの本体の矢印で省略した @ は @ {} を表すので、置き換えると型が変わる:

  $ cat > aliasouter_a.kel <<'KEL'
  > let k: (Int32) => Int32 = fn(x) => { echoln("k"); x }
  > echoln(show(k(1)))
  > KEL
  $ cat > aliasouter_b.kel <<'KEL'
  > type F = (Int32) => Int32
  > let k: F = fn(x) => { echoln("k"); x }
  > echoln(show(k(1)))
  > KEL
  $ inv aliasouter_a.kel aliasouter_b.kel
  differ: exit 0 / 1

§18.4 の pub の宣言の注釈。入れ子の矢印に @ を求める規則(§15.2)は、注釈に書いたエイリアスの本体の矢印にも適用される。
そのため、矢印をエイリアスに置き換えても置き換えなくても、どちらも拒否する:

  $ cat > aliaspub_a.kel <<'KEL'
  > pub let h(f: (Int32) => Int32): Int32 = f(1)
  > KEL
  $ cat > aliaspub_b.kel <<'KEL'
  > pub type F = (Int32) => Int32
  > pub let h(f: F): Int32 = f(1)
  > KEL
  $ inv aliaspub_a.kel aliaspub_b.kel
  same: exit 1

§18.4 の例外のうち、pub の宣言の注釈で @ を省略した矢印を持つエイリアス。pub の値束縛の注釈の先頭に直接書いた矢印では、@ を省略できる。
注釈の先頭がエイリアスのときは最も外側の矢印がなく、展開して現れる矢印も型引数に書いた矢印も入れ子の矢印なので、@ が必要である(§13.2、§15.2)。
どちらの省略も @ {} を表すが、受理するかどうかが変わる:

  $ cat > aliaspubhead_a.kel <<'KEL'
  > pub let k: (Int32) => Int32 = fn(x) => x + 1
  > echoln(show(k(1)))
  > KEL
  $ cat > aliaspubhead_b.kel <<'KEL'
  > type F = (Int32) => Int32
  > pub let k: F = fn(x) => x + 1
  > echoln(show(k(1)))
  > KEL
  $ cat > aliaspubhead_c.kel <<'KEL'
  > type Id[A] = A
  > pub let k: Id[(Int32) => Int32] = fn(x) => x + 1
  > echoln(show(k(1)))
  > KEL
  $ inv aliaspubhead_a.kel aliaspubhead_b.kel
  differ: exit 0 / 1
  $ inv aliaspubhead_a.kel aliaspubhead_c.kel
  differ: exit 0 / 1

§18.4 の例外のうち、インスタンスの対象。
対象は型構成子に限る(§12.2)ので、エイリアスに置き換えられない:

  $ cat > aliasinst.kel <<'KEL'
  > newtype Seq[A] = Empty | More(A, Seq[A])
  > type S = Seq[Int32]
  > type class Size[A] { val size: (A) => Int32 }
  > type instance Size[S] { let size(x) = 0 }
  > KEL
  $ diktor --type-check aliasinst.kel
  ! aliasinst.kel:4:1: 型エラー: 未知の型構成子: S
  [1]

§18.5 対話的な実行で受理しなかった入力。型エラー、実行時エラー、構文エラーになる入力を間に挟んでも、受理した入力の表示は変わらない。
2 つの出力の差分は、追加された行(+)だけである。
追加されるのは、失敗した入力の診断と、実行時エラーになるまでに書いた出力 half である:

  $ cat > repl_a.txt <<'KEL'
  > let idf[A](x: A): A = x
  > let g = idf(fn(y) => y)
  > newtype N = N(Int32)
  > g(N(1))
  > N(2)
  > let h = g
  > KEL
  $ cat > repl_b.txt <<'KEL'
  > let idf[A](x: A): A = x
  > let bad1: Int32 = "s"
  > let g = idf(fn(y) => y)
  > let bad2 = { let w = g(true); 1 / 0 }
  > newtype N = N(Int32)
  > let bad3 = { newtype M = M(Int32); 1 }
  > type instance Show[N] { let show(x) = "n" }; let bad4 = 1 / 0
  > g(N(1))
  > echoln("half"); let bad5 = 1 / 0
  > N(2)
  > let h = g
  > KEL
  $ diktor --repl < repl_a.txt > repl_a.out
  $ diktor --repl < repl_b.txt > repl_b.out
  $ diff repl_a.out repl_b.out | grep '^[<>]' | sed 's/^>/+/; s/^</-/'
  + ! <stdin>:2:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と String)
  + 実行時エラー: ゼロ除算です
  + <stdin>:6:14: 構文エラー: この宣言はブロック内では使えません(let / let rec / 式のみ)
  + 実行時エラー: ゼロ除算です
  + half
  + 実行時エラー: ゼロ除算です

以下は、順序によって受理や結果が変わる組と、どちらの順序も拒否される組である。処理系のいまの振る舞いを記録する。
2 つ以上のエフェクトが宣言する操作名は、どの位置でも修飾を求める(§13.3)ので、
そのような操作名を修飾しない perform で使う組は、どちらの順序も拒否される。修飾した形の組は、このファイルの末尾にある。
行の決まっていない関数は、最初の使用で行が決まる(§13.2 の制限)。

修飾しない perform op() と、修飾した perform A.op() を並べたレコード式。フィールドの順序によらず拒否する:

  $ cat > ordfield_op_a.kel <<'KEL'
  > effect A = { op: () => Unit }
  > effect B = { op: () => Unit }
  > let h = fn() => {
  >   let p = {a = perform A.op(), b = perform op()}
  >   ()
  > }
  > KEL
  $ cat > ordfield_op_b.kel <<'KEL'
  > effect A = { op: () => Unit }
  > effect B = { op: () => Unit }
  > let h = fn() => {
  >   let p = {b = perform op(), a = perform A.op()}
  >   ()
  > }
  > KEL
  $ inv ordfield_op_a.kel ordfield_op_b.kel
  same: exit 1

レコード式のフィールドの順序で、受理が変わる。型変数 T が、先に検査したフィールドの型に決まる:

  $ cat > ordfield_tp_a.kel <<'KEL'
  > let two[T](r: {a: T, b: T}): Unit = ()
  > let mkp(): () => Int32 = fn() => 1
  > let b(): Int32 @ Console = { echo("b"); 2 }
  > two({a = b, b = mkp()})
  > KEL
  $ cat > ordfield_tp_b.kel <<'KEL'
  > let two[T](r: {a: T, b: T}): Unit = ()
  > let mkp(): () => Int32 = fn() => 1
  > let b(): Int32 @ Console = { echo("b"); 2 }
  > two({b = mkp(), a = b})
  > KEL
  $ inv ordfield_tp_a.kel ordfield_tp_b.kel
  differ: exit 0 / 1

修飾しない perform op() が、行を共有する 3 つの無名関数の 1 つにある形。フィールドの順序によらず拒否する:

  $ cat > ordfield_res_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let three[T](r: {a: T, b: T, c: T}): T = r.b
  > let go(): String @ {A, B} = {
  >   let k = three({a = fn() => perform A.op(), b = fn() => perform op(), c = fn() => perform B.op()})
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordfield_res_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let three[T](r: {a: T, b: T, c: T}): T = r.b
  > let go(): String @ {A, B} = {
  >   let k = three({c = fn() => perform B.op(), b = fn() => perform op(), a = fn() => perform A.op()})
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordfield_res_a.kel ordfield_res_b.kel
  same: exit 1

隣り合う 2 つの文の順序で、受理が変わる。2 つの文は互いを参照しないが、行を注釈していない再帰群の関数 f を共有する:

  $ cat > ordstmt_row_a.kel <<'KEL'
  > let rec f(): Unit = ()
  > and h(r: {k: () => Unit}): Unit = {
  >   let a = f()
  >   let b = Cons(f, Cons(r.k, Nil))
  >   echoln("x")
  > }
  > h({k = fn() => ()})
  > KEL
  $ cat > ordstmt_row_b.kel <<'KEL'
  > let rec f(): Unit = ()
  > and h(r: {k: () => Unit}): Unit = {
  >   let b = Cons(f, Cons(r.k, Nil))
  >   let a = f()
  >   echoln("x")
  > }
  > h({k = fn() => ()})
  > KEL
  $ inv ordstmt_row_a.kel ordstmt_row_b.kel
  differ: exit 1 / 0

型を注釈していない引数を取る関数 f を共有する形:

  $ cat > ordstmt_arg_a.kel <<'KEL'
  > let c(): Unit @ Console = echoln("c")
  > let rec f(k): Unit = ()
  > and h(r: {k: () => Unit}): Unit = {
  >   let a = f(r.k)
  >   let b = f(c)
  >   echoln("x")
  > }
  > h({k = fn() => ()})
  > KEL
  $ cat > ordstmt_arg_b.kel <<'KEL'
  > let c(): Unit @ Console = echoln("c")
  > let rec f(k): Unit = ()
  > and h(r: {k: () => Unit}): Unit = {
  >   let b = f(c)
  >   let a = f(r.k)
  >   echoln("x")
  > }
  > h({k = fn() => ()})
  > KEL
  $ inv ordstmt_arg_a.kel ordstmt_arg_b.kel
  differ: exit 1 / 0

修飾しない操作名を使う文と、修飾した操作名を使う文の順序。行を注釈していない関数の本体でも、順序によらず拒否する:

  $ cat > ordstmt_op_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go() = {
  >   let x = if false then perform A.op() else "s"
  >   let y = if false then perform op() else "t"
  >   x + y
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_op_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go() = {
  >   let y = if false then perform op() else "t"
  >   let x = if false then perform A.op() else "s"
  >   x + y
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_op_a.kel ordstmt_op_b.kel
  same: exit 1

行を注釈した関数の中の、無名関数の本体でも同じである:

  $ cat > ordstmt_lam_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go(): String @ {A, B} = {
  >   let k = fn() => {
  >     let x = if false then perform A.op() else "s"
  >     let y = if false then perform op() else "t"
  >     x + y
  >   }
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_lam_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go(): String @ {A, B} = {
  >   let k = fn() => {
  >     let y = if false then perform op() else "t"
  >     let x = if false then perform A.op() else "s"
  >     x + y
  >   }
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_lam_a.kel ordstmt_lam_b.kel
  same: exit 1

同じ操作節の中で、resume の結果を行の違う 2 つの文脈に置く形:

  $ cat > ordstmt_resume_a.kel <<'KEL'
  > effect A = { op: () => Unit }
  > let need(f: () => Unit @ Console): Unit = ()
  > let needr(r: {k: () => Unit}): Unit = ()
  > ({ perform op(); fn() => () } handle { case op() => {
  >     let a = if false then needr({k = resume(())}) else ()
  >     let b = if false then need(resume(())) else ()
  >     fn() => ()
  > } })
  > echoln("x")
  > KEL
  $ cat > ordstmt_resume_b.kel <<'KEL'
  > effect A = { op: () => Unit }
  > let need(f: () => Unit @ Console): Unit = ()
  > let needr(r: {k: () => Unit}): Unit = ()
  > ({ perform op(); fn() => () } handle { case op() => {
  >     let b = if false then need(resume(())) else ()
  >     let a = if false then needr({k = resume(())}) else ()
  >     fn() => ()
  > } })
  > echoln("x")
  > KEL
  $ inv ordstmt_resume_a.kel ordstmt_resume_b.kel
  differ: exit 0 / 1

match の節のパターンの変数を、行の違う 2 つの文脈から使う形:

  $ cat > ordstmt_patvar_a.kel <<'KEL'
  > let c(): Unit @ Console = echoln("c")
  > let idf[A](x: A): A = x
  > let r: {k: () => Unit} = {k = fn() => ()}
  > idf(fn(g) => ()) match { case k => {
  >   let a = k(r.k)
  >   let b = k(c)
  >   echoln("x")
  > } }
  > KEL
  $ cat > ordstmt_patvar_b.kel <<'KEL'
  > let c(): Unit @ Console = echoln("c")
  > let idf[A](x: A): A = x
  > let r: {k: () => Unit} = {k = fn() => ()}
  > idf(fn(g) => ()) match { case k => {
  >   let b = k(c)
  >   let a = k(r.k)
  >   echoln("x")
  > } }
  > KEL
  $ inv ordstmt_patvar_a.kel ordstmt_patvar_b.kel
  differ: exit 1 / 0

入れ替える 2 つの文が、引数 q の行を決める形。
修飾しない op は、q の行がどの順序で決まっても拒否する:

  $ cat > ordstmt_res_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mk(): () => String @ {A} = fn() => "m"
  > let f(q) = {
  >   let x = (fn() => { q(); perform B.op() }, fn() => { q(); perform op() })
  >   let y = same(q, mk())
  >   x
  > }
  > let (l2, l3) = f(fn() => "q")
  > echoln((l3() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_res_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mk(): () => String @ {A} = fn() => "m"
  > let f(q) = {
  >   let y = same(q, mk())
  >   let x = (fn() => { q(); perform B.op() }, fn() => { q(); perform op() })
  >   x
  > }
  > let (l2, l3) = f(fn() => "q")
  > echoln((l3() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_res_a.kel ordstmt_res_b.kel
  same: exit 1

修飾しない perform が、入れ替える 2 つの文より後ろの宣言にある形でも、同じく拒否する:

  $ cat > ordstmt_res2_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mkA(): () => String @ {A} = fn() => "a"
  > let mkB(): () => String @ {B} = fn() => "b"
  > let idf[T](x: T): T = x
  > let hf = idf(fn(d) => d)
  > let x() = { let h = hf(???); same(h, mkA()) }
  > let y() = { let h = hf(???); same(h, mkB()) }
  > let z() = fn() => { hf(fn() => "d")(); perform op() }
  > let l = z()
  > echoln((l() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_res2_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mkA(): () => String @ {A} = fn() => "a"
  > let mkB(): () => String @ {B} = fn() => "b"
  > let idf[T](x: T): T = x
  > let hf = idf(fn(d) => d)
  > let y() = { let h = hf(???); same(h, mkB()) }
  > let x() = { let h = hf(???); same(h, mkA()) }
  > let z() = fn() => { hf(fn() => "d")(); perform op() }
  > let l = z()
  > echoln((l() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_res2_a.kel ordstmt_res2_b.kel
  same: exit 1

再帰群の束縛の順序で、受理が変わる。型パラメータを持たない群でも起きる。行を注釈していない束縛 g を、行の違う 2 つの束縛が呼ぶ:

  $ cat > ordrec_row_a.kel <<'KEL'
  > let rec g(n: Int32): Int32 = n
  > and f1(n): Int32 @ {} = g(n)
  > and f2(n): Int32 @ Console = { echoln("x"); g(n) }
  > echoln(show(f1(1) + f2(2)))
  > KEL
  $ cat > ordrec_row_b.kel <<'KEL'
  > let rec g(n: Int32): Int32 = n
  > and f2(n): Int32 @ Console = { echoln("x"); g(n) }
  > and f1(n): Int32 @ {} = g(n)
  > echoln(show(f1(1) + f2(2)))
  > KEL
  $ inv ordrec_row_a.kel ordrec_row_b.kel
  differ: exit 0 / 1

再帰群の 1 つの束縛に、修飾しない perform op() がある形。束縛の順序によらず拒否する:

  $ cat > ordrec_res_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let idf[T](x: T): T = x
  > let r = idf(fn(k) => k)
  > let rec f1(n: Int32): Unit @ {} = { let u = r(fn() => perform A.op()); () }
  > and f2(n: Int32): (() => String @ {A, B}) @ {} = { let u = r(fn() => perform op()); u }
  > and f3(n: Int32): Unit @ {} = { let u = r(fn() => perform B.op()); () }
  > let go(): String @ {A, B} = f2(1)()
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordrec_res_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let idf[T](x: T): T = x
  > let r = idf(fn(k) => k)
  > let rec f3(n: Int32): Unit @ {} = { let u = r(fn() => perform B.op()); () }
  > and f2(n: Int32): (() => String @ {A, B}) @ {} = { let u = r(fn() => perform op()); u }
  > and f1(n: Int32): Unit @ {} = { let u = r(fn() => perform A.op()); () }
  > let go(): String @ {A, B} = f2(1)()
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordrec_res_a.kel ordrec_res_b.kel
  same: exit 1

再帰群の束縛の順序で、どちらも受理され、結果が変わる。§18.2 の再帰群の除外に当たる形で、群の束縛 f が、完全なシグネチャを持たない同じ群の束縛 g を参照する。
g への参照は、前にある束縛からは単相で、後ろにある束縛からは具体化される(§6.3)ので、g を先に書くと w と v の型がつながらず、v が Int32 に決まる:

  $ cat > ordrec_tp_a.kel <<'KEL'
  > let rec g[T](x: T): T = x
  > and f(w, v) = { g(w); g(v) }
  > echoln(show(f(1i64, 2147483647) + 1))
  > KEL
  $ cat > ordrec_tp_b.kel <<'KEL'
  > let rec f(w, v) = { g(w); g(v) }
  > and g[T](x: T): T = x
  > echoln(show(f(1i64, 2147483647) + 1))
  > KEL
  $ inv ordrec_tp_a.kel ordrec_tp_b.kel
  differ: exit 0 / 0

再帰群は同じ名前を 2 回束縛できない(§6.3)。どちらの順序も型エラーになる:

  $ cat > ordrec_dup_a.kel <<'KEL'
  > let rec f(x) = 1
  > and f(x) = 2
  > echoln(show(f(1)))
  > KEL
  $ cat > ordrec_dup_b.kel <<'KEL'
  > let rec f(x) = 2
  > and f(x) = 1
  > echoln(show(f(1)))
  > KEL
  $ inv ordrec_dup_a.kel ordrec_dup_b.kel
  same: exit 1

インスタンス宣言を含む module と、そのインスタンスを使う値束縛の順序。使用が先になると、インスタンスが実体を持つ前に使うので、実行時エラーになる:

  $ cat > ordstmt_modinst_a.kel <<'KEL'
  > newtype V = MkV
  > type class K2[A] { val mkk: () => A
  >   val nmk: (A) => String }
  > type instance K2[Int32] { let mkk() = 32
  >   let nmk(x) = "i32" }
  > let pick[A](x: A, y: A): A = x
  > module M { type instance K2[V] { let mkk() = MkV
  >    let nmk(v) = "V" } }
  > let q = nmk(MkV)
  > echoln(q)
  > KEL
  $ cat > ordstmt_modinst_b.kel <<'KEL'
  > newtype V = MkV
  > type class K2[A] { val mkk: () => A
  >   val nmk: (A) => String }
  > type instance K2[Int32] { let mkk() = 32
  >   let nmk(x) = "i32" }
  > let pick[A](x: A, y: A): A = x
  > let q = nmk(MkV)
  > module M { type instance K2[V] { let mkk() = MkV
  >    let nmk(v) = "V" } }
  > echoln(q)
  > KEL
  $ inv ordstmt_modinst_a.kel ordstmt_modinst_b.kel
  differ: exit 0 / 3

修飾しない perform op() を含む組は、修飾すれば、どちらの順序でも受理され、結果も同じになる:

  $ cat > ordfield_opq_a.kel <<'KEL'
  > effect A = { op: () => Unit }
  > effect B = { op: () => Unit }
  > let h = fn() => {
  >   let p = {a = perform A.op(), b = perform B.op()}
  >   ()
  > }
  > KEL
  $ cat > ordfield_opq_b.kel <<'KEL'
  > effect A = { op: () => Unit }
  > effect B = { op: () => Unit }
  > let h = fn() => {
  >   let p = {b = perform B.op(), a = perform A.op()}
  >   ()
  > }
  > KEL
  $ inv ordfield_opq_a.kel ordfield_opq_b.kel
  same: exit 0
  $ cat > ordfield_resq_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let three[T](r: {a: T, b: T, c: T}): T = r.b
  > let go(): String @ {A, B} = {
  >   let k = three({a = fn() => perform A.op(), b = fn() => perform B.op(), c = fn() => perform B.op()})
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordfield_resq_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let three[T](r: {a: T, b: T, c: T}): T = r.b
  > let go(): String @ {A, B} = {
  >   let k = three({c = fn() => perform B.op(), b = fn() => perform B.op(), a = fn() => perform A.op()})
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordfield_resq_a.kel ordfield_resq_b.kel
  same: exit 0
  $ cat > ordstmt_opq_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go() = {
  >   let x = if false then perform A.op() else "s"
  >   let y = if false then perform B.op() else "t"
  >   x + y
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_opq_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go() = {
  >   let y = if false then perform B.op() else "t"
  >   let x = if false then perform A.op() else "s"
  >   x + y
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_opq_a.kel ordstmt_opq_b.kel
  same: exit 0
  $ cat > ordstmt_lamq_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go(): String @ {A, B} = {
  >   let k = fn() => {
  >     let x = if false then perform A.op() else "s"
  >     let y = if false then perform B.op() else "t"
  >     x + y
  >   }
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_lamq_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let go(): String @ {A, B} = {
  >   let k = fn() => {
  >     let y = if false then perform B.op() else "t"
  >     let x = if false then perform A.op() else "s"
  >     x + y
  >   }
  >   k()
  > }
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_lamq_a.kel ordstmt_lamq_b.kel
  same: exit 0
  $ cat > ordstmt_resq_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mk(): () => String @ {A} = fn() => "m"
  > let f(q) = {
  >   let x = (fn() => { q(); perform B.op() }, fn() => { q(); perform B.op() })
  >   let y = same(q, mk())
  >   x
  > }
  > let (l2, l3) = f(fn() => "q")
  > echoln((l3() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_resq_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mk(): () => String @ {A} = fn() => "m"
  > let f(q) = {
  >   let y = same(q, mk())
  >   let x = (fn() => { q(); perform B.op() }, fn() => { q(); perform B.op() })
  >   x
  > }
  > let (l2, l3) = f(fn() => "q")
  > echoln((l3() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_resq_a.kel ordstmt_resq_b.kel
  same: exit 0
  $ cat > ordstmt_res2q_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mkA(): () => String @ {A} = fn() => "a"
  > let mkB(): () => String @ {B} = fn() => "b"
  > let idf[T](x: T): T = x
  > let hf = idf(fn(d) => d)
  > let x() = { let h = hf(???); same(h, mkA()) }
  > let y() = { let h = hf(???); same(h, mkB()) }
  > let z() = fn() => { hf(fn() => "d")(); perform B.op() }
  > let l = z()
  > echoln((l() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordstmt_res2q_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mkA(): () => String @ {A} = fn() => "a"
  > let mkB(): () => String @ {B} = fn() => "b"
  > let idf[T](x: T): T = x
  > let hf = idf(fn(d) => d)
  > let y() = { let h = hf(???); same(h, mkB()) }
  > let x() = { let h = hf(???); same(h, mkA()) }
  > let z() = fn() => { hf(fn() => "d")(); perform B.op() }
  > let l = z()
  > echoln((l() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordstmt_res2q_a.kel ordstmt_res2q_b.kel
  same: exit 0
  $ cat > ordrec_resq_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let idf[T](x: T): T = x
  > let r = idf(fn(k) => k)
  > let rec f1(n: Int32): Unit @ {} = { let u = r(fn() => perform A.op()); () }
  > and f2(n: Int32): (() => String @ {A, B}) @ {} = { let u = r(fn() => perform B.op()); u }
  > and f3(n: Int32): Unit @ {} = { let u = r(fn() => perform B.op()); () }
  > let go(): String @ {A, B} = f2(1)()
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > ordrec_resq_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let idf[T](x: T): T = x
  > let r = idf(fn(k) => k)
  > let rec f3(n: Int32): Unit @ {} = { let u = r(fn() => perform B.op()); () }
  > and f2(n: Int32): (() => String @ {A, B}) @ {} = { let u = r(fn() => perform B.op()); u }
  > and f1(n: Int32): Unit @ {} = { let u = r(fn() => perform A.op()); () }
  > let go(): String @ {A, B} = f2(1)()
  > echoln((go() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv ordrec_resq_a.kel ordrec_resq_b.kel
  same: exit 0

評価されない perform を含む 2 つの文(opdead)と、関数束縛 2 つ(opclosed)を入れ替えても、
修飾しない操作名の指す先が黙って変わることはない。どちらの順序も拒否する:

  $ cat > opdead_a.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let f() = {
  >   if false then perform A.ask() else 0
  >   let n = perform ask()
  >   if false then perform B.ask() else 0
  >   n
  > }
  > let res = f() handle { case A.ask() => resume(1) } handle { case B.ask() => resume(2) }
  > echoln(show(res))
  > KEL
  $ cat > opdead_b.kel <<'KEL'
  > effect A = { ask: () => Int32 }
  > effect B = { ask: () => Int32 }
  > let f() = {
  >   if false then perform B.ask() else 0
  >   let n = perform ask()
  >   if false then perform A.ask() else 0
  >   n
  > }
  > let res = f() handle { case A.ask() => resume(1) } handle { case B.ask() => resume(2) }
  > echoln(show(res))
  > KEL
  $ inv opdead_a.kel opdead_b.kel
  same: exit 1
  $ cat > opclosed_a.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mkA(): () => String @ {A} = fn() => "a"
  > let mkB(): () => String @ {B} = fn() => "b"
  > let idf[T](x: T): T = x
  > let hf = idf(fn(d) => d)
  > let x() = { let h = hf(???); same(h, mkA()) }
  > let y() = { let h = hf(???); same(h, mkB()) }
  > let l = hf(fn() => perform op())
  > echoln((l() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ cat > opclosed_b.kel <<'KEL'
  > effect A = { op: () => String }
  > effect B = { op: () => String }
  > let same[T](a: T, b: T): T = a
  > let mkA(): () => String @ {A} = fn() => "a"
  > let mkB(): () => String @ {B} = fn() => "b"
  > let idf[T](x: T): T = x
  > let hf = idf(fn(d) => d)
  > let y() = { let h = hf(???); same(h, mkB()) }
  > let x() = { let h = hf(???); same(h, mkA()) }
  > let l = hf(fn() => perform op())
  > echoln((l() handle { case A.op() => resume("A") }) handle { case B.op() => resume("B") })
  > KEL
  $ inv opclosed_a.kel opclosed_b.kel
  same: exit 1

§18.1 の改名は、ほかの宣言を挟んだ参照も守る。use の本体の b は、2 つ前の宣言の b を指す。
間にある関数を b に改名すると、b はその関数を指すようになる。名前が重ならない c への改名なら、結果は変わらない:

  $ cat > renfwd_a.kel <<'KEL'
  > let b(x: Int32): Int32 @ {} = 1
  > let show(x: Int32): Int32 @ {} = 2
  > let use(): Int32 @ {} = b(1)
  > echoln(Show.show(use()))
  > KEL
  $ cat > renfwd_b.kel <<'KEL'
  > let b(x: Int32): Int32 @ {} = 1
  > let b(x: Int32): Int32 @ {} = 2
  > let use(): Int32 @ {} = b(1)
  > echoln(Show.show(use()))
  > KEL
  $ cat > renfwd_c.kel <<'KEL'
  > let b(x: Int32): Int32 @ {} = 1
  > let c(x: Int32): Int32 @ {} = 2
  > let use(): Int32 @ {} = b(1)
  > echoln(Show.show(use()))
  > KEL
  $ inv renfwd_a.kel renfwd_b.kel
  differ: exit 0 / 0
  $ inv renfwd_a.kel renfwd_c.kel
  same: exit 0

§18.1 の保証は、受理されるプログラムについてのものである。同じ引数の並びで重なった名前を別の名前に変えると、拒否から受理に変わる:

  $ cat > rendup_a.kel <<'KEL'
  > let f(x: Int32, x: Int32): Int32 = 1
  > echoln(show(f(1, 2)))
  > KEL
  $ cat > rendup_b.kel <<'KEL'
  > let f(x: Int32, y: Int32): Int32 = 1
  > echoln(show(f(1, 2)))
  > KEL
  $ inv rendup_a.kel rendup_b.kel
  differ: exit 1 / 0

どの束縛も指していない名前へ、別の束縛を改名する形も、拒否から受理に変わる:

  $ cat > renfree_a.kel <<'KEL'
  > let f(x: Int32): Int32 = y
  > echoln(show(f(1)))
  > KEL
  $ cat > renfree_b.kel <<'KEL'
  > let f(y: Int32): Int32 = y
  > echoln(show(f(1)))
  > KEL
  $ inv renfree_a.kel renfree_b.kel
  differ: exit 1 / 0

§18.3 では、行やヴァリアント型の要素に書いた型エイリアスを、展開して現れるラベルの並びとして数える。
次の 2 組は、展開すると同じラベルになる要素を入れ替えるので、§18.3 の変換ではなく、受理が変わる:

  $ cat > labelheap_a.kel <<'KEL'
  > type H[h: Region]: EffectRow = {Heap[h]}
  > let f[a, b](r: Ref[a, Int32], s: Ref[b, Int32]): Int32 @ {H[a], Heap[b]} = Ref.get(r)
  > echoln("k")
  > KEL
  $ cat > labelheap_b.kel <<'KEL'
  > type H[h: Region]: EffectRow = {Heap[h]}
  > let f[a, b](r: Ref[a, Int32], s: Ref[b, Int32]): Int32 @ {Heap[b], H[a]} = Ref.get(r)
  > echoln("k")
  > KEL
  $ cat > labelcase_a.kel <<'KEL'
  > type X = #A(Int32)
  > let f(v: X | #B | #A(String)): Int32 = v match { case #A(n) => n + 1 case _ => 0 }
  > echoln(show(f(#A(1))))
  > KEL
  $ cat > labelcase_b.kel <<'KEL'
  > type X = #A(Int32)
  > let f(v: #A(String) | #B | X): Int32 = v match { case #A(n) => n + 1 case _ => 0 }
  > echoln(show(f(#A(1))))
  > KEL
  $ inv labelheap_a.kel labelheap_b.kel
  differ: exit 0 / 1
  $ inv labelcase_a.kel labelcase_b.kel
  differ: exit 0 / 1

§18.4 の例外。宣言の右辺をそのエイリアス自身に置き換えると、エイリアスが再帰する(§3.3)。ほかのエイリアスを通す形も同じである:

  $ cat > aliasself_a.kel <<'KEL'
  > type P = Int32
  > let f(x: P): Int32 = x
  > echoln(show(f(1)))
  > KEL
  $ cat > aliasself_b.kel <<'KEL'
  > type P = P
  > let f(x: P): Int32 = x
  > echoln(show(f(1)))
  > KEL
  $ cat > aliasloop_a.kel <<'KEL'
  > type P = Int32
  > type Q = P
  > let f(x: Q): Int32 = x
  > echoln(show(f(1)))
  > KEL
  $ cat > aliasloop_b.kel <<'KEL'
  > type P = Q
  > type Q = P
  > let f(x: Q): Int32 = x
  > echoln(show(f(1)))
  > KEL
  $ inv aliasself_a.kel aliasself_b.kel
  differ: exit 0 / 1
  $ inv aliasloop_a.kel aliasloop_b.kel
  differ: exit 0 / 1

§18.4 の例外。型引数に書けないもの(§3.2)を渡す形である。
順に、カインドの違う型パラメータと、型引数を付けない型構成子の名前を渡す。
フィールドを並べた行は、RecordRow のパラメータへの型引数に書けるので、エイリアスに置き換えても結果が変わらない(aliasrec):

  $ cat > aliasarg_a.kel <<'KEL'
  > type K[A] = Int32
  > let g[F[_]](y: F[Int32], x: Int32): Int32 = x
  > echoln(show(g(Some(1), 2)))
  > KEL
  $ cat > aliasarg_b.kel <<'KEL'
  > type K[A] = Int32
  > let g[F[_]](y: F[Int32], x: K[F]): Int32 = x
  > echoln(show(g(Some(1), 2)))
  > KEL
  $ cat > aliasctor_a.kel <<'KEL'
  > type App[F[_], A] = F[A]
  > let x: Option[Int32] = Some(1)
  > echoln(show(x))
  > KEL
  $ cat > aliasctor_b.kel <<'KEL'
  > type App[F[_], A] = F[A]
  > let x: App[Option, Int32] = Some(1)
  > echoln(show(x))
  > KEL
  $ cat > aliasrec_a.kel <<'KEL'
  > type R[Q: RecordRow] = {x: Int32 extends Q}
  > let f(p: {x: Int32, y: Int32}): Int32 = p.x + p.y
  > echoln(show(f({x = 1, y = 2})))
  > KEL
  $ cat > aliasrec_b.kel <<'KEL'
  > type R[Q: RecordRow] = {x: Int32 extends Q}
  > let f(p: R[{y: Int32}]): Int32 = p.x + p.y
  > echoln(show(f({x = 1, y = 2})))
  > KEL
  $ inv aliasarg_a.kel aliasarg_b.kel
  differ: exit 0 / 1
  $ inv aliasctor_a.kel aliasctor_b.kel
  differ: exit 0 / 1
  $ inv aliasrec_a.kel aliasrec_b.kel
  same: exit 0

§18.4 の例外。型パラメータのカインドを決める手がかり(§3.2)が変わる形である。
関数の型パラメータ G のカインドは、G を書いた位置から決まる。Ph[G] は G のカインドを EffectRow に決めるので、
Ph[G] を書いた側は Option[G] が型エラーになり、Int32 に展開した側だけが受理される:

  $ cat > aliasclue_a.kel <<'KEL'
  > type Ph[E: EffectRow] = Int32
  > let f[G](x: Int32, y: Option[G]): Int32 = x
  > echoln(show(f(1, None)))
  > KEL
  $ cat > aliasclue_b.kel <<'KEL'
  > type Ph[E: EffectRow] = Int32
  > let f[G](x: Ph[G], y: Option[G]): Int32 = x
  > echoln(show(f(1, None)))
  > KEL
  $ inv aliasclue_a.kel aliasclue_b.kel
  differ: exit 0 / 1
  $ diktor --type-check aliasclue_b.kel | grep 型エラー
  ! aliasclue_b.kel:2:23: 型エラー: 型構成子 Option の第1引数のカインドが一致しません: Type を期待しましたが ς1 は EffectRow です

newtype と型エイリアスのパラメータのカインドは、束縛子に書いたものだけで決まり、本体での使い方は手がかりにならない(§3.2)。
G[_] と書いた N は、本体が Ph[G] でも Int32 でも受理される。[_] を書かない N は、どちらの本体でも拒否される。
Ph[G] を書いた側は N の宣言が、Int32 に展開した側は N[F] が型エラーになる:

  $ cat > aliascluector_a.kel <<'KEL'
  > type Ph[F[_]] = Int32
  > newtype N[G[_]] = MkN(Ph[G])
  > let f[F[_]](n: N[F], y: F[Int32]): Int32 = n match { case MkN(k) => k }
  > echoln(show(f(MkN(3), Some(1))))
  > KEL
  $ cat > aliascluector_b.kel <<'KEL'
  > type Ph[F[_]] = Int32
  > newtype N[G[_]] = MkN(Int32)
  > let f[F[_]](n: N[F], y: F[Int32]): Int32 = n match { case MkN(k) => k }
  > echoln(show(f(MkN(3), Some(1))))
  > KEL
  $ cat > aliascluetype_a.kel <<'KEL'
  > type Ph[F[_]] = Int32
  > newtype N[G] = MkN(Ph[G])
  > let f[F[_]](n: N[F], y: F[Int32]): Int32 = n match { case MkN(k) => k }
  > echoln(show(f(MkN(3), Some(1))))
  > KEL
  $ cat > aliascluetype_b.kel <<'KEL'
  > type Ph[F[_]] = Int32
  > newtype N[G] = MkN(Int32)
  > let f[F[_]](n: N[F], y: F[Int32]): Int32 = n match { case MkN(k) => k }
  > echoln(show(f(MkN(3), Some(1))))
  > KEL
  $ inv aliascluector_a.kel aliascluector_b.kel
  same: exit 0
  $ inv aliascluetype_a.kel aliascluetype_b.kel
  same: exit 1
  $ diktor --type-check aliascluetype_a.kel | grep 型エラー
  ! aliascluetype_a.kel:2:20: 型エラー: 型エイリアス Ph の型引数のカインドが一致しません: [_] Type を期待しましたが A は Type です
  $ diktor --type-check aliascluetype_b.kel | grep 型エラー
  ! aliascluetype_b.kel:3:16: 型エラー: 型構成子 N の第1引数のカインドが一致しません: Type を期待しましたが ς1 は [_] Type です

§18.4。Id のパラメータと結果に : EffectRow を書けば、型宣言の中の Id[X] を X に展開しても、ほかの位置に書いた Id[E] の読み方は変わらない。
aliasid は newtype の本体で、aliascls は型クラスのメソッドの型で展開する。どちらの側も受理され、結果も同じである:

  $ cat > aliasid_a.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A: EffectRow]: EffectRow = A
  > newtype N[X: EffectRow] = MkN(Callback[Id[X]])
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliasid_b.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A: EffectRow]: EffectRow = A
  > newtype N[X: EffectRow] = MkN(Callback[X])
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliascls_a.kel <<'KEL'
  > type Id[A: EffectRow]: EffectRow = A
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type class C[A] { val m[E]: (A, Callback[Id[E]]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliascls_b.kel <<'KEL'
  > type Id[A: EffectRow]: EffectRow = A
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type class C[A] { val m[E]: (A, Callback[E]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ inv aliasid_a.kel aliasid_b.kel
  same: exit 0
  $ inv aliascls_a.kel aliascls_b.kel
  same: exit 0

注釈を書かない type Id[A] = A のパラメータのカインドは Type で、Id の使い方では変わらない(§3.2)。
エフェクト行を渡す Id[X] と Id[E] も、@ の右に書いた Id[E] も型エラーになるので、展開する前も後も拒否される:

  $ cat > aliasidtype_a.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A] = A
  > newtype N[X: EffectRow] = MkN(Callback[Id[X]])
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliasidtype_b.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A] = A
  > newtype N[X: EffectRow] = MkN(Callback[X])
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliasclstype_a.kel <<'KEL'
  > type Id[A] = A
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type class C[A] { val m[E]: (A, Callback[Id[E]]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliasclstype_b.kel <<'KEL'
  > type Id[A] = A
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type class C[A] { val m[E]: (A, Callback[E]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ inv aliasidtype_a.kel aliasidtype_b.kel
  same: exit 1
  $ inv aliasclstype_a.kel aliasclstype_b.kel
  same: exit 1
  $ diktor --type-check aliasidtype_a.kel | grep 型エラー
  ! aliasidtype_a.kel:3:40: 型エラー: 型エイリアス Id の型引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  $ diktor --type-check aliasidtype_b.kel | grep 型エラー
  ! aliasidtype_b.kel:4:27: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  $ diktor --type-check aliasclstype_a.kel | grep 型エラー
  ! aliasclstype_a.kel:3:33: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが A は Type です
  $ diktor --type-check aliasclstype_b.kel | grep 型エラー
  ! aliasclstype_b.kel:4:27: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type

§18.4 の例外。pub の宣言の注釈で使うエイリアスの右辺を、@ を省略した矢印を持つエイリアスに置き換える形(§15.2)と、
行を取る型引数の位置の空の行 {} を、カインドが Type のエイリアス Unit に置き換える形(§3.3)である:

  $ cat > aliasrhs_a.kel <<'KEL'
  > type F = (Int32) => Int32
  > type H = (Int32) => Int32 @ {}
  > pub let f(g: H): Int32 = g(1)
  > echoln(show(f(fn(x) => x)))
  > KEL
  $ cat > aliasrhs_b.kel <<'KEL'
  > type F = (Int32) => Int32
  > type H = F
  > pub let f(g: H): Int32 = g(1)
  > echoln(show(f(fn(x) => x)))
  > KEL
  $ cat > aliasunit_a.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > let c: Callback[{}] = Callback(fn() => 1)
  > echoln(c match { case Callback(g) => show(g()) })
  > KEL
  $ cat > aliasunit_b.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > let c: Callback[Unit] = Callback(fn() => 1)
  > echoln(c match { case Callback(g) => show(g()) })
  > KEL
  $ inv aliasrhs_a.kel aliasrhs_b.kel
  differ: exit 0 / 1
  $ inv aliasunit_a.kel aliasunit_b.kel
  differ: exit 0 / 1

展開した型の式は、意図した構文になるように書く。
矢印を返り値の型に展開するときは括弧で囲み、行の要素のエイリアスは波括弧を外して末尾の行変数を extends の右に移す:

  $ cat > aliasparen_a.kel <<'KEL'
  > type F = (Int32) => Int32
  > let k(x: Int32): F @ {Console} = { echoln("in"); fn(y) => x + y }
  > let t = (k(1), 1)
  > let u: ((Int32) => Int32, Int32) = t
  > echoln(show((u._0)(1)))
  > KEL
  $ cat > aliasparen_b.kel <<'KEL'
  > type F = (Int32) => Int32
  > let k(x: Int32): ((Int32) => Int32) @ {Console} = { echoln("in"); fn(y) => x + y }
  > let t = (k(1), 1)
  > let u: ((Int32) => Int32, Int32) = t
  > echoln(show((u._0)(1)))
  > KEL
  $ cat > aliastail_a.kel <<'KEL'
  > type V[E: EffectRow]: EffectRow = E
  > let f[E](g: () => Int32 @ {V[E], Console}): Int32 @ {V[E], Console} = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliastail_b.kel <<'KEL'
  > type V[E: EffectRow]: EffectRow = E
  > let f[E](g: () => Int32 @ {Console extends E}): Int32 @ {Console extends E} = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ inv aliasparen_a.kel aliasparen_b.kel
  same: exit 0
  $ inv aliastail_a.kel aliastail_b.kel
  same: exit 0

§18.2。リージョンのカインド Region は、値の型のカインド Type とは別である(§3.2、§14.1)。
Heap の引数に書いた型パラメータ H を値の型としても使う tie は、宣言が型エラーになる。
互いを参照しない s1 と s2 のどちらを先に書いても、拒否される:

  $ cat > orderheap_a.kel <<'KEL'
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[H](x: H, f: () => Unit @ Heap[H]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(1, q); let b = tie(1i64, q); sz(a) }
  > echoln(show(t()))
  > KEL
  $ cat > orderheap_b.kel <<'KEL'
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[H](x: H, f: () => Unit @ Heap[H]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(1, q); let b = tie(1i64, q); sz(a) }
  > echoln(show(t()))
  > KEL
  $ inv orderheap_a.kel orderheap_b.kel
  same: exit 1
  $ diktor --type-check orderheap_a.kel | grep 型エラー
  ! orderheap_a.kel:6:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: Type
  $ diktor --type-check orderheap_b.kel | grep 型エラー
  ! orderheap_b.kel:6:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: Type

値の型のパラメータ H と、リージョンのパラメータ K を分けた形は、どちらの順序でも受理され、結果も同じである。
先に検査した文によって、q の行を使うたびに開くかどうか(§13.2)は変わるが、q の行が決めるのは K だけで、
a の型は tie の 1 つ目の引数から Int32 に決まる:

  $ cat > orderheapsplit_a.kel <<'KEL'
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[H, K](x: H, f: () => Unit @ Heap[K]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(1, q); let b = tie(1i64, q); sz(a) }
  > echoln(show(t()))
  > KEL
  $ cat > orderheapsplit_b.kel <<'KEL'
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[H, K](x: H, f: () => Unit @ Heap[K]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(1, q); let b = tie(1i64, q); sz(a) }
  > echoln(show(t()))
  > KEL
  $ inv orderheapsplit_a.kel orderheapsplit_b.kel
  same: exit 0
  $ cat orderheapsplit_a.kel.out
  4

§18.3 の例外。行変数で終わるヴァリアント型のエイリアスは、最後の要素にだけ書ける(§9):

  $ cat > labelopen_a.kel <<'KEL'
  > type O[R: VariantRow] = #A | R
  > let f[R](x: #B | O[R]): Int32 = 1
  > echoln(show(f(#A)))
  > KEL
  $ cat > labelopen_b.kel <<'KEL'
  > type O[R: VariantRow] = #A | R
  > let f[R](x: O[R] | #B): Int32 = 1
  > echoln(show(f(#A)))
  > KEL
  $ inv labelopen_a.kel labelopen_b.kel
  differ: exit 0 / 1

§18.4。結果のカインドを : EffectRow と注釈したエイリアスは、エフェクト行の要素に書ける(§3.3)。
要素 P を Id[P] に置き換えても、受理も結果も変わらない:

  $ cat > aliaselem_a.kel <<'KEL'
  > type Id[A: EffectRow]: EffectRow = A
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > newtype N0[X: EffectRow] = MkN0(Cb[Id[X]])
  > type W[E: EffectRow]: EffectRow = {Console extends E}
  > type P: EffectRow = {Console}
  > let f(x: () => Unit @ {Print, P}): Int32 = 1
  > echoln(show(f(fn() => ())))
  > KEL
  $ cat > aliaselem_b.kel <<'KEL'
  > type Id[A: EffectRow]: EffectRow = A
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > newtype N0[X: EffectRow] = MkN0(Cb[Id[X]])
  > type W[E: EffectRow]: EffectRow = {Console extends E}
  > type P: EffectRow = {Console}
  > let f(x: () => Unit @ {Print, Id[P]}): Int32 = 1
  > echoln(show(f(fn() => ())))
  > KEL
  $ inv aliaselem_a.kel aliaselem_b.kel
  same: exit 0

§18.4 の例外。結果の注釈を省略したエイリアスのカインドは Type で、エフェクト行の要素には書けない(§3.3)。
type Id[A] = A の Id[P] に置き換えた側は、拒否される。
パラメータにだけ : EffectRow を書いた Id は、本体のカインドが Type でないので、宣言が型エラーになる:

  $ cat > aliaselemtype_a.kel <<'KEL'
  > type Id[A] = A
  > type P: EffectRow = {Console}
  > let f(x: () => Unit @ {Print, P}): Int32 = 1
  > echoln(show(f(fn() => ())))
  > KEL
  $ cat > aliaselemtype_b.kel <<'KEL'
  > type Id[A] = A
  > type P: EffectRow = {Console}
  > let f(x: () => Unit @ {Print, Id[P]}): Int32 = 1
  > echoln(show(f(fn() => ())))
  > KEL
  $ cat > aliaselemtype_c.kel <<'KEL'
  > type Id[A: EffectRow] = A
  > type P: EffectRow = {Console}
  > let f(x: () => Unit @ {Print, P}): Int32 = 1
  > echoln(show(f(fn() => ())))
  > KEL
  $ inv aliaselemtype_a.kel aliaselemtype_b.kel
  differ: exit 0 / 1
  $ diktor --type-check aliaselemtype_b.kel | grep 型エラー
  ! aliaselemtype_b.kel:3:23: 型エラー: エフェクト行に Type エイリアス Id は置けません(: EffectRow を付けてください)
  $ diktor --type-check aliaselemtype_c.kel | grep 型エラー
  ! aliaselemtype_c.kel:1:25: 型エラー: Type エイリアス Id の本体のカインドが Type ではありません: ς1 :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)

§18.4。型引数の {} は、渡す先のパラメータのカインドに従って読む(§3.2)。Id のパラメータは : EffectRow なので、Id[{}] は空のエフェクト行を指す。
Callback[{}] を Callback[Id[{}]] に置き換えても、型クラス D の宣言を、Id を使う型クラス C の前に書いても後に書いても、受理される:

  $ cat > aliasorder_a.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A: EffectRow]: EffectRow = A
  > type class D[A] { val n: (A, Callback[{}]) => Int32 }
  > type class C[A] { val m[X]: (A, Callback[Id[X]]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliasorder_b.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A: EffectRow]: EffectRow = A
  > type class D[A] { val n: (A, Callback[Id[{}]]) => Int32 }
  > type class C[A] { val m[X]: (A, Callback[Id[X]]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ cat > aliasorder_c.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A: EffectRow]: EffectRow = A
  > type class C[A] { val m[X]: (A, Callback[Id[X]]) => Int32 }
  > type class D[A] { val n: (A, Callback[Id[{}]]) => Int32 }
  > let f[E](g: () => Int32 @ Id[E]): Int32 @ E = g()
  > echoln(show(f(fn() => 1)))
  > KEL
  $ inv aliasorder_a.kel aliasorder_b.kel
  same: exit 0
  $ inv aliasorder_b.kel aliasorder_c.kel
  same: exit 0

注釈を書かない Id のパラメータへの {} は、空のレコード型と読む。Callback の型引数はエフェクト行なので、D の宣言をどこに書いても型エラーになる:

  $ cat > aliasordertype_a.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A] = A
  > type class D[A] { val n: (A, Callback[Id[{}]]) => Int32 }
  > type class C[A] { val m[X]: (A, Callback[X]) => Int32 }
  > echoln("ok")
  > KEL
  $ cat > aliasordertype_b.kel <<'KEL'
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > type Id[A] = A
  > type class C[A] { val m[X]: (A, Callback[X]) => Int32 }
  > type class D[A] { val n: (A, Callback[Id[{}]]) => Int32 }
  > echoln("ok")
  > KEL
  $ inv aliasordertype_a.kel aliasordertype_b.kel
  same: exit 1
  $ diktor --type-check aliasordertype_a.kel | grep 型エラー
  ! aliasordertype_a.kel:3:30: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが {} は Type です
  $ diktor --type-check aliasordertype_b.kel | grep 型エラー
  ! aliasordertype_b.kel:4:30: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが {} は Type です

§18.2。エフェクト行、レコード型の行、ヴァリアント型の行は、互いに別のカインドである(§3.2)。
同じ行変数 E をエフェクト行とレコード型の行の両方に使う tie は、宣言が型エラーになる。
互いを参照しない s1 と s2 のどちらを先に書いても、拒否される:

  $ cat > orderrow_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[E](r: {extends E}, f: () => Unit @ E): {extends E} = r
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie({x = 2147483647}, q); let b = tie({x = 1i64}, q); a.x + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderrow_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[E](r: {extends E}, f: () => Unit @ E): {extends E} = r
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie({x = 2147483647}, q); let b = tie({x = 1i64}, q); a.x + 1 }
  > echoln(show(t()))
  > KEL
  $ inv orderrow_a.kel orderrow_b.kel
  same: exit 1
  $ diktor --type-check orderrow_a.kel | grep 型エラー
  ! orderrow_a.kel:3:44: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  $ diktor --type-check orderrow_b.kel | grep 型エラー
  ! orderrow_b.kel:3:44: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E

レコード型の行変数 R と、エフェクト行の行変数 E を分けた形は、どちらの順序でも受理され、結果も同じである。
q の行が決めるのは E だけで、フィールド x の型は、それぞれの tie の 1 つ目の引数から決まる:

  $ cat > orderrowsplit_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[R, E](r: {extends R}, f: () => Unit @ E): {extends R} = r
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie({x = 2147483647}, q); let b = tie({x = 1i64}, q); a.x + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderrowsplit_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let tie[R, E](r: {extends R}, f: () => Unit @ E): {extends R} = r
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie({x = 2147483647}, q); let b = tie({x = 1i64}, q); a.x + 1 }
  > echoln(show(t()))
  > KEL
  $ inv orderrowsplit_a.kel orderrowsplit_b.kel
  same: exit 0
  $ cat orderrowsplit_a.kel.out
  -2147483648

§18.2。Heap の引数に書けるのは、リージョンだけである(§14.1)。
値の型を含む型 Tag[H] を Heap の引数に書いた tie は、宣言が型エラーになるので、どちらの順序でも拒否される:

  $ cat > orderheaparg_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > newtype Tag[A] = MkTag
  > let tie[H](x: H, f: () => Unit @ Heap[Tag[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(2147483647, q); let b = tie(1i64, q); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderheaparg_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > newtype Tag[A] = MkTag
  > let tie[H](x: H, f: () => Unit @ Heap[Tag[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(2147483647, q); let b = tie(1i64, q); a + 1 }
  > echoln(show(t()))
  > KEL
  $ inv orderheaparg_a.kel orderheaparg_b.kel
  same: exit 1
  $ diktor --type-check orderheaparg_a.kel | grep 型エラー
  ! orderheaparg_a.kel:4:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Tag[ς1] :: Type
  $ diktor --type-check orderheaparg_b.kel | grep 型エラー
  ! orderheaparg_b.kel:4:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Tag[ς1] :: Type

Tag[H] を値の引数の型に移し、Heap の引数をリージョンのパラメータ K にした形は、どちらの順序でも受理され、結果も同じである:

  $ cat > orderheapargsplit_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > newtype Tag[A] = MkTag
  > let tie[H, K](x: H, t: Tag[H], f: () => Unit @ Heap[K]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(2147483647, MkTag, q); let b = tie(1i64, MkTag, q); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderheapargsplit_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > newtype Tag[A] = MkTag
  > let tie[H, K](x: H, t: Tag[H], f: () => Unit @ Heap[K]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(2147483647, MkTag, q); let b = tie(1i64, MkTag, q); a + 1 }
  > echoln(show(t()))
  > KEL
  $ inv orderheapargsplit_a.kel orderheapargsplit_b.kel
  same: exit 0
  $ cat orderheapargsplit_a.kel.out
  -2147483648

§18.4 の例外。エイリアスのカインドによって、書けるかどうかが決まる位置(§3.3)。
リージョンの位置には、どのエイリアスも書けない。{} は、EffectRow のパラメータへの型引数では空のエフェクト行と読むが、
Type のエイリアス E0 は、{} に展開されても、エフェクト行の位置に書けない:

  $ cat > aliasregion_a.kel <<'KEL'
  > type Id[A] = A
  > let get[h](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > echoln(show(run h { get(Ref.new(1)) }))
  > KEL
  $ cat > aliasregion_b.kel <<'KEL'
  > type Id[A] = A
  > let get[h](r: Ref[Id[h], Int32]): Int32 @ Heap[h] = Ref.get(r)
  > echoln(show(run h { get(Ref.new(1)) }))
  > KEL
  $ cat > aliasempty_a.kel <<'KEL'
  > type E0 = {}
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > let c: Callback[{}] = Callback(fn() => 1)
  > echoln(c match { case Callback(g) => show(g()) })
  > KEL
  $ cat > aliasempty_b.kel <<'KEL'
  > type E0 = {}
  > newtype Callback[E: EffectRow] = Callback(() => Int32 @ E)
  > let c: Callback[E0] = Callback(fn() => 1)
  > echoln(c match { case Callback(g) => show(g()) })
  > KEL
  $ inv aliasregion_a.kel aliasregion_b.kel
  differ: exit 0 / 1
  $ inv aliasempty_a.kel aliasempty_b.kel
  differ: exit 0 / 1
  $ diktor --type-check aliasregion_b.kel | grep 型エラー
  ! aliasregion_b.kel:2:15: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  $ diktor --type-check aliasempty_b.kel | grep 型エラー
  ! aliasempty_b.kel:3:17: 型エラー: エフェクト位置に Type エイリアス E0 は使えません(: EffectRow を付けてください)

以下は、型パラメータのカインドの規則(§3.2)に関わる組である。
カインドは束縛子に書いたものと、型を書いた位置だけで決まるので、ラベルの順序や宣言の順序は、受理も結果も変えない。
規則が禁じる形の組は、2 つのプログラムの両方が型エラーになる。

§18.3 のレコード型のラベルの順序。束縛子に [_] を書かない型パラメータには、型引数を付けられない。
F[Out] と F[F[Out]] をエフェクト行の位置に書いたレコード型は、フィールドの順序によらず拒否される。
F[_] と書いた形(labelapphk)も、F の引数と結果のカインドが Type なので、順序によらず拒否される:

  $ cat > labelapp_a.kel <<'KEL'
  > type Out: EffectRow = {Console}
  > let f[F](x: {a: () => Unit @ F[F[Out]], b: () => Unit @ F[Out]}): Unit = ()
  > echoln("ok")
  > KEL
  $ cat > labelapp_b.kel <<'KEL'
  > type Out: EffectRow = {Console}
  > let f[F](x: {b: () => Unit @ F[Out], a: () => Unit @ F[F[Out]]}): Unit = ()
  > echoln("ok")
  > KEL
  $ cat > labelapphk_a.kel <<'KEL'
  > type Out: EffectRow = {Console}
  > let f[F[_]](x: {a: () => Unit @ F[F[Out]], b: () => Unit @ F[Out]}): Unit = ()
  > echoln("ok")
  > KEL
  $ cat > labelapphk_b.kel <<'KEL'
  > type Out: EffectRow = {Console}
  > let f[F[_]](x: {b: () => Unit @ F[Out], a: () => Unit @ F[F[Out]]}): Unit = ()
  > echoln("ok")
  > KEL
  $ inv labelapp_a.kel labelapp_b.kel
  same: exit 1
  $ inv labelapphk_a.kel labelapphk_b.kel
  same: exit 1
  $ diktor --type-check labelapp_a.kel | grep 型エラー
  ! labelapp_a.kel:2:57: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  $ diktor --type-check labelapp_b.kel | grep 型エラー
  ! labelapp_b.kel:2:54: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  $ diktor --type-check labelapphk_a.kel | grep 型エラー
  ! labelapphk_a.kel:2:60: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが {Console} は EffectRow です
  $ diktor --type-check labelapphk_b.kel | grep 型エラー
  ! labelapphk_b.kel:2:59: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが {Console} は EffectRow です

§18.3 のレコード型のラベルの順序と、型宣言のパラメータのカインド。
labelkind は、型引数に直接書いた {Console} を、E: EffectRow と注釈した Tag に渡す。
labelid は、@ の右にエイリアスの使用 Id[E] を書く。labelcls は、型クラスのメソッドの型とエフェクトの操作の型に、同じ形を書く。
どの組も、フィールドの順序によらず受理され、結果も同じである:

  $ cat > labelkind_a.kel <<'KEL'
  > newtype Tag[E: EffectRow] = Tag
  > type Test[E: EffectRow] = {a: Tag[{Console}], b: () => Tag[E] @ E}
  > let t: Test[{Console}] = {a = Tag, b = fn() => { echoln("b"); Tag }}
  > t.b()
  > echoln("ok")
  > KEL
  $ cat > labelkind_b.kel <<'KEL'
  > newtype Tag[E: EffectRow] = Tag
  > type Test[E: EffectRow] = {b: () => Tag[E] @ E, a: Tag[{Console}]}
  > let t: Test[{Console}] = {a = Tag, b = fn() => { echoln("b"); Tag }}
  > t.b()
  > echoln("ok")
  > KEL
  $ cat > labelid_a.kel <<'KEL'
  > type Id[A: EffectRow]: EffectRow = A
  > type Box[E: EffectRow] = {f: () => Unit @ Id[E], g: () => Unit @ E}
  > let call[E](r: Box[E]): Unit @ E = { r.f(); r.g() }
  > call({f = fn() => echoln("a"), g = fn() => echoln("b")})
  > KEL
  $ cat > labelid_b.kel <<'KEL'
  > type Id[A: EffectRow]: EffectRow = A
  > type Box[E: EffectRow] = {g: () => Unit @ E, f: () => Unit @ Id[E]}
  > let call[E](r: Box[E]): Unit @ E = { r.f(); r.g() }
  > call({f = fn() => echoln("a"), g = fn() => echoln("b")})
  > KEL
  $ cat > labelcls_a.kel <<'KEL'
  > newtype Tag[E: EffectRow] = Tag
  > type class Reader[A] {
  >   val readTag[E]: (() => A @ E, {a: Tag[{}], b: Tag[E]}) => A
  > }
  > type Out: EffectRow = {Console}
  > effect Test = { op: ({a: Tag[{}], b: Tag[Out]}) => Unit }
  > echoln("ok")
  > KEL
  $ cat > labelcls_b.kel <<'KEL'
  > newtype Tag[E: EffectRow] = Tag
  > type class Reader[A] {
  >   val readTag[E]: (() => A @ E, {b: Tag[E], a: Tag[{}]}) => A
  > }
  > type Out: EffectRow = {Console}
  > effect Test = { op: ({b: Tag[Out], a: Tag[{}]}) => Unit }
  > echoln("ok")
  > KEL
  $ inv labelkind_a.kel labelkind_b.kel
  same: exit 0
  $ inv labelid_a.kel labelid_b.kel
  same: exit 0
  $ inv labelcls_a.kel labelcls_b.kel
  same: exit 0
  $ cat labelkind_a.kel.out labelid_a.kel.out
  b
  ok
  a
  b

同じ 3 組から注釈を除いた形。注釈を書かないパラメータのカインドは、どのフィールドを先に読んでも Type なので、
フィールドの順序によらず拒否される:

  $ cat > labelkindtype_a.kel <<'KEL'
  > newtype Tag[E] = Tag
  > type Test[E] = {a: Tag[{Console}], b: () => Tag[E] @ E}
  > echoln("ok")
  > KEL
  $ cat > labelkindtype_b.kel <<'KEL'
  > newtype Tag[E] = Tag
  > type Test[E] = {b: () => Tag[E] @ E, a: Tag[{Console}]}
  > echoln("ok")
  > KEL
  $ cat > labelidtype_a.kel <<'KEL'
  > type Id[A] = A
  > type Box[E] = {f: () => Unit @ Id[E], g: () => Unit @ E}
  > let call[E](r: Box[E]): Unit @ E = { r.f(); r.g() }
  > call({f = fn() => echoln("a"), g = fn() => echoln("b")})
  > KEL
  $ cat > labelidtype_b.kel <<'KEL'
  > type Id[A] = A
  > type Box[E] = {g: () => Unit @ E, f: () => Unit @ Id[E]}
  > let call[E](r: Box[E]): Unit @ E = { r.f(); r.g() }
  > call({f = fn() => echoln("a"), g = fn() => echoln("b")})
  > KEL
  $ cat > labelclstype_a.kel <<'KEL'
  > newtype Tag[E] = Tag
  > type class Reader[A] {
  >   val readTag[E]: (() => A @ E, {a: Tag[{}], b: Tag[E]}) => A
  > }
  > echoln("ok")
  > KEL
  $ cat > labelclstype_b.kel <<'KEL'
  > newtype Tag[E] = Tag
  > type class Reader[A] {
  >   val readTag[E]: (() => A @ E, {b: Tag[E], a: Tag[{}]}) => A
  > }
  > echoln("ok")
  > KEL
  $ cat > labelefftype_a.kel <<'KEL'
  > newtype Tag[E] = Tag
  > type Out: EffectRow = {Console}
  > effect Test = { op: ({a: Tag[{}], b: Tag[Out]}) => Unit }
  > echoln("ok")
  > KEL
  $ cat > labelefftype_b.kel <<'KEL'
  > newtype Tag[E] = Tag
  > type Out: EffectRow = {Console}
  > effect Test = { op: ({b: Tag[Out], a: Tag[{}]}) => Unit }
  > echoln("ok")
  > KEL
  $ inv labelkindtype_a.kel labelkindtype_b.kel
  same: exit 1
  $ inv labelidtype_a.kel labelidtype_b.kel
  same: exit 1
  $ inv labelclstype_a.kel labelclstype_b.kel
  same: exit 1
  $ inv labelefftype_a.kel labelefftype_b.kel
  same: exit 1
  $ diktor --type-check labelkindtype_a.kel | grep 型エラー
  ! labelkindtype_a.kel:2:54: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  $ diktor --type-check labelkindtype_b.kel | grep 型エラー
  ! labelkindtype_b.kel:2:45: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  $ diktor --type-check labelidtype_a.kel | grep 型エラー
  ! labelidtype_a.kel:2:55: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  $ diktor --type-check labelidtype_b.kel | grep 型エラー
  ! labelidtype_b.kel:2:51: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  $ diktor --type-check labelclstype_a.kel | grep 型エラー
  ! labelclstype_a.kel:3:49: 型エラー: 型構成子 Tag の第1引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  $ diktor --type-check labelclstype_b.kel | grep 型エラー
  ! labelclstype_b.kel:3:37: 型エラー: 型構成子 Tag の第1引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  $ diktor --type-check labelefftype_a.kel | grep 型エラー
  ! labelefftype_a.kel:3:38: 型エラー: 型構成子 Tag の第1引数のカインドが一致しません: Type を期待しましたが {Console} は EffectRow です
  $ diktor --type-check labelefftype_b.kel | grep 型エラー
  ! labelefftype_b.kel:3:26: 型エラー: 型構成子 Tag の第1引数のカインドが一致しません: Type を期待しましたが {Console} は EffectRow です

§18.2 の宣言の並べ替えと、[_] を書かない型パラメータへの適用。
h1 の G[E] は、G がエフェクト行を受け取る型構成子 Pr に決まることを当てにした形で、宣言が型エラーになる。
互いを参照しない s1 と s2 のどちらを先に書いても、拒否される。orderctorinst は、tie の結果の型でインスタンスを選ぶ形である:

  $ cat > orderctor_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[G, E](p: G[E], f: () => Unit @ E): Unit = ()
  > let tie[F, G, H](x: H, w: G[F[H]]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(2147483647, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderctor_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[G, E](p: G[E], f: () => Unit @ E): Unit = ()
  > let tie[F, G, H](x: H, w: G[F[H]]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(2147483647, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderctorinst_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[G, E](p: G[E], f: () => Unit @ E): Unit = ()
  > let tie[F, G, H](x: H, w: G[F[H]]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(1, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); sz(a) }
  > echoln(show(t()))
  > KEL
  $ cat > orderctorinst_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > type class Sz[T] { val sz: (T) => Int32 }
  > type instance Sz[Int32] { let sz(x) = 4 }
  > type instance Sz[Int64] { let sz(x) = 8 }
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[G, E](p: G[E], f: () => Unit @ E): Unit = ()
  > let tie[F, G, H](x: H, w: G[F[H]]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(1, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); sz(a) }
  > echoln(show(t()))
  > KEL
  $ inv orderctor_a.kel orderctor_b.kel
  same: exit 1
  $ inv orderctorinst_a.kel orderctorinst_b.kel
  same: exit 1
  $ diktor --type-check orderctor_a.kel | grep 型エラー
  ! orderctor_a.kel:5:17: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  $ diktor --type-check orderctor_b.kel | grep 型エラー
  ! orderctor_b.kel:5:17: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  $ diktor --type-check orderctorinst_a.kel | grep 型エラー
  ! orderctorinst_a.kel:8:17: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)
  $ diktor --type-check orderctorinst_b.kel | grep 型エラー
  ! orderctorinst_b.kel:8:17: 型エラー: 型パラメータ G に型引数は付けられません(型構成子のパラメータは、束縛子に G[_] と書いてください)

G[_] と F[_] を書いた形も、G[E] の E のカインドが Type に決まり、@ の右に書けないので、どちらの順序でも拒否される。
型構成子のパラメータを使わず、値の型 H とエフェクト行 E を分けた形(orderctorsplit)は、どちらの順序でも受理され、結果も同じである:

  $ cat > orderctorhk_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[G[_], E](p: G[E], f: () => Unit @ E): Unit = ()
  > let tie[F[_], G[_], H](x: H, w: G[F[H]]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(2147483647, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderctorhk_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[G[_], E](p: G[E], f: () => Unit @ E): Unit = ()
  > let tie[F[_], G[_], H](x: H, w: G[F[H]]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(2147483647, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderctorsplit_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[E](p: Pr[E], f: () => Unit @ E): Unit = ()
  > let tie[H, E](x: H, w: Pr[E]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s1() = same(p, q)
  > let s2() = same(Some(mk()), Some(p))
  > let t() = { let a = tie(2147483647, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderctorsplit_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let mk(): () => Unit @ {} = fn() => ()
  > newtype Pr[E: EffectRow] = Pr(Option[() => Unit @ E])
  > let h1[E](p: Pr[E], f: () => Unit @ E): Unit = ()
  > let tie[H, E](x: H, w: Pr[E]): H = { h1(w, fn() => ()); x }
  > let p = idf(fn() => ())
  > let q = idf(fn() => ())
  > let s2() = same(Some(mk()), Some(p))
  > let s1() = same(p, q)
  > let t() = { let a = tie(2147483647, Pr(Some(q))); let b = tie(1i64, Pr(Some(q))); a + 1 }
  > echoln(show(t()))
  > KEL
  $ inv orderctorhk_a.kel orderctorhk_b.kel
  same: exit 1
  $ inv orderctorsplit_a.kel orderctorsplit_b.kel
  same: exit 0
  $ diktor --type-check orderctorhk_a.kel | grep 型エラー
  ! orderctorhk_a.kel:5:42: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  $ diktor --type-check orderctorhk_b.kel | grep 型エラー
  ! orderctorhk_b.kel:5:42: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  $ cat orderctorsplit_a.kel.out
  -2147483648

§18.2 の文の並べ替えと、Heap の引数。値の型を含む型 Option[H] を Heap の引数に書いた tie は、宣言が型エラーになる。
q の行を、レコードのフィールドを通して共有する形(orderheaprec)、無名関数の仮引数として共有する形(orderheaplam)、
ローカル関数を通して共有する形(orderheaplocal)のどれでも、文の順序によらず拒否される:

  $ cat > orderheaprec_a.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let same2[E](a: () => Unit @ E, b: () => Unit @ E): Unit = ()
  > let tie[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf({go = fn() => ()})
  > let q = idf({go = fn() => ()})
  > let s1() = same2(p.go, q.go)
  > let s2() = same(Some(mk()), Some(p.go))
  > let t() = { let a = tie(2147483647, q.go); let b = tie(1i64, q.go); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderheaprec_b.kel <<'KEL'
  > let idf[T](x: T): T = x
  > let same[T](a: T, b: T): T = a
  > let same2[E](a: () => Unit @ E, b: () => Unit @ E): Unit = ()
  > let tie[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let p = idf({go = fn() => ()})
  > let q = idf({go = fn() => ()})
  > let s2() = same(Some(mk()), Some(p.go))
  > let s1() = same2(p.go, q.go)
  > let t() = { let a = tie(2147483647, q.go); let b = tie(1i64, q.go); a + 1 }
  > echoln(show(t()))
  > KEL
  $ cat > orderheaplam_a.kel <<'KEL'
  > let same[T](a: T, b: T): T = a
  > let tie[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let t() = {
  >   let h = fn(p, q) => {
  >     same(p, q)
  >     same(Some(mk()), Some(p))
  >     let a = tie(2147483647, q); let b = tie(1i64, q); a + 1
  >   }
  >   h(fn() => (), fn() => ())
  > }
  > echoln(show(t()))
  > KEL
  $ cat > orderheaplam_b.kel <<'KEL'
  > let same[T](a: T, b: T): T = a
  > let tie[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let t() = {
  >   let h = fn(p, q) => {
  >     same(Some(mk()), Some(p))
  >     same(p, q)
  >     let a = tie(2147483647, q); let b = tie(1i64, q); a + 1
  >   }
  >   h(fn() => (), fn() => ())
  > }
  > echoln(show(t()))
  > KEL
  $ cat > orderheaplocal_a.kel <<'KEL'
  > let same[T](a: T, b: T): T = a
  > let same2[E](a: () => Unit @ E, b: () => Unit @ E): Unit = ()
  > let tie[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let t() = {
  >   let h = fn(p, q) => {
  >     let w() = p()
  >     let q2() = q()
  >     same2(w, q2)
  >     same(Some(mk()), Some(p))
  >     let a = tie(2147483647, q2)
  >     let b = tie(1i64, q2)
  >     a + 1
  >   }
  >   h(fn() => (), fn() => ())
  > }
  > echoln(show(t()))
  > KEL
  $ cat > orderheaplocal_b.kel <<'KEL'
  > let same[T](a: T, b: T): T = a
  > let same2[E](a: () => Unit @ E, b: () => Unit @ E): Unit = ()
  > let tie[H](x: H, f: () => Unit @ Heap[Option[H]]): H = x
  > let mk(): () => Unit @ {} = fn() => ()
  > let t() = {
  >   let h = fn(p, q) => {
  >     let w() = p()
  >     let q2() = q()
  >     same(Some(mk()), Some(p))
  >     same2(w, q2)
  >     let a = tie(2147483647, q2)
  >     let b = tie(1i64, q2)
  >     a + 1
  >   }
  >   h(fn() => (), fn() => ())
  > }
  > echoln(show(t()))
  > KEL
  $ inv orderheaprec_a.kel orderheaprec_b.kel
  same: exit 1
  $ inv orderheaplam_a.kel orderheaplam_b.kel
  same: exit 1
  $ inv orderheaplocal_a.kel orderheaplocal_b.kel
  same: exit 1
  $ diktor --type-check orderheaprec_a.kel | grep 型エラー
  ! orderheaprec_a.kel:4:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
  $ diktor --type-check orderheaprec_b.kel | grep 型エラー
  ! orderheaprec_b.kel:4:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
  $ diktor --type-check orderheaplam_a.kel | grep 型エラー
  ! orderheaplam_a.kel:2:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
  $ diktor --type-check orderheaplam_b.kel | grep 型エラー
  ! orderheaplam_b.kel:2:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
  $ diktor --type-check orderheaplocal_a.kel | grep 型エラー
  ! orderheaplocal_a.kel:3:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
  $ diktor --type-check orderheaplocal_b.kel | grep 型エラー
  ! orderheaplocal_b.kel:3:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Option[ς1] :: Type
