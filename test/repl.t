対話的な実行(--repl。LangSpec §6.6)。入力は標準入力から読み、標準入力が端末でないので
プロンプトは出ない。結果、診断、プログラムの出力は、すべて標準出力に出る。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

前の入力の束縛を次の入力で使え、同じ名前の再束縛は、前の束縛をキャプチャした関数に影響しない:

  $ diktor --repl <<'EOF2'
  > let a = 1
  > let geta(): Int32 = a
  > let a = "s"
  > a
  > geta()
  > EOF2
  a : Int32 = 1
  geta : () => Int32 = <fn>
  a : String = "s"
  _ : String = "s"
  _ : Int32 = 1

型エラーになった入力は、単一化の結果も含めてすべて取り消す。
f の弱い型変数 _A は、失敗した入力の中で Int32 に決まったが、次の入力では String に決められる:

  $ diktor --repl <<'EOF2'
  > let id[A](x: A): A = x
  > let f = id(fn(y) => y)
  > let g = f(1); let bad = 1 + "a"
  > f("a")
  > g
  > EOF2
  id : (A) => A = <fn>
  f : (_A) => _A = <fn>
  ! <stdin>:3:25: 型エラー: String は Integral のインスタンスではありません
  _ : String = "a"
  ! <stdin>:5:1: 型エラー: 未束縛の変数: g

型エラーになった入力の宣言は表に残らない。入力し直した newtype は通る:

  $ diktor --repl <<'EOF2'
  > newtype T = A | Nil
  > newtype T = A | B
  > B
  > newtype T = C
  > EOF2
  ! <stdin>:1:1: 型エラー: コンストラクタ Nil が二重に宣言されています(コンストラクタ名はファイルの中で一意)
  _ : T = B
  ! <stdin>:4:1: 型エラー: newtype T が二重に宣言されています

実行時エラーになった入力は、入力全体を取り消す。同じ入力の中で先に評価を終えた束縛も残らない:

  $ diktor --repl <<'EOF2'
  > let a = 2
  > let a = 3; let z = 5; echoln("before"); 1 / 0
  > a
  > z
  > EOF2
  a : Int32 = 2
  before
  実行時エラー: ゼロ除算です
  _ : Int32 = 2
  ! <stdin>:4:1: 型エラー: 未束縛の変数: z

括弧や文字列の途中なら次の行を待つ。構文解析が成功した時点で入力が終わるので、
次の行の and は前の入力の続きにならない:

  $ diktor --repl <<'EOF2'
  > let h(n: Int32): Int32 = {
  >   n * 2
  > }
  > h(21)
  > "a
  > b"
  > let rec ev(n: Int32): Boolean = n == 0 || od(n - 1)
  > and od(n: Int32): Boolean = n != 0 && ev(n - 1)
  > EOF2
  h : (Int32) => Int32 = <fn>
  _ : Int32 = 42
  _ : String = "a\nb"
  ! <stdin>:7:43: 型エラー: 未束縛の変数: od
  <stdin>:8:1: 構文エラー: 付近のトークンを確認してください

println はトップレベルで使える。Print は、ランタイムのハンドラが標準出力への書き込みに置き換える:

  $ diktor --repl <<'EOF2'
  > println("hello")
  > with_stdout(fn() => println("inner"))
  > EOF2
  hello
  inner

Ref は入力をまたいで持てない(§6.6):

  $ diktor --repl <<'EOF2'
  > let r = run h { Ref.new(0) }
  > EOF2
  ! <stdin>:1:9: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています

:type は、式を let の右辺と同じ規則で一般化した型を表示する。値でない式の型変数は弱い型変数のまま
表示する。:reset の後は、前の束縛が残らない:

  $ diktor --repl <<'EOF2'
  > :type fn(a) => a
  > let id[A](x: A): A = x
  > :type id
  > :type id(None)
  > :type       zzz
  > let x = 1
  > :reset
  > x
  > EOF2
  (A) => A
  id : (A) => A = <fn>
  (A) => A
  Option[_A]
  ! <stdin>:5:13: 型エラー: 未束縛の変数: zzz
  x : Int32 = 1
  ! <stdin>:8:1: 型エラー: 未束縛の変数: x

前の入力の module の中の値と同じ名前のトップレベルの値を宣言できる。逆の順でも宣言できる。
前の入力の関数は、前に指していた宣言を指し続ける:

  $ diktor --repl <<'EOF2'
  > module M { let foo: Int32 = 2; pub let g(): Int32 = foo }
  > let foo = "s"
  > M.g()
  > let bar = 1
  > module N { let bar: Int32 = 2 }
  > EOF2
  M.foo : Int32 = 2
  M.g : () => Int32 @ {} = <fn>
  foo : String = "s"
  _ : Int32 = 2
  bar : Int32 = 1
  N.bar : Int32 = 2

後の入力で宣言したクラスのメソッドは、同じ名前の既存の束縛を隠さない(型検査が先の束縛を優先するのに合わせる):

  $ diktor --repl <<'EOF2'
  > let sh2 = 1
  > type class S2[X] { val sh2: (X) => Int32 }
  > sh2
  > type instance S2[String] { let sh2(s: String): Int32 = 7 }
  > S2.sh2("a")
  > EOF2
  sh2 : Int32 = 1
  _ : Int32 = 1
  _ : Int32 = 7

後の入力で宣言したクラスのメソッドを、非修飾名で呼べる。型検査と評価は同じ宣言を選ぶ:

  $ diktor --repl <<'EOF2'
  > type class Sz[X] { val sz: (X) => Int32 }
  > type instance Sz[String] { let sz(s: String): Int32 = 3 }
  > sz("abc")
  > Sz.sz("abc")
  > EOF2
  _ : Int32 = 3
  _ : Int32 = 3

インスタンスを宣言した入力が実行時エラーになると、そのインスタンスも残らない(クラスは前の入力の宣言なので残る):

  $ diktor --repl <<'EOF2'
  > type class Tg[X] { val tg: (X) => Int32 }
  > type instance Tg[Int32] { let tg(x: Int32): Int32 = 1 }; 1 / 0
  > tg(5)
  > EOF2
  実行時エラー: ゼロ除算です
  ! <stdin>:3:1: 型エラー: Int32 は Tg のインスタンスではありません

Show のインスタンスを持つ newtype の値は Show.show で表示し、持たない値は構造に沿って表示する:

  $ diktor --repl <<'EOF2'
  > newtype Pt = Pt(Int32, Int32)
  > type instance Show[Pt] { let show(p) = p match { case Pt(x, y) => "<" + show(x) + "," + show(y) + ">" } }
  > Pt(1, 2)
  > newtype Q = Q(Int32)
  > Q(3)
  > EOF2
  _ : Pt = <1,2>
  _ : Q = Q(3)

--no-prelude では、ユーザが宣言した Print をトップレベルのエフェクト行に残せない:

  $ diktor --no-prelude --repl <<'EOF2'
  > effect Print = { print: (Int32) => Int32 }
  > perform print(1)
  > EOF2
  ! <stdin>:2:1: 型エラー: エフェクト Print をここでは実行できません(ラベル Print がありません(行は閉じています))

入力の途中で標準入力が終わると、そのことを報告して終了する:

  $ printf 'let x = (1 +\n' | diktor --repl
  <stdin>: 入力が途中で終わっています


1 つの入力の中で同じ名前を束縛し直しても、それぞれの束縛を自分の型で表示する:

  $ diktor --repl <<'EOF2'
  > let a = 1; let a = "s"
  > let r = {x = 1}; let r = Some(2)
  > EOF2
  a : Int32 = 1
  a : String = "s"
  r : {x: Int32} = {x = 1}
  r : Option[Int32] = Some(2)

結果の表示で Show のインスタンスが実行時エラーを出すと、その入力を取り消し、セッションは続く:

  $ diktor --repl <<'EOF2'
  > newtype Bad = Bad(Int32)
  > type instance Show[Bad] { let show(b) = b match { case Bad(x) => show(x / 0) } }
  > let bb = Bad(1)
  > bb
  > let ok = 3
  > EOF2
  実行時エラー: ゼロ除算です
  ! <stdin>:4:1: 型エラー: 未束縛の変数: bb
  ok : Int32 = 3

コマンドの行末の空白と CR は読み飛ばす。--repl にはファイルを渡せない:

  $ printf 'let x = 1\n:reset  \nx\n:q\r\nlet y = 2\n' | diktor --repl
  x : Int32 = 1
  ! <stdin>:3:1: 型エラー: 未束縛の変数: x
  $ diktor --repl x.kel 2>&1 | head -1
  diktor: --repl takes no input files
  $ diktor --repl x.kel > /dev/null 2>&1
  [64]

一般化しない束縛に制約付きの型変数が残っても、同じ入力の中でその型が決まれば入力を受理する。
入力の終わりまでに決まらなければ曖昧性エラーになり、その入力を取り消す:

  $ diktor --repl <<'EOF2'
  > type class Read[A] { val read: (String) => A }
  > type instance Read[Int32] { let read(s) = 1i32 }
  > let a = read("1"); echoln(show(a + 1i32))
  > let a = read("1")
  > a
  > EOF2
  2
  a : Int32 = 1
  ! <stdin>:4:9: 型エラー: 曖昧な制約: Read を満たす型が決まりません(一般化しない束縛か式文の型変数です。注釈で型を決めてください)
  _ : Int32 = 1

返り値からインスタンスが決まるクラスは、前の入力で宣言して後の入力の注釈で使える。
:type は型を表示するだけで、制約を満たすインスタンスを決めないので弱い型変数のまま出るが、値でない式文 pure(1) は
入力の終わりまでに型が決まらず、曖昧性エラーになる:

  $ diktor --repl <<'EOF2'
  > type class Pure[F[_]] { val pure[A]: (A) => F[A] }
  > type instance Pure[Option[_]] { let pure(x) = Some(x) }
  > let one: Option[Int32] = pure(1)
  > :type pure(1)
  > pure(1)
  > EOF2
  one : Option[Int32] = Some(1)
  [_F: Pure] _F[Int32]
  ! <stdin>:5:1: 型エラー: 曖昧な制約: Pure を満たす型が決まりません(一般化しない束縛か式文の型変数です。注釈で型を決めてください)

名前だけの式文と、関数を束縛するだけの let は構文上の値なので一般化し、
制約付きの型のまま <fn> と表示する。制約が既定化で消える値の式文は一般化せず、
評価した値を表示する:

  $ diktor --repl <<'EOF2'
  > show
  > Show.show
  > let pr[A: Show](x: A): String = show(x)
  > pr
  > let sh = show
  > (fn(x) => x + 1, 5)
  > Some(fn(x) => x + 1)
  > EOF2
  _ : [A: Show] (A) => String = <fn>
  _ : [A: Show] (A) => String = <fn>
  pr : [A: Show] (A) => String = <fn>
  _ : [A: Show] (A) => String = <fn>
  sh : [A: Show] (A) => String = <fn>
  _ : ((Int32) => Int32, Int32) = (<fn>, 5)
  _ : Option[(Int32) => Int32] = Some(<fn>)

制約付きで一般化した値束縛と式文の値は、関数でなければ、
型の決まっていない辞書を渡して評価した値を表示する。
関数の値は、組み込みの関数を選んだものも含めて <fn> と表示する。
初期化式が穴に到達するときは、値の代わりに <unevaluated> を出し、入力は受理する:

  $ diktor --repl <<'EOF2'
  > let p = (show, 1)
  > (show, eq, 3)
  > let k = {f = show, n = 1}
  > let m = Some(show)
  > let v = #Tag(show)
  > let idf[A](x: A): A = x
  > let t = idf(show); t(2i32)
  > let h: (Int32) => String = show
  > let rec ev[A: Eq](x: A): Boolean = eq(x, x)
  > (ev, 2)
  > extern "prim" let ex1[A: Show](x: A): String
  > (ex1, 1)
  > let q = (show, ???)
  > q
  > EOF2
  p : [A: Show] ((A) => String, Int32) = (<fn>, 1)
  _ : [A: Show, B: Eq] ((A) => String, (B, B) => Boolean, Int32) = (<fn>, <fn>, 3)
  k : [A: Show] {f: (A) => String, n: Int32} = {f = <fn>, n = 1}
  m : [A: Show] Option[(A) => String] = Some(<fn>)
  v : [A: Show] #Tag((A) => String) | R1 = #Tag(<fn>)
  idf : (A) => A = <fn>
  t : (Int32) => String @ {} = <fn>
  _ : String = "2"
  h : (Int32) => String = <fn>
  ev : [A: Eq] (A) => Boolean = <fn>
  _ : [A: Eq] ((A) => Boolean, Int32) = (<fn>, 2)
  _ : [A: Show] ((A) => String, Int32) = (<fn>, 1)
  q : [A: Show] ((A) => String, B) = <unevaluated>
  _ : [A: Show] ((A) => String, B) = <unevaluated>

型の先頭の型構成子が newtype で Show を満たす値は、評価した値をユーザの show に渡す。
show が引数を照合するときも、評価した値を照合する。
初期化式が穴に到達するときは、show が引数を見なくても <unevaluated> を出す:

  $ diktor --repl <<'EOF2'
  > newtype W[A] = W(A)
  > type instance[A] Show[W[_]] { let show(w) = w match { case W(_) => "W!" } }
  > let x = W(show)
  > x
  > newtype U[A] = U(A)
  > type instance[A] Show[U[_]] { let show(u) = "U!" }
  > let y = U(show)
  > let z = U((show, ???))
  > EOF2
  x : [A: Show] W[(A) => String] = W!
  _ : [A: Show] W[(A) => String] = W!
  y : [A: Show] U[(A) => String] = U!
  z : [A: Show] U[((A) => String, B)] = <unevaluated>

型エラーと曖昧性エラーで失敗した入力の中で宣言したインスタンスは、後の入力から見えない:

  $ diktor --repl <<'EOF2'
  > type class Rd[A] { val rd: (String) => A }
  > type instance Rd[Int32] { let rd(s) = 1i32 }; let bad = 1 + "a"
  > let n: Int32 = rd("x")
  > type instance Rd[Boolean] { let rd(s) = true }; let a = rd("x")
  > let b: Boolean = rd("x")
  > type instance Rd[Int32] { let rd(s) = 2i32 }
  > let n: Int32 = rd("x")
  > EOF2
  ! <stdin>:2:57: 型エラー: String は Integral のインスタンスではありません
  ! <stdin>:3:5: 型エラー: 注釈された型を満たしません(Int32 は Rd のインスタンスではありません)
  ! <stdin>:4:57: 型エラー: 曖昧な制約: Rd を満たす型が決まりません(一般化しない束縛か式文の型変数です。注釈で型を決めてください)
  ! <stdin>:5:5: 型エラー: 注釈された型を満たしません(Boolean は Rd のインスタンスではありません)
  n : Int32 = 2

module の中の値の名前の探索は、入力をまたいでも、ファイルの中と同じである(§15.1)。
前の入力で宣言した module に、後の入力で宣言を足せる。後の入力は、前の入力の module の値を修飾せずに参照できる。
宣言より前の使用は、同じ名前のトップレベルの値か module の値が前の入力にあれば、それを指す:

  $ diktor --repl <<'EOF2'
  > module N { pub let z(): Int32 = 1; pub let k(): Int32 = z() }
  > let z(): Int32 @ {} = 5
  > module N { pub let k2(): Int32 = z() }
  > N.k2()
  > N.k()
  > z()
  > module P { pub let q(): Int32 = z(); pub let z(): Int32 = 8 }
  > module P { pub let q(): Int32 = P.z(); pub let z(): Int32 = 9 }
  > P.q()
  > EOF2
  N.z : () => Int32 @ {} = <fn>
  N.k : () => Int32 @ {} = <fn>
  z : () => Int32 @ {} = <fn>
  N.k2 : () => Int32 @ {} = <fn>
  _ : Int32 = 1
  _ : Int32 = 1
  _ : Int32 = 5
  P.q : () => Int32 @ {} = <fn>
  P.z : () => Int32 @ {} = <fn>
  P.q : () => Int32 @ {} = <fn>
  P.z : () => Int32 @ {} = <fn>
  _ : Int32 = 8

標準環境の値を同じ名前の関数で包む形は、対話的な実行でも受理する:

  $ diktor --repl <<'EOF2'
  > let a = 1
  > module M { pub let echoln(s: String): Unit @ Console = echoln("[" + s + "]") }
  > M.echoln("x")
  > :reset
  > module M { pub let show(n: Int32): String = "<" + show(n) + ">" }
  > M.show(3)
  > EOF2
  a : Int32 = 1
  M.echoln : (String) => {} @ {Console} = <fn>
  [x]
  M.show : (Int32) => String @ {} = <fn>
  _ : String = "<3>"

モジュールの値と型クラスのメソッドが同じ修飾名を持つことは、別々の入力で宣言しても拒否する。
名前が違えば、同じ名前の型クラスとモジュールの両方を使える。
標準環境の Array に足した名前も、Ref.get と同じ名前のメソッドの拒否も、ファイルの場合と同じである:

  $ diktor --repl <<'EOF2'
  > module M { pub let test(x: Int32): String = "module" }
  > type class M[A] { val test: (A) => String }
  > M.test(1)
  > type class M[A] { val meth: (A) => String }
  > type instance M[Int32] { let meth(x) = "meth" }
  > M.meth(1) + M.test(1)
  > module Array { pub let extra(x: Int32): Int32 = x }
  > Array.extra(1)
  > type class Ref[A] { val get: (A) => String }
  > EOF2
  M.test : (Int32) => String @ {} = <fn>
  ! <stdin>:2:1: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  _ : String = "module"
  _ : String = "methmodule"
  Array.extra : (Int32) => Int32 @ {} = <fn>
  _ : Int32 = 1
  ! <stdin>:9:1: 型エラー: 型クラス Ref の get は組み込みの Ref.get と同名です(組み込みの名前は宣言できません)

対話的な実行で修飾しない操作名を解決するときは、標準環境と、その入力までに受理した入力のエフェクトだけを数える(LangSpec §6.6)。
f の入力では A だけが見えるので受理し、B を宣言した後の g の入力では修飾を求める:

  $ diktor --repl <<'EOF2'
  > effect A = { op: () => Int32 }
  > let f() = perform op()
  > effect B = { op: () => Int32 }
  > let g(): Int32 @ A = perform op()
  > let h(): Int32 @ A = perform A.op()
  > f() handle { case A.op() => resume(4) }
  > EOF2
  f : () => Int32 @ {A extends R1} = <fn>
  ! <stdin>:4:22: 型エラー: 操作 op は複数のエフェクト(A, B)に属します。A.op、B.op のどれかに修飾してください
  h : () => Int32 @ {A} = <fn>
  _ : Int32 = 4

修飾しない操作節だけを持つハンドラの対象も、同じエフェクトから決める:

  $ diktor --repl <<'EOF2'
  > effect A = { op: () => Int32 }
  > let f(): Int32 @ A = perform A.op()
  > f() handle { case op() => resume(1) }
  > effect B = { op: () => Int32 }
  > f() handle { case op() => resume(1) }
  > f() handle { case A.op() => resume(2) }
  > EOF2
  f : () => Int32 @ {A} = <fn>
  _ : Int32 = 1
  ! <stdin>:5:1: 型エラー: handle の対象エフェクトが曖昧です(A, B)。A.op のように修飾してください
  _ : Int32 = 2

フィールドが 0 個の拡張 `{extends e}` の右がレコードでなければ型エラーになり、次の入力に進む:

  $ diktor --repl <<'EOF2'
  > let n = {extends 42}
  > let r = {extends {x = 1}}
  > {extends r}.x
  > EOF2
  ! <stdin>:1:9: 型エラー: {extends _R1} は Integral のインスタンスではありません
  r : {x: Int32} = {x = 1}
  _ : Int32 = 1

制約の付いた型変数が残らない値の式文は一般化しない(LangSpec §6.2)。型変数は、一般化しなかった
束縛と同じく、先頭に _ を付けて表示する。:type は let の右辺の規則で一般化した型を表示する。
制約の付いた型変数が残る値の式文は一般化し、同じ型の制約のない型変数も一般化する:

  $ diktor --repl <<'EOF2'
  > fn(x) => x
  > :type fn(x) => x
  > let _ = fn(x) => x
  > let v = fn(x) => x
  > Nil
  > #A
  > (fn(x) => x, show)
  > (fn(x) => x, 1)
  > EOF2
  _ : (_A) => _A = <fn>
  (A) => A
  v : (A) => A = <fn>
  _ : List[_A] = []
  _ : #A | _R1 = #A
  _ : [B: Show] ((A) => A, (B) => String) = (<fn>, <fn>)
  _ : ((_A) => _A, Int32) = (<fn>, 1)

ファイルの型検査でも同じ型を表示する:

  $ cat > expgen.kel <<'KEL'
  > fn(x) => x
  > (fn(x) => x, show)
  > KEL
  $ diktor --type-check expgen.kel
  _ : (_A) => _A
  _ : [B: Show] ((A) => A, (B) => String)
