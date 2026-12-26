型クラスの辞書渡し(LangSpec §6.2、§12.1)のテストである。制約付きの束縛は辞書を
引数に取る関数になり、渡す辞書は、型検査が呼び出し元の型から決める。高カインド型をパラメータに取るクラス、
返り値型にだけクラスパラメータが現れるメソッド、構造的な等値比較、再帰群、型パラメータの順序と、
辞書が決まらない場合の曖昧性エラーを確かめる。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

高カインド型をパラメータに取るクラス Applicative。pure の型 (A) => F[A] は引数に F が現れないので、
F は注釈が要求する型から決まる。o と l は、同じ pure から別々のインスタンスを選ぶ:

  $ cat > pure.kel <<'KEL'
  > type class Applicative[F[_]] {
  >   val pure[A]: (A) => F[A]
  >   val ap[A, B, E]: (F[(A) => B @ E], F[A]) => F[B] @ E
  > }
  > type instance Applicative[Option[_]] {
  >   let pure(x) = Some(x)
  >   let ap(f, x) = (f, x) match {
  >     case (Some(g), Some(v)) => Some(g(v))
  >     case _ => None
  >   }
  > }
  > type instance Applicative[List[_]] {
  >   let pure(x) = Cons(x, Nil)
  >   let ap(fs, xs) = fs match {
  >     case Nil => Nil
  >     case Cons(g, _) => xs match { case Nil => Nil case Cons(v, _) => Cons(g(v), Nil) }
  >   }
  > }
  > let o: Option[Int32] = pure(1)
  > let l: List[String] = pure("a")
  > echoln(show(o))
  > echoln(show(l))
  > echoln(show(ap(pure(fn(x: Int32) => x + 1), o)))
  > KEL
  $ diktor pure.kel
  Some(1)
  [a]
  Some(2)

[F[_]: Applicative] の制約を持つ関数は、高カインド型 F についての Applicative の辞書を引数に受け取り、
本体で呼び出す pure と ap にそのまま渡す:

  $ cat > lift2.kel <<'KEL'
  > type class Applicative[F[_]] {
  >   val pure[A]: (A) => F[A]
  >   val ap[A, B, E]: (F[(A) => B @ E], F[A]) => F[B] @ E
  > }
  > type instance Applicative[Option[_]] {
  >   let pure(x) = Some(x)
  >   let ap(f, x) = (f, x) match {
  >     case (Some(g), Some(v)) => Some(g(v))
  >     case _ => None
  >   }
  > }
  > let lift2[F[_]: Applicative, A, B, C](f: (A, B) => C, x: F[A], y: F[B]): F[C] =
  >   ap(ap(pure(fn(a: A) => fn(b: B) => f(a, b)), x), y)
  > echoln(show(lift2(fn(a: Int32, b: Int32) => a * b, Some(6), Some(7))))
  > echoln(show(lift2(fn(a: Int32, b: Int32) => a * b, Some(6), None)))
  > KEL
  $ diktor lift2.kel
  Some(42)
  None

注釈のない let a = pure(1) は一般化しない束縛である。ファイルの終わりまでに F が
決まらないので、曖昧性エラーになる:

  $ cat > pureamb.kel <<'KEL'
  > type class Applicative[F[_]] {
  >   val pure[A]: (A) => F[A]
  > }
  > type instance Applicative[Option[_]] { let pure(x) = Some(x) }
  > let a = pure(1)
  > KEL
  $ diktor pureamb.kel
  ! pureamb.kel:5:9: 型エラー: 曖昧な制約: Applicative を満たす型が決まりません(一般化しない束縛か式文の型変数です。注釈で型を決めてください)
  [1]

同じ束縛でも、後ろの束縛が型を決めれば曖昧ではない。a の型は弱い型変数 _F を含む形で
表示され、b の注釈によって Option に決まる:

  $ cat > purelater.kel <<'KEL'
  > type class Applicative[F[_]] {
  >   val pure[A]: (A) => F[A]
  > }
  > type instance Applicative[Option[_]] { let pure(x) = Some(x) }
  > let a = pure(1)
  > let b: Option[Int32] = a
  > KEL
  $ diktor --type-check purelater.kel
  a : [_F: Applicative] _F[Int32]
  b : Option[Int32]

クラスパラメータが返り値型にだけ現れるメソッド read。注釈、+ のもう一方のオペランド、&& の
オペランドが型を決める。制約 Read + Add を持つ関数の中でも辞書が決まる:

  $ cat > read.kel <<'KEL'
  > type class Read[A] { val read: (String) => A }
  > type instance Read[Int32] { let read(s) = 42 }
  > type instance Read[Boolean] { let read(s) = true }
  > let n: Int32 = read("1")
  > let b = read("t") && false
  > echoln(show(n + read("2")))
  > echoln(show(b))
  > let twice[A: Read + Add](s: String): A = read(s) + read(s)
  > let t: Int32 = twice("x")
  > echoln(show(t))
  > KEL
  $ diktor read.kel
  84
  false
  84

メソッドが自分の制約 [B: Show] を持つ場合。B の辞書は、呼び出しの位置ごとに渡す。
前提付きインスタンス Pp[Option[_]] の中から pp を再帰的に呼び出すときも、同じ辞書を渡す:

  $ cat > ownconstraint.kel <<'KEL'
  > type class Pp[A] { val pp[B: Show]: (A, B) => String }
  > newtype Foo = Foo
  > type instance Pp[Foo] { let pp(a, b) = "Foo:" + show(b) }
  > type instance[A: Pp] Pp[Option[_]] { let pp(o, b) = o match { case Some(x) => "S(" + pp(x, b) + ")" case None => "N" } }
  > echoln(pp(Foo, 3))
  > echoln(Pp.pp(Foo, "x"))
  > echoln(pp(Some(Some(Foo)), 3))
  > let g[A: Pp](a: A): String = pp(a, true)
  > echoln(g(Foo))
  > KEL
  $ diktor ownconstraint.kel
  Foo:3
  Foo:x
  S(S(Foo:3))
  Foo:true

構造的な等値比較(==)。ラベルの順序が違うレコードは等しい。タプルの要素とヴァリアントの
ペイロードの比較には、要素の型の Eq を使う(Box の eq は常に true を返す)。[A: Eq] の関数の中で
{v = x} を比較すると、A の辞書をレコードの等値比較に渡す:

  $ cat > structeq.kel <<'KEL'
  > newtype Box = Box(Int32)
  > type instance Eq[Box] { let eq(a, b) = true }
  > echoln(show({p = 1, q = "a"} == {q = "a", p = 1}))
  > echoln(show((1, Box(1)) == (1, Box(2))))
  > let va: #A(Int32) | #B(String) = #A(1)
  > echoln(show(va == #A(1)))
  > echoln(show(va == #B("x")))
  > let f[A: Eq](x: A, y: A): Boolean = {v = x} == {v = y}
  > echoln(show(f(Box(1), Box(3))))
  > echoln(show(f(Cons(1, Nil), Cons(2, Nil))))
  > let vb: #A(Box) | #B(String) = #A(Box(1))
  > echoln(show(vb == #A(Box(2))))
  > KEL
  $ diktor structeq.kel
  true
  true
  true
  false
  true
  false
  true

ローカルの多相関数 both は、外側の辞書(A の Show)をキャプチャしたまま、自分の型変数を呼び出しの位置で
決める。トップレベルの再帰群 sa と sr では、sr が sa の辞書を受け取って sa に渡す。ローカルの再帰群 la と lr
は、外側の辞書をキャプチャする:

  $ cat > localpoly.kel <<'KEL'
  > let outer[A: Show](x: A): String = {
  >   let both(y) = show(y) + "/" + show(x)
  >   both(1) + " " + both(true)
  > }
  > echoln(outer("s"))
  > let rec sa[A: Show](xs: List[A]): String = xs match { case Nil => "." case Cons(h, t) => show(h) + sr(t) }
  > and sr(t) = sa(t)
  > echoln(sa(Cons(1, Cons(2, Nil))))
  > let outer2[A: Show](x: A): String = {
  >   let rec la(xs: List[A]): String = xs match { case Nil => "." case Cons(h, t) => show(h) + lr(t) }
  >   and lr(t: List[A]): String = la(t)
  >   la(Cons(x, Cons(x, Nil)))
  > }
  > echoln(outer2(7))
  > KEL
  $ diktor localpoly.kel
  1/s true/s
  12.
  77.

制約付きの型パラメータを注釈で明示した再帰群。g の中で f を Int32 と Boolean の
2 つの型で使えるのは、f の型パラメータ A がほかの束縛の型に現れず、f の本体の
検査の後に一般化されるからである(LangSpec §6.3)。h と i では、h の型パラメータが i の引数の型にも
現れるので、再帰群の終わりまで一般化されない。そのため、i を経由する呼び出しでも同じ辞書を渡す:

  $ cat > recpub.kel <<'KEL'
  > let rec f[A: Show](x: A): String @ {} = show(x)
  > and g(n: Int32): String = f(n) + f(true)
  > echoln(g(3))
  > let rec h[A: Show](x: A, k: Int32): String @ {} = (k == 0) match { case true => show(x) case false => i(x, k - 1) }
  > and i(y, k: Int32): String = h(y, k)
  > echoln(h("z", 3))
  > KEL
  $ diktor recpub.kel
  3true
  z

再帰群の中の参照に必要な辞書を、呼び出し元の束縛の型から決められなければ、曖昧性エラーになる。
f の中の g(???) と g(Nil) では、g の引数の型が f の型に現れない:

  $ cat > recamb.kel <<'KEL'
  > let rec f(): Int32 = { let _ = g(???); 0 }
  > and g(y) = show(y)
  > KEL
  $ diktor recamb.kel
  ! recamb.kel:1:32: 型エラー: 曖昧な制約: 再帰群の中のこの参照が必要とする辞書を、呼び出し元の束縛の型から決められません(注釈で型を決めてください)
  [1]
  $ cat > recamb2.kel <<'KEL'
  > let rec f(): String = g(Nil)
  > and g(ys) = show(ys)
  > echoln(f())
  > KEL
  $ diktor recamb2.kel
  ! recamb2.kel:1:23: 型エラー: 曖昧な制約: 再帰群の中のこの参照が必要とする辞書を、呼び出し元の束縛の型から決められません(注釈で型を決めてください)
  [1]

再帰群の本体が要求する制約が、再帰群のほかの束縛の型にだけ現れる型変数に付いているときも、曖昧性エラーになる。
f の本体の show(g()) は、g の返り値の型にだけ現れる型変数に Show を要求する:

  $ cat > recamb3.kel <<'KEL'
  > let rec f(): Int32 = { let _ = show(g()); 0 }
  > and g() = ???
  > KEL
  $ diktor recamb3.kel
  ! recamb3.kel:1:32: 型エラー: 曖昧な制約: Show の辞書を、この式を含む再帰群の束縛の型から決められません(再帰群のほかの束縛の型にだけ現れる型変数に制約が付いています。注釈で型を決めてください)
  [1]

module の中の非修飾名も、再帰群の中の参照として記録する。制約付きの let rec が自分を非修飾名で
呼び出す形では辞書が渡り、recamb の形を module の中に書けば、トップレベルと同じ曖昧性エラーになる:

  $ cat > modrec.kel <<'KEL'
  > module M {
  >   pub let rec go[A: Show](xs: List[A]): String @ {} = xs match { case Nil => "." case Cons(h, t) => show(h) + go(t) }
  > }
  > echoln(M.go(Cons(1, Cons(2, Nil))))
  > KEL
  $ diktor modrec.kel
  12.
  $ cat > modamb.kel <<'KEL'
  > module M {
  >   let rec f(): Int32 = { let _ = g(???); 0 }
  >   and g(y) = show(y)
  >   pub let u(): Int32 = f()
  > }
  > KEL
  $ diktor modamb.kel
  ! modamb.kel:2:34: 型エラー: 曖昧な制約: 再帰群の中のこの参照が必要とする辞書を、呼び出し元の束縛の型から決められません(注釈で型を決めてください)
  [1]

制約付きの型パラメータが束縛の型に現れなければ、呼び出し元はその辞書を決められない。
本体での使い方によらず、宣言の時点で曖昧性エラーになる。extern の宣言も同じである:

  $ cat > tpabsent.kel <<'KEL'
  > let f[A: Show](): String = { let y: A = ???; show(y) }
  > KEL
  $ diktor tpabsent.kel
  ! tpabsent.kel:1:5: 型エラー: 曖昧な制約: 型パラメータ A の制約 Show を束縛の型から決められません(束縛の型に現れない型パラメータに制約が付いています)
  [1]
  $ cat > tpabsent2.kel <<'KEL'
  > let f[A: Show](): String = { let y: List[A] = Nil; show(y) }
  > echoln(f())
  > KEL
  $ diktor tpabsent2.kel
  ! tpabsent2.kel:1:5: 型エラー: 曖昧な制約: 型パラメータ A の制約 Show を束縛の型から決められません(束縛の型に現れない型パラメータに制約が付いています)
  [1]
  $ cat > tpabsent3.kel <<'KEL'
  > let f[A: Show](): Int32 = 0
  > echoln(show(f()))
  > KEL
  $ diktor tpabsent3.kel
  ! tpabsent3.kel:1:5: 型エラー: 曖昧な制約: 型パラメータ A の制約 Show を束縛の型から決められません(束縛の型に現れない型パラメータに制約が付いています)
  [1]
  $ cat > tpabsent4.kel <<'KEL'
  > extern "prim" let f[A: Show](x: Int32): Int32
  > KEL
  $ diktor tpabsent4.kel
  ! tpabsent4.kel:1:1: 型エラー: 曖昧な制約: 型パラメータ A の制約 Show を束縛の型から決められません(束縛の型に現れない型パラメータに制約が付いています)
  [1]

型にクラスパラメータが現れないメソッドは、どのインスタンスのメソッドかを型から決められない
ので、クラスの宣言で型エラーになる:

  $ cat > nooccur.kel <<'KEL'
  > type class C[A] { val f: (Int32) => Int32 }
  > KEL
  $ diktor nooccur.kel
  ! nooccur.kel:1:26: 型エラー: メソッド f の型にクラスパラメータが現れません(どのインスタンスのメソッドかを型から決められません)
  [1]

メソッド自身の型パラメータ B に制約を付けるには、B がメソッドの型に現れなければならない。
mtpabsent の B は (A) => String に現れないので、クラスの宣言の位置(1:1)で曖昧性エラーに
なる。mtpabsent2 は、インスタンスも使用もないクラスの宣言だけで同じエラーになり、診断は制約
Show + Eq のうち最初の Show を挙げる:

  $ cat > mtpabsent.kel <<'KEL'
  > type class Pp[A] { val pp[B: Show]: (A) => String }
  > type instance Pp[Int32] { let pp(x) = "i" + show(x) }
  > echoln(pp(3i32))
  > KEL
  $ diktor mtpabsent.kel
  ! mtpabsent.kel:1:1: 型エラー: 曖昧な制約: メソッド pp の型パラメータ B の制約 Show をメソッドの型から決められません(メソッドの型に現れない型パラメータに制約が付いています)
  [1]
  $ cat > mtpabsent2.kel <<'KEL'
  > type class Pp[F[_]] { val pp[A, B: Show + Eq]: (F[A]) => String }
  > KEL
  $ diktor mtpabsent2.kel
  ! mtpabsent2.kel:1:1: 型エラー: 曖昧な制約: メソッド pp の型パラメータ B の制約 Show をメソッドの型から決められません(メソッドの型に現れない型パラメータに制約が付いています)
  [1]

mtpbogus の Bogus と mtpfrac の Fractional では、B が型に現れないが、曖昧性エラーではなく、
それぞれ未知のクラスの診断と予約述語の診断でエラーになる。制約のクラス名の検査を、型に現れるかどうかの
検査より先に行うからである:

  $ cat > mtpbogus.kel <<'KEL'
  > type class C3[A] { val m[B: Bogus]: (A) => A }
  > KEL
  $ diktor mtpbogus.kel
  ! mtpbogus.kel:1:1: 型エラー: 未知のクラス: Bogus
  [1]
  $ cat > mtpfrac.kel <<'KEL'
  > type class C4[A] { val m[B: Show + Fractional]: (A) => A }
  > KEL
  $ diktor mtpfrac.kel
  ! mtpfrac.kel:1:1: 型エラー: Fractional は予約されたリテラル述語です(制約には書けません、D8)
  [1]

制約のない型パラメータ B は、メソッドの型に現れなくても受理する:

  $ cat > mtpfree.kel <<'KEL'
  > type class Pp[A] { val pp[B]: (A) => String }
  > type instance Pp[Int32] { let pp(x) = "i" + show(x) }
  > echoln(pp(3i32))
  > KEL
  $ diktor mtpfree.kel
  i3

弱い型変数を持つ s の Show の辞書は、後ろの g で Foo に決まる。Foo のインスタンスを
s より後ろで宣言していても、辞書はファイル全体から決まる:

  $ cat > weaklater.kel <<'KEL'
  > let idf[A](x: A): A = x
  > let s = idf(show)
  > let g() = s(Foo)
  > newtype Foo = Foo
  > type instance Show[Foo] { let show(x) = "foo" }
  > echoln(g())
  > KEL
  $ diktor weaklater.kel
  foo

制約付きの extern を、制約付きの関数から呼び出す。辞書の受け渡しは型検査に通り、実装のない
プリミティブを呼び出した時点で実行時エラーになる:

  $ cat > externc.kel <<'KEL'
  > extern "prim" let foo[A: Show](x: A): String
  > let g[B: Show](y: B): String = foo(y)
  > echoln(g(1))
  > KEL
  $ diktor externc.kel
  実行時エラー: 未実装のプリミティブ: foo
  [3]

インスタンスのメソッドと関数から、前で宣言した制約付きの関数を呼び出す。helper2 では、型パラメータの
順序(B, A)と、引数の型に現れる順序(A, B)が違うが、Eq と Show の辞書を取り違えない:

  $ cat > fwd.kel <<'KEL'
  > newtype Foo = Foo
  > let helper[A: Show, B: Show](x: A, y: B): String @ {} = show(y) + show(x) + "!"
  > type instance Show[Foo] { let show(x) = helper(1, "a") }
  > let helper2[B: Eq, A: Show](x: A, y: B): String @ {} = show(x) + show(y == y)
  > let user(): String = helper2(Foo, 2)
  > echoln(show(Foo))
  > echoln(user())
  > KEL
  $ diktor fwd.kel
  a1!
  a1!true

一般化する値束縛が制約を持つと、辞書を受け取る関数になり、初期化式は名前を使うたびに
評価する(LangSpec §6.4)。p は使われないので ??? に到達しない。r は r.f(1) で辞書が決まり、その時点で
レコードを作るので ??? に到達する:

  $ cat > valhole.kel <<'KEL'
  > let p = (show, ???)
  > echoln("after")
  > KEL
  $ diktor valhole.kel
  after
  $ cat > valhole2.kel <<'KEL'
  > let r = {f = show, g = ???}
  > echoln("after")
  > echoln(r.f(1))
  > KEL
  $ diktor valhole2.kel
  after
  実行時エラー: ??? に到達しました
  [3]

構文上の値の式文に制約付きの型変数が残れば、一般化するので曖昧性エラーにならない(名前だけの
式文 show。対話的な実行での表示は test/repl.t)。制約が既定化で消える値の式文は一般化せず、
ほかの式文と同じく評価するので、??? に到達する:

  $ cat > dexp.kel <<'KEL'
  > show
  > echoln("x")
  > KEL
  $ diktor dexp.kel
  x
  $ cat > dexpval.kel <<'KEL'
  > (fn(x) => x + 1, ???)
  > echoln("after")
  > KEL
  $ diktor dexpval.kel
  実行時エラー: ??? に到達しました
  [3]

前置の - と % は演算子クラス Neg と Rem のメソッドなので、[A: Neg] と [A: Rem] の
制約を持つ関数から呼び出せる。Neg は Int32、Int64、Float64 で、Rem は Int32 と Int64 で使う
(Float64 は Rem のインスタンスではない):

  $ cat > negrem.kel <<'KEL'
  > let negate[A: Neg](x: A): A = -x
  > let modulo[A: Rem](x: A, y: A): A = x % y
  > echoln(show(negate(7)))
  > echoln(show(negate(5i64)))
  > echoln(show(negate(1.5)))
  > echoln(show(modulo(7, 3)))
  > echoln(show(modulo(-7, 3)))
  > echoln(show(modulo(17i64, 5i64)))
  > KEL
  $ diktor negrem.kel
  -7
  -5
  -1.5
  1
  -1
  2
  $ cat > negremf.kel <<'KEL'
  > let modulo[A: Rem](x: A, y: A): A = x % y
  > echoln(show(modulo(1.5, 1.0)))
  > KEL
  $ diktor negremf.kel
  ! negremf.kel:2:13: 型エラー: Float64 は Rem のインスタンスではありません
  [1]

mkshow が返す無名関数は、mkshow の外で呼び出しても、作った位置の型の show を使う。
f は Int32 の show を、g は Boolean の show を使い、f を後でもう一度呼び出しても変わらない:

  $ cat > capdict.kel <<'KEL'
  > let mkshow[A: Show](x: A): () => String = fn() => show(x) + "!"
  > let f = mkshow(1)
  > let g = mkshow(true)
  > echoln(f() + g() + f())
  > KEL
  $ diktor capdict.kel
  1!true!1!

レコードの比較は、ラベルの名前のバイト列の昇順に進み、等しくないフィールドが見つかったら残りを比べない
(LangSpec §12.5)。Y の eq は実行時エラーになるので、Y のフィールドを比べたかどうかが分かる。
1 つ目は a が等しくないので z を比べない。2 つ目は a を先に比べるので、b が等しくなくてもエラーになる:

  $ cat > eqorder.kel <<'KEL'
  > newtype Y = Y(Int32)
  > type instance Eq[Y] { let eq(a, b) = ??? }
  > echoln(show({a = 1, z = Y(0)} == {a = 2, z = Y(0)}))
  > echoln(show({b = 1, a = Y(0)} == {b = 2, a = Y(0)}))
  > KEL
  $ diktor eqorder.kel
  false
  実行時エラー: ??? に到達しました
  [3]

同じラベルが 2 つあるときは、外側のものから比べる。p と q は外側の a が違うので、内側の a の Y は比べない:

  $ cat > eqdup.kel <<'KEL'
  > newtype Y = Y(Int32)
  > type instance Eq[Y] { let eq(a, b) = ??? }
  > let put[R](n: Int32, r: {extends R}) = {a = n extends r}
  > echoln(show(put(1, {a = Y(0)}) == put(2, {a = Y(0)})))
  > KEL
  $ diktor eqdup.kel
  false

同じラベルが続くタプルと、重複するラベルとほかのラベルが混ざるレコードでも、同じラベルの中の順序で対応させる。
違う位置が 1 か所だけの組を、位置を変えて比べる:

  $ cat > eqmany.kel <<'KEL'
  > let t = (1, 2, 3, 4, 5)
  > echoln(show(t == (1, 2, 3, 4, 5)) + " " + show(t == (9, 2, 3, 4, 5)) + " " + show(t == (1, 2, 9, 4, 5)) + " " + show(t == (1, 2, 3, 4, 9)) + " " + show(t == (2, 1, 3, 4, 5)))
  > let mk(a1, b1, a2, c1, a3, b2) = {a = a1 extends {b = b1 extends {a = a2 extends {c = c1 extends {a = a3, b = b2}}}}}
  > let r = mk(1, "x", 2, true, 3, "y")
  > echoln(show(r == mk(1, "x", 2, true, 3, "y")))
  > echoln(show(r == mk(9, "x", 2, true, 3, "y")) + " " + show(r == mk(1, "x", 9, true, 3, "y")) + " " + show(r == mk(1, "x", 2, true, 9, "y")))
  > echoln(show(r == mk(1, "z", 2, true, 3, "y")) + " " + show(r == mk(1, "x", 2, true, 3, "z")) + " " + show(r == mk(1, "x", 2, false, 3, "y")))
  > echoln(show(r == mk(2, "x", 1, true, 3, "y")) + " " + show(r == mk(1, "y", 2, true, 3, "x")))
  > KEL
  $ diktor eqmany.kel
  true false false false false
  true
  false false false
  false false false
  false false

単独の _ に束縛する let も、名前に束縛する let と同じく、右辺が構文上の値なら一般化する(LangSpec §6.2)。
制約の付いた型変数が残れば評価しないので、??? に到達しない。ブロックの中の let でも同じである。
制約が残らなければ評価するので、??? に到達する:

  $ cat > dwild.kel <<'KEL'
  > let _ = (???, show)
  > let f(): Int32 = { let _ = (???, show); 1 }
  > echoln(show(f()))
  > KEL
  $ diktor dwild.kel
  1
  $ cat > dwildval.kel <<'KEL'
  > let _ = (???, 1)
  > echoln("after")
  > KEL
  $ diktor dwildval.kel
  実行時エラー: ??? に到達しました
  [3]

式文を一般化するのは、トップレベルの、構文上の値の式文だけである。ブロックの中の式文は一般化しないので、
制約の付いた型変数が残ると型エラーになる。制約がなければ型検査に通る:

  $ cat > dblockexp.kel <<'KEL'
  > let f(): Int32 = { show; 1 }
  > KEL
  $ diktor --type-check dblockexp.kel
  ! dblockexp.kel:1:20: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  [1]
  $ cat > dblockexp2.kel <<'KEL'
  > let f(): Int32 = { fn(x) => x; 1 }
  > echoln(show(f()))
  > KEL
  $ diktor dblockexp2.kel
  1

宣言の位置で評価しないのは、型クラスの制約が付いた型変数を一般化した値束縛と式文である(LangSpec §6.4)。
前の束縛の一般化しなかった型変数だけが制約を持つ値束縛と式文は、その型変数を一般化しないので、
宣言の位置で評価する。before を出した後、??? に到達する:

  $ cat > dweakbind.kel <<'KEL'
  > let id2 = fn(x) => x
  > let w = id2(show)
  > echoln("before")
  > let p = (w, ???)
  > echoln("after")
  > echoln(w(1))
  > KEL
  $ diktor --type-check dweakbind.kel
  id2 : (A) => A
  w : [_A: Show] (_A) => String @ {}
  _ : {}
  p : [_A: Show] ((_A) => String, B)
  _ : {}
  _ : {}
  $ diktor dweakbind.kel
  before
  実行時エラー: ??? に到達しました
  [3]
  $ cat > dweakexp.kel <<'KEL'
  > let id2 = fn(x) => x
  > let w = id2(show)
  > echoln("before")
  > (w, ???)
  > echoln("after")
  > echoln(w(1))
  > KEL
  $ diktor --type-check dweakexp.kel
  id2 : (A) => A
  w : [_A: Show] (_A) => String @ {}
  _ : {}
  _ : [_A: Show] ((_A) => String, B)
  _ : {}
  _ : {}
  $ diktor dweakexp.kel
  before
  実行時エラー: ??? に到達しました
  [3]

制約の付いた型変数を一般化した値束縛は、宣言の位置で評価しないので、after まで進む:

  $ cat > dgenbind.kel <<'KEL'
  > echoln("before")
  > let p = (show, ???)
  > echoln("after")
  > KEL
  $ diktor --type-check dgenbind.kel
  _ : {}
  p : [A: Show] ((A) => String, B)
  _ : {}
  $ diktor dgenbind.kel
  before
  after
