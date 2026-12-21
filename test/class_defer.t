開いた行を持つレコードとヴァリアント、先頭の決まっていない型の適用に制約を要求したとき、
その判定を、行が閉じるか先頭が決まるまで待つことを確かめる(LangSpec §12.5、§6.2、§18.3)。

型注釈のフィールドの順序を入れ替えても、受理と結果は変わらない。
dup の返り値の型は、a と b が同じ型変数 T を共有する。a を先に調べても b を先に調べても、
T は #A に決まる。3 つ目はヴァリアントのケースの順序で同じことを確かめる:

  $ cat > fieldorder.kel <<'KEL'
  > let same1[A: Eq](p: {a: A, b: #A}): Boolean = p.a == p.a
  > let same2[A: Eq](p: {b: #A, a: A}): Boolean = p.a == p.a
  > let dup1[T](v: T): {a: T, b: T} = {a = v, b = v}
  > let dup2[T](v: T): {b: T, a: T} = {a = v, b = v}
  > echoln(show(same1(dup1(#A))))
  > echoln(show(same1(dup2(#A))))
  > echoln(show(same2(dup1(#A))))
  > echoln(show(same2(dup2(#A))))
  > KEL
  $ diktor fieldorder.kel
  true
  true
  true
  true
  $ cat > caseorder.kel <<'KEL'
  > let same1[A: Eq](p: #P(A) | #Q(#A)): Boolean = true
  > let same2[A: Eq](p: #Q(#A) | #P(A)): Boolean = true
  > let dup[T](v: T): #P(T) | #Q(T) = #P(v)
  > echoln(show(same1(dup(#A))))
  > echoln(show(same2(dup(#A))))
  > KEL
  $ diktor caseorder.kel
  true
  true

先頭が型変数の適用でも同じである。pu(1) の型 _F[Int32] の _F は、y の型から Option に決まる:

  $ cat > headorder.kel <<'KEL'
  > type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > type instance Pur[Option[_]] { let pu(x) = Some(x) }
  > let sh1[A: Show](p: {x: A, y: Option[Int32]}): String = show(p.x)
  > let sh2[A: Show](p: {y: Option[Int32], x: A}): String = show(p.x)
  > let eq1[A: Eq](p: {x: A, y: Option[Int32]}): Boolean = p.x == p.x
  > let dup[T](v: T): {x: T, y: T} = {x = v, y = v}
  > echoln(sh1(dup(pu(1))))
  > echoln(sh2(dup(pu(1))))
  > echoln(show(eq1(dup(pu(1)))))
  > KEL
  $ diktor headorder.kel
  Some(1)
  Some(1)
  true

ヴァリアントの値を、型の決まった値と比べられる。被演算子の順序は関係しない。
タプル、リスト、インスタンスの前提、無名関数の引数を通しても同じである:

  $ cat > operand.kel <<'KEL'
  > let f(c: #Red | #Blue): String = if #Red == c then "r" else "b"
  > echoln(f(#Red) + f(#Blue))
  > let g(c: #Red | #Blue): String = if c != #Red then "b" else "r"
  > echoln(g(#Red) + g(#Blue))
  > let t(a: (Int32, #A | #B)): Boolean = (1, #A) == a
  > echoln(show(t((1, #A))) + " " + show(t((1, #B))))
  > let l(a: List[#A | #B]): Boolean = Cons(#A, Nil) == a
  > echoln(show(l(Cons(#A, Nil))) + " " + show(l(Cons(#B, Nil))))
  > let o(a: Option[#A | #B]): Boolean = Some(#B) == a
  > echoln(show(o(Some(#B))) + " " + show(o(None)))
  > let ap[A, B](x: A, f: (A) => B): B = f(x)
  > let h(c: #A(Int32) | #B): Boolean = ap(#A(1), fn(k) => k == c)
  > echoln(show(h(#A(1))) + " " + show(h(#A(2))) + " " + show(h(#B)))
  > let r(p: {x: Int32, k: #A | #B}): Boolean = {k = #A, x = 1} == p
  > echoln(show(r({x = 1, k = #A})) + " " + show(r({x = 1, k = #B})))
  > KEL
  $ diktor operand.kel
  rb
  rb
  true false
  true false
  true false
  true false false
  true false

行を閉じる文が比較より後にあってもよい。比較が、一般化しない内側の let、ブロックの中の式文、
無名関数の中にあっても、判定はトップレベルの宣言の終わりまで待つ:

  $ cat > stmtorder.kel <<'KEL'
  > let id[T](x: T): T = x
  > let f(a) = {
  >   let w = a.x
  >   a == a
  >   let b: {x: Int32, y: Int32} = a
  >   w
  > }
  > echoln(show(f({x = 1, y = 2})))
  > let g(v) = {
  >   let same = v == #A
  >   let w: #A | #B = v
  >   same
  > }
  > echoln(show(g(#A)) + " " + show(g(#B)))
  > let h() = {
  >   let o = id(#A)
  >   let e = { let k = fn() => o == o; k() }
  >   let d: #A = o
  >   e
  > }
  > echoln(show(h()))
  > let i(v: #A | #B) = {
  >   let x = fn() => v
  >   let y = x()
  >   let e = (#A == v)
  >   e
  > }
  > echoln(show(i(#A)) + " " + show(i(#B)))
  > KEL
  $ diktor stmtorder.kel
  1
  true false
  true
  true false
  $ cat > stmthead.kel <<'KEL'
  > type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > type instance Pur[Option[_]] { let pu(x) = Some(x) }
  > let f() = {
  >   let a = pu(1)
  >   let s = show(a)
  >   let t = fn() => show(a)
  >   let b: Option[Int32] = a
  >   s + t()
  > }
  > echoln(f())
  > KEL
  $ diktor stmthead.kel
  Some(1)Some(1)

再帰群、インスタンスのメソッド、パターン束縛、with の中でも同じである:

  $ cat > places.kel <<'KEL'
  > let rec f(c) = c == #Red
  > and g(x: #Red | #Blue): Boolean = f(x)
  > echoln(show(g(#Red)) + " " + show(g(#Blue)))
  > type class C[A] { val m: (A) => Boolean }
  > newtype Z = Z(#A | #B)
  > type instance C[Z] { let m(z) = { let Z(v) = z; let r = #A == v; r } }
  > echoln(show(m(Z(#A))) + " " + show(m(Z(#B))))
  > let id[T](x: T): T = x
  > let p(c: #A | #B) = {
  >   let (x, y) = (#A == c, c == #B)
  >   let _ = #A == c
  >   (x, y)
  > }
  > let (p1, p2) = p(#A)
  > echoln(show(p1) + " " + show(p2))
  > let k[A, E](f: (Int32) => A @ E): A @ E = f(1)
  > with n = k()
  > let o = id(#A)
  > let e = o == o
  > let d: #A = o
  > echoln(show(e))
  > KEL
  $ diktor places.kel
  true false
  true false
  true false
  true

型を分解して、行の決まっていない部分ごとに待つ。
k は内側の関数の型パラメータで、a はその外側の引数なので、a の行は内側の関数の終わりより後で閉じてよい:

  $ cat > parts.kel <<'KEL'
  > let f(a) = {
  >   let w = a.x
  >   let g[T: Eq](k: T): Boolean = Some((a, k)) == Some((a, k))
  >   let b: {x: Int32} = a
  >   g(1)
  > }
  > echoln(show(f({x = 1})))
  > KEL
  $ diktor parts.kel
  true

内側の関数の本体にだけ現れる型変数は、その関数の型で一般化されないので、待つのを妨げない。
数値リテラルの型は宣言の終わりに Int32 に決まる。MkP の型引数 A は、どこからも決まらないままでよい:

  $ cat > bodyvar.kel <<'KEL'
  > let f(c) = {
  >   let g() = {y = 1 extends c} == {y = 1 extends c}
  >   let b: {x: Int32} = c
  >   g()
  > }
  > echoln(show(f({x = 1})))
  > let f2(c) = {
  >   let g() = { let z = 1; let _ = {y = z extends c} == {y = z extends c}; z }
  >   let b: {x: Int32} = c
  >   g()
  > }
  > echoln(show(f2({x = 1})))
  > newtype P[A] = MkP(Int32)
  > type instance[A] Eq[P[_]] { let eq(p, q) = { let MkP(m) = p; let MkP(n) = q; m == n } }
  > let f3(c) = {
  >   let g() = {y = MkP(1) extends c} == {y = MkP(2) extends c}
  >   let b: {x: Int32} = c
  >   g()
  > }
  > echoln(show(f3({x = 1})))
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type instance Fu[Option[_]] { let mp(x, f) = x match { case Some(a) => Some(f(a)) case None => None } }
  > let f4(x) = {
  >   let g() = mp(x, fn(i) => 1) == mp(x, fn(i) => 2)
  >   let _: Option[String] = x
  >   g()
  > }
  > echoln(show(f4(Some("a"))))
  > KEL
  $ diktor bodyvar.kel
  true
  1
  false
  false

行が閉じないまま宣言が終われば、型エラーになる。#A == #B の型には、比べた後で決まったケースも現れる:

  $ cat > open1.kel <<'KEL'
  > let h() = #A == #A
  > KEL
  $ diktor open1.kel
  ! open1.kel:1:11: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > open2.kel <<'KEL'
  > let h() = #A == #B
  > KEL
  $ diktor open2.kel
  ! open2.kel:1:11: 型エラー: 行変数を含む型 #A | #B | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > open3.kel <<'KEL'
  > let f(v) = {
  >   v match { case #A => 1 case _ => 2 }
  >   v == v
  > }
  > KEL
  $ diktor open3.kel
  ! open3.kel:3:3: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]

トップレベルの宣言をまたいでは待たない。モジュールの本体の宣言と、トップレベルの式文も区切りになる:

  $ cat > across.kel <<'KEL'
  > let id[T](x: T): T = x
  > let o = id(#A)
  > let e = o == o
  > let d: #A = o
  > KEL
  $ diktor across.kel
  ! across.kel:3:9: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > acrossmod.kel <<'KEL'
  > let id[T](x: T): T = x
  > module M {
  >   let o = id(#A)
  >   let e = o == o
  >   let d: #A = o
  > }
  > KEL
  $ diktor acrossmod.kel
  ! acrossmod.kel:4:11: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > acrossstmt.kel <<'KEL'
  > type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > type instance Pur[Option[_]] { let pu(x) = Some(x) }
  > let a = pu(1)
  > echoln(show(a))
  > let b: Option[Int32] = a
  > KEL
  $ diktor acrossstmt.kel
  ! acrossstmt.kel:4:13: 型エラー: 制約 Show を [_F: Pur] _F[Int32] に付けられません(先頭が型変数の適用には制約を貼れません)
  [1]

内側の関数が一般化する行は、後で閉じることがないので、その関数の終わりで型エラーになる。
型パラメータで固定した行は、その場で型エラーになる:

  $ cat > inner.kel <<'KEL'
  > let f() = {
  >   let g[T](k: T): Boolean = #A(k) == #A(k)
  >   g(1)
  > }
  > KEL
  $ diktor inner.kel
  ! inner.kel:2:29: 型エラー: 行変数を含む型 #A(ς1) | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > rigid.kel <<'KEL'
  > let f[R](p: {x: Int32 extends R}): Boolean = p == p
  > KEL
  $ diktor rigid.kel
  ! rigid.kel:1:46: 型エラー: 行変数を含む型 {x: Int32 extends ς1} に Eq の構造的導出は適用できません(行が閉じていません)
  [1]

行が閉じた後で、中の型が Eq を持たないと分かれば、その理由を報告する。
比較の結果を let で束縛しても、内部エラーにならない:

  $ cat > noeq1.kel <<'KEL'
  > newtype N = MkN(Int32)
  > let f(c: #A(N) | #B) = {
  >   let r = #A(MkN(1)) == c
  >   r
  > }
  > KEL
  $ diktor noeq1.kel
  ! noeq1.kel:3:11: 型エラー: N は Eq のインスタンスではありません
  [1]
  $ cat > noeq2.kel <<'KEL'
  > newtype N = MkN(Int32)
  > let c: #A(N) | #B = #B
  > let t = #A(MkN(1)) == c
  > KEL
  $ diktor noeq2.kel
  ! noeq2.kel:3:9: 型エラー: N は Eq のインスタンスではありません
  [1]
  $ cat > noeq3.kel <<'KEL'
  > let f(c: #A(() => Int32) | #B) = {
  >   let (r, s) = (#A(fn() => 1) == c, 1)
  >   r
  > }
  > KEL
  $ diktor noeq3.kel
  ! noeq3.kel:2:17: 型エラー: () => Int32 @ {} は Eq のインスタンスではありません
  [1]
  $ cat > noeq4.kel <<'KEL'
  > let f[T](c: #A(T) | #B, x: T) = {
  >   let r = #A(x) == c
  >   r
  > }
  > KEL
  $ diktor noeq4.kel
  ! noeq4.kel:2:11: 型エラー: 型パラメータ ς1 は Eq のインスタンスではありません。[A: Eq] のように制約を書いてください
  [1]
  $ cat > noeq5.kel <<'KEL'
  > let f[R](c: #A | R) = {
  >   let r = #A == c
  >   r
  > }
  > KEL
  $ diktor noeq5.kel
  ! noeq5.kel:2:11: 型エラー: 行変数を含む型 #A | ς1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > noeq6.kel <<'KEL'
  > type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > newtype W[A] = W(A)
  > type instance Pur[W[_]] { let pu(x) = W(x) }
  > let f() = {
  >   let x = pu(1)
  >   let r = { let s = show(x); let b: W[Int32] = x; s }
  >   r
  > }
  > KEL
  $ diktor noeq6.kel
  ! noeq6.kel:6:26: 型エラー: W は Show のインスタンスではありません
  [1]

v の行は、比較の後の文で fe に渡すと閉じる。fe に渡す pure_ のエフェクト行は、名前で参照するときに開き、
k の束縛の終わりに閉じ直す。判定は k の束縛の終わりなので、N が Eq を持たないことを報告でき、Int32 なら受理する。
エフェクト行とデータの行は別のカインドなので、エフェクト行を閉じ直しても、ヴァリアントの行は閉じない。
reclose3 の fe は、ヴァリアントの行の末尾とエフェクト行の末尾を別の型パラメータにしてあり、v の行は開いたままになる:

  $ cat > reclose.kel <<'KEL'
  > newtype N = MkN(Int32)
  > let id[A](x: A): A = x
  > let fe[E](r: #A(N) | #B, g: () => Unit @ E): () => Unit @ E = g
  > let pure_(): Unit @ {} = ()
  > let k = {
  >   let v = id(#A(MkN(1)))
  >   let s = v == v
  >   fe(v, pure_)
  > }
  > KEL
  $ diktor reclose.kel
  ! reclose.kel:7:11: 型エラー: N は Eq のインスタンスではありません
  [1]
  $ cat > reclose2.kel <<'KEL'
  > let id[A](x: A): A = x
  > let fe[E](r: #A(Int32) | #B, g: () => Unit @ E): () => Unit @ E = g
  > let pure_(): Unit @ {} = ()
  > let f() = {
  >   let _ = {
  >     let v = id(#A(1))
  >     let s = v == v
  >     echoln(show(s))
  >     fe(v, pure_)
  >   }
  >   let k = {
  >     let v = id(#A(1))
  >     let s = v == v
  >     echoln(show(s))
  >     fe(v, pure_)
  >   }
  >   k()
  > }
  > f()
  > KEL
  $ diktor reclose2.kel
  true
  true
  $ cat > reclose3.kel <<'KEL'
  > newtype N = MkN(Int32)
  > let id[A](x: A): A = x
  > let fe[R, E](r: #A(N) | R, g: () => Unit @ E): () => Unit @ E = g
  > let pure_(): Unit @ {} = ()
  > let k = {
  >   let v = id(#A(MkN(1)))
  >   let s = v == v
  >   fe(v, pure_)
  > }
  > KEL
  $ diktor reclose3.kel
  ! reclose3.kel:7:11: 型エラー: 行変数を含む型 #A(N) | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]

待っていた判定が型変数に Eq を付け、その型変数が決まらなければ、曖昧な制約になる。
報告する位置は比較の式で、エラーになった宣言の型は表示しない:

  $ cat > amb.kel <<'KEL'
  > let id[A](x: A): A = x
  > let e = {
  >   let n = id(None)
  >   let v = id(#A(n))
  >   let s = v == v
  >   v match { case #A(_) => 1 }
  >   s
  > }
  > let z = 1
  > echoln("hi")
  > KEL
  $ diktor --type-check amb.kel
  id : (A) => A
  ! amb.kel:5:11: 型エラー: 曖昧な制約: Eq を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  [1]
  $ cat > ambstmt.kel <<'KEL'
  > let id[A](x: A): A = x
  > {
  >   let v = id(#A(id(None)))
  >   let s = v == v
  >   v match { case #A(_) => 1 }
  >   s
  > }
  > let z = 1
  > KEL
  $ diktor --type-check ambstmt.kel
  id : (A) => A
  ! ambstmt.kel:4:11: 型エラー: 曖昧な制約: Eq を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  [1]

その型変数が宣言の型に現れるときは、後の宣言が型を決めればよい。決まらなければ、ファイルの終わりで型エラーになる。
比較より先に行を閉じたときと同じである:

  $ cat > later.kel <<'KEL'
  > let id[A](x: A): A = x
  > let cl[A](x: #A(Option[A])): Unit = ()
  > let e = { let v = id(#A(None)); let s = v == v; cl(v); v }
  > let w: #A(Option[Int32]) = e
  > echoln(show(e == w))
  > KEL
  $ diktor later.kel
  true
  $ cat > never.kel <<'KEL'
  > let id[A](x: A): A = x
  > let cl[A](x: #A(Option[A])): Unit = ()
  > let e = { let v = id(#A(None)); let s = v == v; cl(v); v }
  > let z = 1
  > KEL
  $ diktor --type-check never.kel
  id : (A) => A
  cl : (#A(Option[A])) => {}
  e : [_A: Eq] #A(Option[_A])
  z : Int32
  ! never.kel:3:41: 型エラー: 曖昧な制約: Eq を満たす型が決まりません(一般化しない束縛か式文の型変数です。注釈で型を決めてください)
  [1]

型エラーの位置は、制約を要求したノードの中で、最も内側のノードの位置である:

  $ cat > loc1.kel <<'KEL'
  > let f(r) = {
  >   r == r
  >   let {
  >     a = {
  >       c,
  >       d
  >     },
  >     b
  >   } = r
  >   1
  > }
  > KEL
  $ diktor loc1.kel
  ! loc1.kel:3:7: 型エラー: 行変数を含む型 {a: {c: _A, d: _B extends _R1}, b: _C extends _R2} に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > loc2.kel <<'KEL'
  > let f(r) = {
  >   r == r
  >   r match {
  >     case {
  >       a = #A,
  >       b
  >     } => 1
  >   }
  > }
  > KEL
  $ diktor loc2.kel
  ! loc2.kel:4:10: 型エラー: 行変数を含む型 {a: #A, b: _A extends _R1} に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > loc3.kel <<'KEL'
  > let need[A: Eq](x: A, k: (A) => Int32): Int32 = k(x)
  > let f(p, q) = {
  >   need(p,
  >     fn({
  >       a,
  >       b
  >     }) => 1)
  > }
  > KEL
  $ diktor loc3.kel
  ! loc3.kel:4:8: 型エラー: 行変数を含む型 {a: _A, b: _B extends _R1} に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > loc4.kel <<'KEL'
  > let f(r) = {
  >   r == r
  >   r match {
  >     case #A({a, b}) => 1
  >     case _ => 2
  >   }
  > }
  > KEL
  $ diktor loc4.kel
  ! loc4.kel:4:10: 型エラー: 行変数を含む型 #A({a: _A, b: _B extends _R1}) | _R2 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]
  $ cat > loc5.kel <<'KEL'
  > let need[A: Eq](x: A, k: (A) => Int32): Int32 = k(x)
  > let g(p) = {
  >   need(p, fn(z) =>
  >      {z with a =
  >          1 }.b)
  > }
  > KEL
  $ diktor loc5.kel
  ! loc5.kel:4:6: 型エラー: 行変数を含む型 {a: _A, b: Int32 extends _R1} に Eq の構造的導出は適用できません(行が閉じていません)
  [1]

import したファイルの宣言も、同じ規則で判定する:

  $ cat > lib.kel <<'KEL'
  > pub let is_red(c: #Red | #Blue): Boolean = #Red == c
  > KEL
  $ cat > use.kel <<'KEL'
  > from "./lib" import is_red
  > let f(c: #Red | #Blue) = { let r = is_red(c) == (#Red == c); r }
  > echoln(show(f(#Red)) + " " + show(f(#Blue)))
  > KEL
  $ diktor use.kel
  true true

--prelude で渡したファイルの宣言にも、同じ規則を使う:

  $ cat > pre.kel <<'KEL'
  > effect Print = { print: (String) => {} }
  > let is_red(c: #Red | #Blue): Boolean = #Red == c
  > KEL
  $ printf 'let x: Boolean = is_red(#Red)\n' > usepre.kel
  $ diktor --type-check --prelude pre.kel usepre.kel
  x : Boolean

対話的な実行でも、入力と :type の判定の結果が一致する。型エラーになった入力は、後の入力に影響しない:

  $ cat > in.txt <<'IN'
  > let c: #Red | #Blue = #Red
  > :type #Red == c
  > #Red == c
  > :type #A == #A
  > #A == #A
  > newtype N = MkN(Int32)
  > let v: #A(N) | #B = #B
  > let t = #A(MkN(1)) == v
  > t
  > #Red == c
  > let id[A](x: A): A = x
  > let fe[E](r: #A(N) | #B, g: () => Unit @ E): () => Unit @ E = g
  > let pure_(): Unit @ {} = ()
  > let k = { let v = id(#A(MkN(1))); let s = v == v; fe(v, pure_) }
  > :type { let k = { let v = id(#A(MkN(1))); let s = v == v; fe(v, pure_) }; 1 }
  > 1 + 1
  > IN
  $ diktor --repl < in.txt
  c : #Red | #Blue = #Red
  Boolean
  _ : Boolean = true
  ! <stdin>:4:7: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  ! <stdin>:5:1: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  v : #A(N) | #B = #B
  ! <stdin>:8:9: 型エラー: N は Eq のインスタンスではありません
  ! <stdin>:9:1: 型エラー: 未束縛の変数: t
  _ : Boolean = true
  id : (A) => A = <fn>
  fe : (#A(N) | #B, () => {} @ R1) => () => {} @ R1 = <fn>
  pure_ : () => {} @ {} = <fn>
  ! <stdin>:14:43: 型エラー: N は Eq のインスタンスではありません
  ! <stdin>:15:51: 型エラー: N は Eq のインスタンスではありません
  _ : Int32 = 2

let rec の束縛の型パラメータを含む行が閉じないときも、型エラーになる。再帰群は、束縛ごとに型パラメータの
固定を解いてから制約を判定するので、診断は型パラメータを型の表示と同じ名前で書く:

  $ cat > recparam.kel <<'KEL'
  > let rec f[T: Eq](k: T, h) = h(0) == #A(k)
  > KEL
  $ diktor recparam.kel
  ! recparam.kel:1:29: 型エラー: 行変数を含む型 [A: Eq] #A(A) | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  [1]

数値リテラルの制約は、先頭が型変数の適用に対しては待たない。数値型は型の適用の形にならないので、
先頭が何に決まっても満たされないからである:

  $ cat > litapp.kel <<'KEL'
  > type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > let f() = { let l = Cons(1, Cons(pu(true), Nil)); 2 }
  > KEL
  $ diktor litapp.kel
  ! litapp.kel:2:21: 型エラー: 制約 Integral を [_F: Pur] _F[Boolean] に付けられません(先頭が型変数の適用には制約を貼れません)
  [1]

1 つの宣言の中に、長い列でつながったエフェクト行と、一般化しない束縛が多くあっても、型検査は短い時間で終わる:

  $ python3 - > chain.kel <<'PY'
  > n = 4000
  > print('let idd[A](x: A): A = x')
  > print('let pure0(): Int32 @ {} = 0')
  > print('let f(): Int32 = {')
  > print('  let a = ' + 'Cons(pure0, ' * n + 'Nil' + ')' * n)
  > for i in range(n): print(f'  let b{i} = idd(fn() => 1)')
  > print('  1')
  > print('}')
  > PY
  $ timeout 20 diktor --type-check chain.kel
  idd : (A) => A
  pure0 : () => Int32 @ {}
  f : () => Int32
