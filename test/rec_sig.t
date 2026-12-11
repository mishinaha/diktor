再帰群の中からの、完全なシグネチャを持つ束縛への参照のテストである(§6.3)。
完全なシグネチャ(各引数と返り値の型と、最も外側の行を注釈した束縛。§6.4)を持つ束縛は、
再帰群の中からも、群の外からと同じ一般化した型で参照する。

多相再帰。自分を別の型で呼ぶ:

  $ cat > rs1.kel <<'KEL'
  > let rec depth[A](x: A, n: Int32): Int32 @ {} = if n == 0 then 0 else 1 + depth(Some(x), n - 1)
  > echoln(show(depth(1, 3)))
  > KEL
  $ diktor rs1.kel; echo "exit: $?"
  3
  exit: 0

束縛を書いた順序によらず、前の束縛から後ろの束縛を多相に呼べる:

  $ cat > rs2.kel <<'KEL'
  > let rec f(n: Int32): String @ {} = g(n) + g("s") + g(true)
  > and g[T: Show](x: T): String @ {} = show(x)
  > echoln(f(1))
  > KEL
  $ diktor rs2.kel; echo "exit: $?"
  1strue
  exit: 0
  $ cat > rs3.kel <<'KEL'
  > let rec g[T: Show](x: T): String @ {} = show(x)
  > and f(n: Int32): String @ {} = g(n) + g("s") + g(true)
  > echoln(f(1))
  > KEL
  $ diktor rs3.kel; echo "exit: $?"
  1strue
  exit: 0

ブロックの中の再帰群と module の中の再帰群でも同じである。インスタンスのメソッドの再帰群は、
メソッドが自分の型パラメータを持てないので、結果の変わらない形だけを置く:

  $ cat > rs4.kel <<'KEL'
  > let blk(): String @ {} = {
  >   let rec f(n: Int32): String @ {} = g(n) + g("s")
  >   and g[T: Show](x: T): String @ {} = show(x)
  >   f(1)
  > }
  > module M {
  >   pub let rec f(n: Int32): String = g(n) + g("s")
  >   and g[T: Show](x: T): String @ {} = show(x)
  > }
  > type class Two[A] { val one: (A) => String; val two: (A) => String }
  > type instance Two[Int32] {
  >   let rec one(n: Int32): String @ {} = two(n) + show(pick(n, "x")) + pick("y", n)
  >   and two(n: Int32): String @ {} = "2"
  > }
  > let pick[A, B](a: A, b: B): A @ {} = a
  > echoln(blk() + " " + M.f(2) + " " + one(3))
  > KEL
  $ diktor rs4.kel; echo "exit: $?"
  1s 2s 23y
  exit: 0

値束縛も、型を注釈して先頭の矢印の @ を書けば、完全なシグネチャを持つ。
値束縛は型パラメータを宣言できないので、結果の変わらない形を置く:

  $ cat > rs5.kel <<'KEL'
  > let rec f: (Int32) => String @ {} = fn(n) => g(n) + g(n + 1)
  > and g: (Int32) => String @ {} = fn(n) => show(n)
  > echoln(f(1))
  > KEL
  $ diktor rs5.kel; echo "exit: $?"
  12
  exit: 0

完全なシグネチャを持たない束縛は、前の束縛からは単相に参照する。
g の最も外側の @ を省くと、f からの 2 つの呼び出しが g の型パラメータを別々の型に決められず、型エラーになる:

  $ cat > rs6.kel <<'KEL'
  > let rec f(n: Int32): String @ {} = g(n) + g("s")
  > and g[T: Show](x: T): String = show(x)
  > echoln(f(1))
  > KEL
  $ diktor rs6.kel; echo "exit: $?"
  ! rs6.kel:1:45: 型エラー: 型が一致しません: String と Int32
  exit: 1

同じ 2 つの束縛を逆の順に書くと、後ろの f からの参照は g の型パラメータを具体化するので、型検査に通る:

  $ cat > rs6b.kel <<'KEL'
  > let rec g[T: Show](x: T): String = show(x)
  > and f(n: Int32): String @ {} = g(n) + g("s")
  > echoln(f(1))
  > KEL
  $ diktor rs6b.kel; echo "exit: $?"
  1s
  exit: 0

pub の束縛は、最も外側の @ を省いても完全なシグネチャを持つ(pub let rec の群は、すべての束縛が pub になる)。
pub だけで完全になる g への前からの参照と、
pub の束縛の多相再帰:

  $ cat > rs6c.kel <<'KEL'
  > module M {
  >   pub let rec f(n: Int32): String = g(n) + g("s")
  >   and g[T: Show](x: T): String = show(x)
  >   pub let rec depth[A](x: A, n: Int32): Int32 = if n == 0 then 0 else 1 + depth(Some(x), n - 1)
  > }
  > echoln(M.f(1) + show(M.depth(1, 2)))
  > KEL
  $ diktor rs6c.kel; echo "exit: $?"
  1s2
  exit: 0

完全な束縛と完全でない束縛が混じる群。完全でない h は単相で、完全な g は多相である:

  $ cat > rs7.kel <<'KEL'
  > let rec f(n: Int32): String @ {} = h(n) + g("s") + g(n)
  > and h(m) = g(m)
  > and g[T: Show](x: T): String @ {} = show(x)
  > echoln(f(1))
  > KEL
  $ diktor rs7.kel; echo "exit: $?"
  1s1
  exit: 0

制約の付いた型パラメータは、参照の引数か返り値の型から決まらなければならない。群の中からの参照でも同じである。
決まらない参照は、曖昧な制約の型エラーになり、診断はその参照を指す:

  $ cat > rs8.kel <<'KEL'
  > let rec f[A: Show](xs: List[A], n: Int32): Int32 @ {} = if n == 0 then 0 else f(Nil, n - 1)
  > echoln(show(f(Cons(1, Nil), 2)))
  > KEL
  $ diktor rs8.kel; echo "exit: $?"
  ! rs8.kel:1:79: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1

型を注釈した束縛に置いてから渡せば、型が決まって通る:

  $ cat > rs9.kel <<'KEL'
  > let rec f[A: Show](xs: List[A], n: Int32): Int32 @ {} = if n == 0 then 0 else { let e: List[A] = Nil; f(e, n - 1) }
  > echoln(show(f(Cons(1, Nil), 2)))
  > KEL
  $ diktor rs9.kel; echo "exit: $?"
  0
  exit: 0

診断の位置は、決まらない型変数を型に含み、クラスがその変数の制約に含まれる参照のうち、最初のものである。
前提を持たないインスタンス Show[Proxy[_]] の参照は、原因ではないので選ばない:

  $ cat > rs10.kel <<'KEL'
  > newtype Proxy[A] = Proxy
  > type instance[A] Show[Proxy[_]] { let show(p) = "P" }
  > let eqp[A: Eq](p: Proxy[A]): Boolean @ {} = true
  > let f(): String @ {} = (fn(e) => show(e) + show(eqp(e)))(Proxy)
  > echoln(f())
  > KEL
  $ diktor rs10.kel; echo "exit: $?"
  ! rs10.kel:4:49: 型エラー: 曖昧な制約: Eq を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1

決まらない型変数が 2 つあるときは、位置が前にある参照のものを報告する。同じ参照が 2 つの変数に制約を付けたときは、
メッセージの小さいほうを報告する:

  $ cat > rs10b.kel <<'KEL'
  > let g[A: Show, B: Show](x: List[A], y: List[B]): Int32 @ {} = 0
  > let f(): Int32 @ {} = (fn(a, b) => { show(b); show(a); g(a, b) })(Nil, Nil)
  > KEL
  $ diktor rs10b.kel; echo "exit: $?"
  ! rs10b.kel:2:38: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1
  $ cat > rs10c.kel <<'KEL'
  > let rec f[A: Show, B: Eq](xs: List[A], ys: List[B], n: Int32): Int32 @ {} = if n == 0 then 0 else f(Nil, Nil, n - 1)
  > KEL
  $ diktor rs10c.kel; echo "exit: $?"
  ! rs10c.kel:1:99: 型エラー: 曖昧な制約: Eq を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1

注釈が本体と合わない束縛は、その束縛の検査で型エラーになる:

  $ cat > rs11.kel <<'KEL'
  > let rec f(n: Int32): String @ {} = g(n)
  > and g[T](x: T): String @ {} = x
  > KEL
  $ diktor rs11.kel; echo "exit: $?"
  ! rs11.kel:2:5: 型エラー: スコープ付きの型が一致しません: String と ς1
  exit: 1

完全なシグネチャと型パラメータを持つ束縛を、前にある完全でない束縛が 2 回参照する群。
2 つの参照は別々に具体化されるので、w と v の型はつながらない。v は Int32 に決まり、2147483647 + 1 は折り返す:

  $ cat > rs12.kel <<'KEL'
  > let rec f(w, v) = { g(w); g(v) }
  > and g[T](x: T): T @ {} = x
  > echoln(show(f(1i64, 2147483647) + 1))
  > KEL
  $ diktor rs12.kel; echo "exit: $?"
  -2147483648
  exit: 0

完全でない束縛が自分からしか参照されない群は、束縛の順序を変えても結果が変わらない:

  $ cat > rs13a.kel <<'KEL'
  > let rec f(n: Int32): Int32 @ {} = g(n) + g("s")
  > and g[T](x: T): Int32 @ {} = 1
  > and k(n) = if n == 0 then 0 else k(n - 1)
  > echoln(show(f(3) + k(2)))
  > KEL
  $ cat > rs13b.kel <<'KEL'
  > let rec k(n) = if n == 0 then 0 else k(n - 1)
  > and g[T](x: T): Int32 @ {} = 1
  > and f(n: Int32): Int32 @ {} = g(n) + g("s")
  > echoln(show(f(3) + k(2)))
  > KEL
  $ diktor rs13a.kel; diktor rs13b.kel; echo "exit: $?"
  2
  2
  exit: 0

対話的な実行と、KIR を経由する実行でも同じである:

  $ diktor --repl <<'KEL'
  > let rec f(n: Int32): String @ {} = g(n) + g("s") and g[T: Show](x: T): String @ {} = show(x)
  > f(1)
  > let rec p[A: Show](xs: List[A], n: Int32): Int32 @ {} = if n == 0 then 0 else p(Nil, n - 1)
  > KEL
  f : (Int32) => String @ {} = <fn>
  g : [A: Show] (A) => String @ {} = <fn>
  _ : String = "1s"
  ! <stdin>:3:79: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  $ diktor --via-ir rs2.kel; diktor --via-ir rs4.kel; diktor --via-ir rs12.kel
  1strue
  1s 2s 23y
  -2147483648
