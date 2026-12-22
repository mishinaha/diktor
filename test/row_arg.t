RecordRow のパラメータへの型引数にはレコード型を、VariantRow のパラメータへの型引数にはヴァリアント型を書く(§3.2)。
型引数を型として読み、その行をパラメータに渡す。
型検査器は、行の型引数を同じ書き方で表示する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

RecordRow のパラメータには、レコード型(a、b)、中に行だけを持つ形(c)、タプル型(d)、レコード型に展開されるエイリアス
(e、f、g)、行の型パラメータ(h、i)、空のレコード型(j、k、l)を書ける:

  $ cat > recarg.kel <<'KEL'
  > newtype N[R: RecordRow] = N({a: Int32 extends R})
  > type Point = {x: Int32}
  > let a(p: N[{x: Int32}]): Int32 = 1
  > let b[S](p: N[{x: Int32 extends S}]): Int32 = 1
  > let c(p: N[{extends {x: Int32}}]): Int32 = 1
  > let d(p: N[(Int32, String)]): Int32 = 1
  > let e(p: N[Point]): Int32 = 1
  > let f(p: N[{extends Point}]): Int32 = 1
  > let g(p: N[{y: String extends Point}]): Int32 = 1
  > let h[S](p: N[S]): Int32 = 1
  > let i[S](p: N[{extends S}]): Int32 = 1
  > let j(p: N[{}]): Int32 = 1
  > let k(p: N[()]): Int32 = 1
  > let l(p: N[Unit]): Int32 = 1
  > KEL
  $ diktor --type-check recarg.kel
  a : (N[{x: Int32}]) => Int32
  b : (N[{x: Int32 extends R1}]) => Int32
  c : (N[{x: Int32}]) => Int32
  d : (N[(Int32, String)]) => Int32
  e : (N[{x: Int32}]) => Int32
  f : (N[{x: Int32}]) => Int32
  g : (N[{y: String, x: Int32}]) => Int32
  h : (N[R1]) => Int32
  i : (N[R1]) => Int32
  j : (N[{}]) => Int32
  k : (N[{}]) => Int32
  l : (N[{}]) => Int32

VariantRow のパラメータには、ヴァリアント型(a、b、c)、ヴァリアント型に展開されるエイリアス(d、e)、行の型パラメータ(f)を書ける。
空のヴァリアント型を書く構文はないので、空の行は {} と書く(g、h):

  $ cat > vararg.kel <<'KEL'
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > type Sh = #A | #B(Int32)
  > let a(p: V[#A]): Int32 = 1
  > let b(p: V[#A | #B(Int32)]): Int32 = 1
  > let c[S](p: V[#A | S]): Int32 = 1
  > let d(p: V[Sh]): Int32 = 1
  > let e(p: V[#C | Sh]): Int32 = 1
  > let f[S](p: V[S]): Int32 = 1
  > let g(p: V[{}]): Int32 = 1
  > let h(p: V[()]): Int32 = 1
  > KEL
  $ diktor --type-check vararg.kel
  a : (V[#A]) => Int32
  b : (V[#A | #B(Int32)]) => Int32
  c : (V[#A | R1]) => Int32
  d : (V[#A | #B(Int32)]) => Int32
  e : (V[#C | #A | #B(Int32)]) => Int32
  f : (V[R1]) => Int32
  g : (V[{}]) => Int32
  h : (V[{}]) => Int32

{extends …} はレコード型の形なので、中が行の型パラメータでも空の行でも、VariantRow のパラメータには書けない。
newtype のパラメータ(extparam から extnest)でも、本体で使わないパラメータ(extunused)でも、
型エイリアスのパラメータ(extalias)でも同じである:

  $ ext() {
  >   { printf 'newtype V[Q: VariantRow] = V(#Z | Q)\nnewtype P[Q: VariantRow] = P\ntype W[Q: VariantRow] = #Z | Q\n'
  >     printf '%s\n' "$2"; } > $1.kel
  >   diktor --type-check $1.kel
  > }
  $ ext extparam 'let f[S](p: V[{extends S}]): Int32 = 1'
  ! extparam.kel:4:15: 型エラー: ヴァリアントの行の位置に、{extends …} の形は書けません(行の型パラメータは名前だけで、空の行は {} で書いてください)
  [1]
  $ ext extempty 'let f(p: V[{extends {}}]): Int32 = 1'
  ! extempty.kel:4:12: 型エラー: ヴァリアントの行の位置に、{extends …} の形は書けません(行の型パラメータは名前だけで、空の行は {} で書いてください)
  [1]
  $ ext extunit 'let f(p: V[{extends ()}]): Int32 = 1'
  ! extunit.kel:4:12: 型エラー: ヴァリアントの行の位置に、{extends …} の形は書けません(行の型パラメータは名前だけで、空の行は {} で書いてください)
  [1]
  $ ext extnest 'let f[S](p: V[{extends {extends S}}]): Int32 = 1'
  ! extnest.kel:4:15: 型エラー: ヴァリアントの行の位置に、{extends …} の形は書けません(行の型パラメータは名前だけで、空の行は {} で書いてください)
  [1]
  $ ext extunused 'let f[S](p: P[{extends S}]): Int32 = 1'
  ! extunused.kel:4:15: 型エラー: ヴァリアントの行の位置に、{extends …} の形は書けません(行の型パラメータは名前だけで、空の行は {} で書いてください)
  [1]
  $ ext extalias 'let f[S](p: W[{extends S}]): Int32 = 1'
  ! extalias.kel:4:15: 型エラー: ヴァリアントの行の位置に、{extends …} の形は書けません(行の型パラメータは名前だけで、空の行は {} で書いてください)
  [1]
  $ ext extok 'let f[S](p: V[S], q: P[S], r: W[S], s: V[{}]): Int32 = 1'
  f : (V[R1], P[R1], #Z | R1, V[{}]) => Int32

行の種類に合わない型は、パラメータのカインドと並べて報告する。
空のレコード型に展開される型を VariantRow のパラメータに書いたとき(varunit、varemp)は、{} を直接書くことを案内する:

  $ bad() {
  >   { printf 'newtype N[R: RecordRow] = N({a: Int32 extends R})\nnewtype V[Q: VariantRow] = V(#Z | Q)\n'
  >     printf 'type Point = {x: Int32}\ntype Sh = #A | #B(Int32)\ntype U = {}\n'
  >     printf 'type AN[R: RecordRow] = N[R]\ntype AV[Q: VariantRow] = #Z | Q\n%s\n' "$2"; } > $1.kel
  >   diktor --type-check $1.kel
  > }
  $ bad recint 'let f(p: N[Int32]): Int32 = 1'
  ! recint.kel:8:10: 型エラー: 型構成子 N の第1引数のカインドが一致しません: RecordRow を期待しましたが Int32 はレコード型ではありません
  [1]
  $ bad recsh 'let f(p: N[Sh]): Int32 = 1'
  ! recsh.kel:8:10: 型エラー: 型構成子 N の第1引数のカインドが一致しません: RecordRow を期待しましたが #A | #B(Int32) はレコード型ではありません
  [1]
  $ bad receff 'let f(p: N[{Print}]): Int32 = 1'
  ! receff.kel:8:12: 型エラー: レコードの行の位置に、エフェクト行は書けません
  [1]
  $ bad recarrow 'let f(p: N[() => Int32 @ {}]): Int32 = 1'
  ! recarrow.kel:8:10: 型エラー: 型構成子 N の第1引数のカインドが一致しません: RecordRow を期待しましたが () => Int32 @ {} はレコード型ではありません
  [1]
  $ bad recunknown 'let f(p: N[{x: Nope}]): Int32 = 1'
  ! recunknown.kel:8:16: 型エラー: 未知の型: Nope
  [1]
  $ bad varint 'let f(p: V[Int32]): Int32 = 1'
  ! varint.kel:8:10: 型エラー: 型構成子 V の第1引数のカインドが一致しません: VariantRow を期待しましたが Int32 はヴァリアント型ではありません
  [1]
  $ bad varpoint 'let f(p: V[Point]): Int32 = 1'
  ! varpoint.kel:8:10: 型エラー: 型構成子 V の第1引数のカインドが一致しません: VariantRow を期待しましたが {x: Int32} はヴァリアント型ではありません
  [1]
  $ bad vartuple 'let f(p: V[(Int32, Int32)]): Int32 = 1'
  ! vartuple.kel:8:10: 型エラー: 型構成子 V の第1引数のカインドが一致しません: VariantRow を期待しましたが (Int32, Int32) はヴァリアント型ではありません
  [1]
  $ bad varunit 'let f(p: V[Unit]): Int32 = 1'
  ! varunit.kel:8:10: 型エラー: 型構成子 V の第1引数のカインドが一致しません: VariantRow を期待しましたが {} はヴァリアント型ではありません(空の行は {} と直接書いてください)
  [1]
  $ bad varemp 'let f(p: V[U]): Int32 = 1'
  ! varemp.kel:8:10: 型エラー: 型構成子 V の第1引数のカインドが一致しません: VariantRow を期待しましたが {} はヴァリアント型ではありません(空の行は {} と直接書いてください)
  [1]
  $ bad vareff 'let f(p: V[{Print}]): Int32 = 1'
  ! vareff.kel:8:12: 型エラー: ヴァリアントの行の位置に、エフェクト行は書けません
  [1]
  $ bad aliasrec 'let f(p: AN[Sh]): Int32 = 1'
  ! aliasrec.kel:8:10: 型エラー: 型エイリアス AN の型引数のカインドが一致しません: RecordRow を期待しましたが #A | #B(Int32) はレコード型ではありません
  [1]
  $ bad aliasvar 'let f(p: AV[Point]): Int32 = 1'
  ! aliasvar.kel:8:10: 型エラー: 型エイリアス AV の型引数のカインドが一致しません: VariantRow を期待しましたが {x: Int32} はヴァリアント型ではありません
  [1]
  $ bad aliasemp 'let f(p: AV[U]): Int32 = 1'
  ! aliasemp.kel:8:10: 型エラー: 型エイリアス AV の型引数のカインドが一致しません: VariantRow を期待しましたが {} はヴァリアント型ではありません(空の行は {} と直接書いてください)
  [1]

行の型パラメータの種類が違うときと、行でない型パラメータを書いたときは、型パラメータの名前で報告する:

  $ bad clashrec 'let f[S](p: N[S], q: #A | S): Int32 = 1'
  ! clashrec.kel:8:22: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): S
  [1]
  $ bad clashvar 'let f[S](p: V[S], q: {extends S}): Int32 = 1'
  ! clashvar.kel:8:22: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): S
  [1]
  $ bad clasheff 'let f[S](p: N[{x: Int32 extends S}], q: () => Int32 @ S): Int32 = 1'
  ! clasheff.kel:8:55: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): S
  [1]
  $ bad clashty 'let f[S](q: S, p: N[S]): Int32 = 1'
  ! clashty.kel:8:21: 型エラー: 型パラメータ S のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に S: RecordRow と書いてください)
  [1]

RecordRow のパラメータの {extends X} は、レコード型の extends の右と同じ規則で読む。
X が EffectRow のエイリアスのとき(exteff1)、module で修飾した EffectRow のエイリアスのとき(exteff2)、
エフェクト名のとき(exteff3)の診断は、レコード型に書いたとき(exteff4 から exteff6)と同じである:

  $ exteff() {
  >   { printf 'module M {\n  pub type W: EffectRow = {}\n}\nnewtype N[R: RecordRow] = N({a: Int32 extends R})\n'
  >     printf 'type W: EffectRow = {}\nlet f(x: %s): Int32 = 1\n' "$2"; } > $1.kel
  >   diktor --type-check $1.kel
  > }
  $ exteff exteff1 'N[{extends W}]'
  ! exteff1.kel:6:12: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]
  $ exteff exteff2 'N[{extends M.W}]'
  ! exteff2.kel:6:12: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]
  $ exteff exteff3 'N[{extends Print}]'
  ! exteff3.kel:6:21: 型エラー: 未知の型: Print
  [1]
  $ exteff exteff4 '{b: Int32 extends W}'
  ! exteff4.kel:6:10: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]
  $ exteff exteff5 '{b: Int32 extends M.W}'
  ! exteff5.kel:6:10: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]
  $ exteff exteff6 '{b: Int32 extends Print}'
  ! exteff6.kel:6:28: 型エラー: 未知の型: Print
  [1]

型エイリアスのパラメータを通して渡しても、同じ型になる。エイリアスの本体に書いたパラメータ R は、
どの行を渡しても RecordRow のパラメータである。1 段(a、b、c)、2 段(d、e)、行を足すエイリアス(f)、
module で修飾したエイリアスと型(g、h、i)、ヴァリアントの行(j、k)のどれも受理される:

  $ cat > through.kel <<'KEL'
  > newtype N[R: RecordRow] = N({a: Int32 extends R})
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > module M {
  >   pub newtype In[R: RecordRow] = In({a: Int32 extends R})
  >   pub type T[R: RecordRow] = In[R]
  >   pub type Point = {x: Int32}
  > }
  > type T1[R: RecordRow] = N[R]
  > type T2[R: RecordRow] = T1[R]
  > type Add[R: RecordRow] = N[{t: String extends R}]
  > type W1[Q: VariantRow] = V[Q]
  > type W2[Q: VariantRow] = W1[#C | Q]
  > let a(p: T1[{x: Int32}]): N[{x: Int32}] = p
  > let b(p: T1[(Int32, String)]): N[(Int32, String)] = p
  > let c(p: T1[{}]): N[{}] = p
  > let d(p: T2[{x: Int32}]): N[{x: Int32}] = p
  > let e[S](p: T2[{x: Int32 extends S}]): N[{x: Int32 extends S}] = p
  > let f(p: Add[{x: Int32}]): N[{x: Int32, t: String}] = p
  > let g(p: M.T[M.Point]): M.In[{x: Int32}] = p
  > let h(p: N[M.Point]): N[{x: Int32}] = p
  > let i[S](p: M.T[{x: Int32 extends S}]): M.In[{x: Int32 extends S}] = p
  > let j(p: W2[#A | #B(Int32)]): V[#A | #B(Int32) | #C] = p
  > let k(p: W2[{}]): V[#C] = p
  > KEL
  $ diktor --type-check through.kel
  a : (N[{x: Int32}]) => N[{x: Int32}]
  b : (N[(Int32, String)]) => N[(Int32, String)]
  c : (N[{}]) => N[{}]
  d : (N[{x: Int32}]) => N[{x: Int32}]
  e : (N[{x: Int32 extends R1}]) => N[{x: Int32 extends R1}]
  f : (N[{t: String, x: Int32}]) => N[{x: Int32, t: String}]
  g : (M.In[{x: Int32}]) => M.In[{x: Int32}]
  h : (N[{x: Int32}]) => N[{x: Int32}]
  i : (M.In[{x: Int32 extends R1}]) => M.In[{x: Int32 extends R1}]
  j : (V[#C | #A | #B(Int32)]) => V[#A | #B(Int32) | #C]
  k : (V[#C]) => V[#C]

型宣言より前で使う形、newtype どうしの相互再帰、自分自身への再帰でも、型引数の読み方は宣言の順序によらない:

  $ cat > forward.kel <<'KEL'
  > type Early = N[{x: Int32}]
  > newtype Use = Use(N[Pt], V[#A | #B(Pt)])
  > newtype Od[R: RecordRow] = OdNil | Od({a: Int32 extends R}, Ev[R])
  > newtype Ev[R: RecordRow] = Ev(Od[R], N[{t: Int32 extends R}])
  > newtype Grow[R: RecordRow] = Stop | Grow(Grow[{g: Int32 extends R}])
  > newtype N[R: RecordRow] = N({a: Int32 extends R})
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > type Pt = {x: Int32}
  > let f(p: Early): N[Pt] = p
  > let g(p: Od[{x: Int32}]): Ev[{x: Int32}] = Ev(p, N({a = 1, t = 2, x = 3}))
  > let h = Use(N({a = 1, x = 2}), V(#B({x = 3})))
  > KEL
  $ diktor --type-check forward.kel
  f : (N[{x: Int32}]) => N[{x: Int32}]
  g : (Od[{x: Int32}]) => Ev[{x: Int32}]
  h : Use

行の型引数を持つ型の値を作り、取り出せる。型引数のラベルの順序は、型の同一性に影響しない(q):

  $ cat > runarg.kel <<'KEL'
  > newtype N[R: RecordRow] = N({a: Int32 extends R})
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > type class Get[A] { val get: (A, N[{x: Int32}]) => Int32 }
  > type instance Get[Int32] { let get(k, p) = p match { case N(r) => r.x + k } }
  > effect Ask = { ask: (V[#A | #B(Int32)]) => N[{x: Int32}] }
  > let mk(x: Int32): N[{x: Int32, y: String}] = N({a = 1, x = x, y = "s"})
  > let q(p: N[{y: String, x: Int32}]): String = p match { case N(r) => show(r.a + r.x) + r.y }
  > let code(v: V[#A | #B(Int32)]): Int32 = v match {
  >   case V(#Z) => 0
  >   case V(#A) => 1
  >   case V(#B(n)) => n
  > }
  > let tup(p: N[(Int32, String)]): String = p match { case N(r) => show(r._0) + r._1 }
  > echoln(q(mk(2)))
  > echoln(show(code(V(#Z)) + code(V(#A)) + code(V(#B(40)))))
  > echoln(show(get(1, N({a = 1, x = 6}))))
  > let r = perform Ask.ask(V(#B(5))) handle { case Ask.ask(v) => resume(N({a = 0, x = code(v)})) }
  > echoln(r match { case N(p) => show(p.x) })
  > KEL
  $ diktor runarg.kel
  3s
  41
  7
  5

VariantRow のパラメータへの型引数で、ありうるケースがすべて分かるので、足りないケースを報告する:

  $ cat > exharg.kel <<'KEL'
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > let f(v: V[#A | #B(Int32)]): Int32 = v match {
  >   case V(#Z) => 0
  >   case V(#A) => 1
  > }
  > KEL
  $ diktor --type-check exharg.kel
  f : (V[#A | #B(Int32)]) => Int32
  ⚠ match が非網羅的です。たとえば V(#B(_)) が漏れています

型の表示。行の型引数は、パラメータのカインドに合わせて、レコード型かヴァリアント型の書き方で表示する。
行変数だけの行は変数名、空の行は {} である。EffectRow のパラメータでは、エフェクト行の書き方のままである:

  $ cat > showarg.kel <<'KEL'
  > newtype N[R: RecordRow] = N({k: Int32 extends R})
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > newtype C[E: EffectRow] = C(() => Int32 @ E)
  > newtype M[X, R: RecordRow, Q: VariantRow, E: EffectRow] = M(X, N[R], V[Q], C[E])
  > let a = N({k = 1, x = 2, y = "s"})
  > let b(t: (Int32, String), p: N[(Int32, String)]): Int32 = t._0
  > let c = N({k = 1})
  > let d = fn(x) => V(#B(x))
  > let e = fn(v) => v match { case V(#B(n)) => n + 1 case V(_) => 0 }
  > let f = fn(p) => p match { case N(r) => r.x + 1 }
  > let g[R, Q, E](m: M[Int32, {x: Int32 extends R}, #A | Q, {Print extends E}], n: N[R], v: V[Q], c: C[E]): Int32 = 1
  > let h(m: M[V[#A], {}, {}, {}]): Int32 = 1
  > let i(v: V[#Print | #A(N[{x: V[#Heap]}])]): Int32 = 1
  > let j[h](c: C[Heap[h]]): Int32 = 1
  > let k(o: Option[N[{x: Int32}]], l: List[V[#A]]): Int32 = 1
  > KEL
  $ diktor --type-check showarg.kel
  a : N[{x: Int32, y: String}]
  b : ((Int32, String), N[(Int32, String)]) => Int32
  c : N[{}]
  d : (A) => V[#B(A) | R1]
  e : (V[#B(Int32) | R1]) => Int32
  f : (N[{x: Int32 extends R1}]) => Int32
  g : (M[Int32, {x: Int32 extends R1}, #A | R2, {Print extends R3}], N[R1], V[R2], C[R3]) => Int32
  h : (M[V[#A], {}, {}, {}]) => Int32
  i : (V[#Print | #A(N[{x: V[#Heap]}])]) => Int32
  j : (C[{Heap[h]}]) => Int32
  k : (Option[N[{x: Int32}]], List[V[#A]]) => Int32

型エラーの文の中でも、同じ書き方で表示する:

  $ cat > showerr.kel <<'KEL'
  > newtype N[R: RecordRow] = N({a: Int32 extends R})
  > newtype V[Q: VariantRow] = V(#Z | Q)
  > let f(p: N[{x: Int32, y: String}], v: V[#A | #B(Int32)]): Int32 = p
  > KEL
  $ diktor --type-check showerr.kel
  ! showerr.kel:3:5: 型エラー: 注釈された返り値型を満たしません(型が一致しません: Int32 と N[{x: Int32, y: String}])
  [1]

ケース #Heap のラベルは、エフェクト Heap と同じ綴りだが、行の型引数でもヴァリアント型のケースとして扱う。
引数の型変数にはリージョンの名前 h を使わず(heapvar)、引数の型が合わないときは、型の不一致として報告する(heapdiff、heapinfer):

  $ cat > heapvar.kel <<'KEL'
  > newtype V[R: VariantRow] = V(#Z | R)
  > let a = fn(x) => V(#Heap(x))
  > let b = fn(x) => V(#Oth(x))
  > let c = a(1)
  > KEL
  $ diktor --type-check heapvar.kel
  a : (A) => V[#Heap(A) | R1]
  b : (A) => V[#Oth(A) | R1]
  c : V[#Heap(Int32) | _R1]
  $ cat > heapdiff.kel <<'KEL'
  > newtype V[R: VariantRow] = V(#Z | R)
  > let f(v: V[#Heap(Int32)]): V[#Heap(String)] = v
  > KEL
  $ diktor --type-check heapdiff.kel
  ! heapdiff.kel:2:5: 型エラー: 注釈された返り値型を満たしません(型が一致しません: String と Int32)
  [1]
  $ cat > heapinfer.kel <<'KEL'
  > newtype V[R: VariantRow] = V(#Z | R)
  > let f(v: V[#Heap(Int32)]): Int32 = 1
  > let g = f(V(#Heap("s")))
  > KEL
  $ diktor --type-check heapinfer.kel
  f : (V[#Heap(Int32)]) => Int32
  ! heapinfer.kel:3:11: 型エラー: 型が一致しません: String と Int32
  [1]

