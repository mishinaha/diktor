リージョンと配列(sample.kel の §10、LangSpec §14)。配列を不変の Array[A] と可変の MutableArray[h, A] に分けたことで、
脱出検査、並列処理の決定性、pub の純粋性が守られることを確かめるゴールデンテストである。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

不変配列の読み取りは純粋である。run も Heap も必要ない:

  $ cat > read.kel <<'KEL'
  > let peek(a: Array[Int32]): Int32 = Array.get(a, 0)
  > let len(a: Array[Int32]): Int32 = Array.length(a)
  > let g(x: Int32): {} @ {} = {}
  > let walk(a: Array[Int32]): {} @ {} = Array.each(a, g)
  > KEL
  $ diktor --type-check read.kel
  peek : (Array[Int32]) => Int32
  len : (Array[Int32]) => Int32
  g : (Int32) => {} @ {}
  walk : (Array[Int32]) => {} @ {}

可変配列は h を型に持つので、引数を破壊的に更新する関数は、純粋な関数としては型検査に通らない
(sample.kel:677):

  $ cat > bump.kel <<'KEL'
  > let bump[h](a: MutableArray[h, Int32]): Unit = run h2 { MutableArray.set(a, 0, 42) }
  > KEL
  $ diktor --type-check bump.kel
  ! bump.kel:1:74: 型エラー: ほかのリージョンの MutableArray を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]

書き込むと宣言すれば通る。エフェクト行に Heap[h] が現れる:

  $ cat > honest.kel <<'KEL'
  > let bump[h, E](a: MutableArray[h, Int32]): Unit @ {Heap[h] extends E} =
  >   MutableArray.set(a, 0, 42)
  > KEL
  $ diktor --type-check honest.kel
  bump : (MutableArray[h, Int32]) => {} @ {Heap[h] extends R1}

MutableArray.length も Heap[h] を要求する。長さを変える操作はないが、可変配列に
触れること自体をエフェクト行に記録するためである(sample.kel の §10 のシグネチャの一覧と、
その理由を書いた sample.kel:696 のとおり):

  $ cat > mlen.kel <<'KEL'
  > let demo(): Int32 = run h {
  >   let a = MutableArray.new(4, 0)
  >   MutableArray.length(a)
  > }
  > echoln(show(demo()))
  > KEL
  $ diktor mlen.kel
  4

読むだけの操作(length と get)にも Heap[h] が付いていることは、pub の純粋性と、
@ {} のコールバックを受け取る関数(入力の中で宣言した pmap)で確かめる。シグネチャから Heap を外しても上の mlen は
通るので、シグネチャの回帰はこの 3 ブロックで検出する:

  $ printf 'pub let mlen[h](a: MutableArray[h, Int32]): Int32 = MutableArray.length(a)\n' > publen.kel
  $ diktor --type-check publen.kel
  ! publen.kel:1:53: 型エラー: pub な宣言はエフェクトを起こせません(@ を明示するか pub を外してください。元の報告: ラベル Heap がありません(行は閉じています))
  [1]
  $ printf 'pub let mget[h](a: MutableArray[h, Int32]): Int32 = MutableArray.get(a, 0)\n' > pubget.kel
  $ diktor --type-check pubget.kel
  ! pubget.kel:1:53: 型エラー: pub な宣言はエフェクトを起こせません(@ を明示するか pub を外してください。元の報告: ラベル Heap がありません(行は閉じています))
  [1]
  $ cat > parget.kel <<'KEL'
  > let pmap[A, B](xs: Array[A], f: (A) => B @ {}): Array[B] = ???
  > let bad[h](a: MutableArray[h, Int32], xs: Array[Int32]): Array[Int32] =
  >   pmap(xs, fn(x) => MutableArray.get(a, 0) + x)
  > KEL
  $ diktor --type-check parget.kel
  pmap : (Array[A], (A) => B @ {}) => Array[B]
  ! parget.kel:3:21: 型エラー: ラベル Heap がありません(行は閉じています)(この位置の行は空 = 純粋です — 注釈の @ {} か、高階の引数の行が @ {} だからです(入れ子の矢印の @ 省略も @ {} と読みます)。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

可変配列は run の外に持ち出せない:

  $ cat > leak.kel <<'KEL'
  > let leak(): Array[Int32] = run h { MutableArray.new(3, 0) }
  > KEL
  $ diktor --type-check leak.kel
  ! leak.kel:1:28: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]

freeze で不変配列にすれば持ち出せる(sample.kel の §10 の doubled):

  $ cat > doubled.kel <<'KEL'
  > let doubled(xs: Array[Int32]): Array[Int32] = run h {
  >   let out = MutableArray.new(Array.length(xs), 0)
  >   let i = Ref.new(0)
  >   Array.each(xs, fn(x) => {
  >     MutableArray.set(out, Ref.get(i), x * 2)
  >     Ref.set(i, Ref.get(i) + 1)
  >   })
  >   MutableArray.freeze(out)
  > }
  > let sum(xs: Array[Int32]): Int32 = run h {
  >   let acc = Ref.new(0)
  >   Array.each(xs, fn(x) => Ref.set(acc, Ref.get(acc) + x))
  >   Ref.get(acc)
  > }
  > let mk(): Array[Int32] = run h {
  >   let a = MutableArray.new(3, 0)
  >   MutableArray.set(a, 0, 1)
  >   MutableArray.set(a, 1, 2)
  >   MutableArray.set(a, 2, 3)
  >   MutableArray.freeze(a)
  > }
  > echoln(show(sum(doubled(mk()))))
  > KEL
  $ diktor --type-check doubled.kel
  doubled : (Array[Int32]) => Array[Int32]
  sum : (Array[Int32]) => Int32
  mk : () => Array[Int32]
  _ : {}
  $ diktor doubled.kel
  12

freeze の観測できる契約。freeze の後に元の可変配列へ書き込んでも、取り出した
配列は変わらない(実装は内容をコピーする):

  $ cat > freeze.kel <<'KEL'
  > let demo(): Int32 = run h {
  >   let a = MutableArray.new(2, 1)
  >   let frozen = MutableArray.freeze(a)
  >   MutableArray.set(a, 0, 99)
  >   Array.get(frozen, 0) + MutableArray.get(a, 0)
  > }
  > echoln(show(demo()))
  > KEL
  $ diktor freeze.kel
  100

この契約は 1 段だけに適用される。要素そのものが可変配列なら、取り出した配列の
要素は、元の可変配列の要素と同じものを指す(sample.kel:694)。freeze の後に
inner へ書き込んだ 99 を、frozen を通して読める:

  $ cat > nested.kel <<'KEL'
  > let probe(): Int32 = run h {
  >   let inner = MutableArray.new(2, 0)
  >   let outer = MutableArray.new(1, inner)
  >   let frozen = MutableArray.freeze(outer)
  >   MutableArray.set(inner, 0, 99)
  >   MutableArray.get(Array.get(frozen, 0), 0)
  > }
  > echoln(show(probe()))
  > KEL
  $ diktor nested.kel
  99

値は共有されるが、型の安全性は保たれる。要素が可変配列だと、その h が結果の型に
残るので、脱出検査が run の外への持ち出しを拒否する(sample.kel:695)。要素が
可変配列でなければ、同じ形のプログラムが通る:

  $ printf 'let leak(): Array[Int32] = run h { MutableArray.freeze(MutableArray.new(1, MutableArray.new(1, 0))) }\n' > nested2.kel
  $ diktor --type-check nested2.kel
  ! nested2.kel:1:28: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]
  $ printf 'let flat(): Array[Int32] = run h { MutableArray.freeze(MutableArray.new(1, 0)) }\n' > flat.kel
  $ diktor --type-check flat.kel
  flat : () => Array[Int32]

MutableArray[h, A] は型注釈として書ける。sample.kel の §10 のシグネチャの一覧にある「ここだけの
表記」(sample.kel:679)は型パラメータの並び [h, A] を指していて、MutableArray[h, A] を型の式として書くことは禁じていない
(sample.kel:697)。型の表示では h になる(名前の付け方は次の regionshow で確かめる):

  $ printf 'let use[h, A](a: MutableArray[h, A], i: Int32): A @ Heap[h] = MutableArray.get(a, i)\n' > maannot.kel
  $ diktor --type-check maannot.kel
  use : (MutableArray[h, A], Int32) => A @ {Heap[h]}

型の表示では、型パラメータの名前を付け直す。Ref と MutableArray の第 1 引数か、エフェクトの
Heap の引数に現れる変数は h、h1 の順に名前を付け、それ以外の型変数とは別に数える(two)。束縛子に
書いた名前 r、s は表示に残らない。一般化されない変数には下線が付く(w)。ユーザの newtype の型引数は
リージョンの位置として数えないので、Box[k] の k は、同じ表示の中に Ref[k, Int32] が
現れる unbox では h になり、現れない size では A になる。regionshow2 は、run の本体で、Int32 と注釈した変数に
Ref の値を束縛する。Ref の第 1 引数の位置にあるスコーレム定数(run のリージョン変数を固定した定数)は、h
ではなく ς1 と表示される:

  $ cat > regionshow.kel <<'KEL'
  > let two[r, s, A](x: Ref[r, A], y: MutableArray[s, Int32]): A @ {Heap[r], Heap[s]} = Ref.get(x)
  > let id[A](x: A): A = x
  > let w = id(Ref.new)
  > newtype Box[k: Region] = Box(Ref[k, Int32])
  > let unbox[k](b: Box[k]): Ref[k, Int32] = b match { case Box(r) => r }
  > let size[k](b: Box[k]): Int32 = 0
  > KEL
  $ diktor --type-check regionshow.kel
  two : (Ref[h, A], MutableArray[h1, Int32]) => A @ {Heap[h], Heap[h1]}
  id : (A) => A
  w : (_A) => Ref[_h, _A] @ {Heap[_h]}
  unbox : (Box[h]) => Ref[h, Int32]
  size : (Box[A]) => Int32
  $ printf 'let g(): Int32 = run h { let r = Ref.new(0); let x: Int32 = r; 0 }\n' > regionshow2.kel
  $ diktor --type-check regionshow2.kel
  ! regionshow2.kel:1:50: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と Ref[ς1, _A])
  [1]

two の行 {Heap[r], Heap[s]} は、同じラベル Heap を 2 個持つ。同じラベルどうしは左から順に対応するので、
2 個の順序を入れ替えると別の型になる。cp は 2 個目の引数の参照に書き込むので、そのリージョン s の Heap を
左に書く。use の内側の run は、cp の左の Heap[s] を自分のリージョンとして取り除き、右の Heap[r] は外側の run に残る。
2 個の Heap の順序だけを入れ替えた cpswap は、本体の Ref.set が最も左の Heap[r] と対応するので、型エラーになる:

  $ cat > regtwo.kel <<'KEL'
  > let cp[r, s](x: Ref[r, Int32], y: Ref[s, Int32]): Unit @ {Heap[s], Heap[r]} = Ref.set(y, Ref.get(y) + 1)
  > let use(): Int32 = run a {
  >   let p = Ref.new(1)
  >   let n = run b { let q = Ref.new(2); cp(p, q); Ref.get(q) }
  >   Ref.get(p) + n
  > }
  > echoln(show(use()))
  > KEL
  $ diktor --type-check regtwo.kel
  cp : (Ref[h, Int32], Ref[h1, Int32]) => {} @ {Heap[h1], Heap[h]}
  use : () => Int32
  _ : {}
  $ diktor regtwo.kel
  4
  $ cat > regtwoswap.kel <<'KEL'
  > let cpswap[r, s](x: Ref[r, Int32], y: Ref[s, Int32]): Unit @ {Heap[r], Heap[s]} = Ref.set(y, Ref.get(y) + 1)
  > KEL
  $ diktor --type-check regtwoswap.kel
  ! regtwoswap.kel:1:91: 型エラー: ほかのリージョンの Ref を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]

構造的ヴァリアントのコンストラクタ #Heap のラベルは、エフェクトの Heap と同じ
名前になる。型の表示では、ヴァリアントの行に現れる Heap の引数をリージョンの位置として
数えない。vheap の v と u の型変数は A と表示される:

  $ cat > vheap.kel <<'KEL'
  > let v[A](x: A) = #Heap(x)
  > let u[A](t: #Heap(A) | #Other(A)): Int32 = 0
  > KEL
  $ diktor --type-check vheap.kel
  v : (A) => #Heap(A) | R1
  u : (#Heap(A) | #Other(A)) => Int32

単一化も、ヴァリアントの行とエフェクト行を同じように区別する。vheapmis は #Heap の引数で String と Int32 が一致しない
プログラムで、ラベルだけを #Other に替えた votheremis と同じメッセージで報告する:

  $ cat > vheapmis.kel <<'KEL'
  > let f(x: #Heap(Int32)): Int32 = 0
  > let g: Int32 = f(#Heap("s"))
  > KEL
  $ diktor --type-check vheapmis.kel
  f : (#Heap(Int32)) => Int32
  ! vheapmis.kel:2:18: 型エラー: 型が一致しません: String と Int32
  [1]
  $ cat > votheremis.kel <<'KEL'
  > let f(x: #Other(Int32)): Int32 = 0
  > let g: Int32 = f(#Other("s"))
  > KEL
  $ diktor --type-check votheremis.kel
  f : (#Other(Int32)) => Int32
  ! votheremis.kel:2:18: 型エラー: 型が一致しません: String と Int32
  [1]

添字が範囲外なら、不変配列でも可変配列でも実行時エラーになる。負の長さも実行時エラーになる:

  $ printf 'let mk(): Array[Int32] = run h { MutableArray.freeze(MutableArray.new(2, 1)) }\necholn(show(Array.get(mk(), 5)))\n' > oob1.kel
  $ diktor oob1.kel
  実行時エラー: 配列の範囲外です
  [3]
  $ printf 'let f(): Int32 = run h { MutableArray.get(MutableArray.new(2, 1), 5) }\necholn(show(f()))\n' > oob2.kel
  $ diktor oob2.kel
  実行時エラー: 配列の範囲外です
  [3]
  $ printf 'let mk(): Array[Int32] = run h { MutableArray.freeze(MutableArray.new(-1, 1)) }\necholn(show(Array.length(mk())))\n' > negl.kel
  $ diktor negl.kel
  実行時エラー: MutableArray.new: 長さが負です
  [3]

@ {} のコールバックは可変配列を操作できない(sample.kel の §11 の決定性)。
run で囲んでも、外側のリージョンの可変配列には書き込めない:

  $ cat > pardet.kel <<'KEL'
  > let pmap[A, B](xs: Array[A], f: (A) => B @ {}): Array[B] = ???
  > let bad[h](a: MutableArray[h, Int32], xs: Array[Int32]): Array[Int32] =
  >   pmap(xs, fn(x) => run h2 { MutableArray.set(a, 0, x); x })
  > KEL
  $ diktor --type-check pardet.kel
  pmap : (Array[A], (A) => B @ {}) => Array[B]
  ! pardet.kel:3:47: 型エラー: ほかのリージョンの MutableArray を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]

不変配列は @ {} のコールバックから読める:

  $ cat > parread.kel <<'KEL'
  > let pmap[A, B](xs: Array[A], f: (A) => B @ {}): Array[B] = ???
  > let mk(): Array[Int32] = run h { MutableArray.freeze(MutableArray.new(2, 5)) }
  > let f(xs: Array[Int32]): Array[Int32] = pmap(xs, fn(x) => x + Array.get(xs, 0))
  > echoln(show(Array.get(f(mk()), 1)))
  > KEL
  $ diktor --type-check parread.kel
  pmap : (Array[A], (A) => B @ {}) => Array[B]
  mk : () => Array[Int32]
  f : (Array[Int32]) => Array[Int32]
  _ : {}

pub の「@ を省略した宣言は純粋」という規則も、同じ検査で守られる:

  $ cat > pubpure.kel <<'KEL'
  > pub let wipe[h](a: MutableArray[h, Int32]): Unit = run h2 { MutableArray.set(a, 0, 7) }
  > KEL
  $ diktor --type-check pubpure.kel
  ! pubpure.kel:1:78: 型エラー: ほかのリージョンの MutableArray を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]

最も外側の矢印に @ {} と書いた関数 g には、名前で参照するときに行を開く規則が適用されるので、run の
中の each に渡せる(LangSpec §13.2):

  $ cat > eachclosed.kel <<'KEL'
  > let g(x: Int32): {} @ {} = {}
  > let use(xs: Array[Int32]): {} = run h { Array.each(xs, g) }
  > KEL
  $ diktor --type-check eachclosed.kel
  g : (Int32) => {} @ {}
  use : (Array[Int32]) => {}

newtype のフィールドを通して、終了したリージョンの可変配列に書き込むプログラムも拒否する。
入れ子の矢印で @ を省略すると @ {} になるので、Box のフィールドの関数は Heap を起こせない。
配列を不変と可変に分けるだけでは、この形を拒否できない:

  $ cat > adv5.kel <<'KEL'
  > newtype Box = Box(() => Int32)
  > let escape(): Box = run h {
  >   let a = MutableArray.new(1, 41)
  >   Box(fn() => { MutableArray.set(a, 0, 42); MutableArray.get(a, 0) })
  > }
  > let call(b: Box): Int32 = b match { case Box(f) => f() }
  > echoln(show(call(escape())))
  > KEL
  $ diktor --type-check adv5.kel
  ! adv5.kel:4:3: 型エラー: ラベル Heap がありません(行は閉じています)(コンストラクタ Box のフィールドの行です。newtype のフィールドの矢印は書いたとおりに読み、@ の省略は @ {} — 純粋 — です。行を伝えるなら行変数を型パラメータに取ってください。LangSpec §13.2)
  [1]

不変配列に書き込む手段はない:

  $ printf 'let bump(a: Array[Int32]): Unit = run h { Array.set(a, 0, 42) }\n' > noset.kel
  $ diktor --type-check noset.kel
  ! noset.kel:1:43: 型エラー: 未束縛の変数: Array.set
  [1]
  $ printf 'let mk(): Array[Int32] = run h { Array.new(3, 0) }\n' > nonew.kel
  $ diktor --type-check nonew.kel
  ! nonew.kel:1:34: 型エラー: 未束縛の変数: Array.new
  [1]

Ref の第 1 引数で 2 つのスコーレム定数のリージョンが一致しないときは、ほかのリージョンの
Ref を使おうとしたものとして報告する。regswap は run を含まず、エフェクト行が Heap[h] の関数の中で、
型パラメータ k のリージョンの参照を読む:

  $ cat > regswap.kel <<'KEL'
  > let swap[h, k](a: Ref[h, Int32], b: Ref[k, Int32]): Unit @ Heap[h] = Ref.set(a, Ref.get(b))
  > KEL
  $ diktor --type-check regswap.kel
  ! regswap.kel:1:89: 型エラー: ほかのリージョンの Ref を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]

regannot は、内側の run の本体で、内側の参照に外側のリージョンの Ref という注釈を付ける。
注釈を検査したときのメッセージにも、括弧の中に同じ言い換えが入る:

  $ cat > regannot.kel <<'KEL'
  > let g(): Int32 = run h {
  >   let r = Ref.new(0)
  >   run k {
  >     let s = Ref.new(1)
  >     let t: Ref[h, Int32] = s
  >     0
  >   }
  > }
  > KEL
  $ diktor --type-check regannot.kel
  ! regannot.kel:5:9: 型エラー: 注釈された型を満たしません(ほかのリージョンの Ref を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2))
  [1]

片方のリージョンがまだ決まっていない型変数のときは、言い換えずに元のメッセージで
報告する。次の 2 つの mk は、返り値のリージョン B を引数の型から決めないので、s のリージョンは、
run の外で作った、まだ決まっていない型変数になる。その型変数に run のリージョン変数を束縛すると
スコープの外へ漏れる。regesc は Ref の第 1 引数で、regheapesc は Heap の引数で、
脱出のメッセージになる:

  $ cat > regesc.kel <<'KEL'
  > let mk[B: Region, A](x: A): Ref[B, Int32] = ???
  > let f(): Unit = {
  >   let k = fn(z) => { let s = mk(z); run h { Ref.get(s); () } }
  >   ()
  > }
  > KEL
  $ diktor --type-check regesc.kel
  mk : (A) => Ref[h, Int32]
  ! regesc.kel:3:53: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]
  $ cat > regheapesc.kel <<'KEL'
  > let mk[B: Region, A](x: A): () => Int32 @ Heap[B] = ???
  > let f(): Unit = {
  >   let k = fn(z) => { let s = mk(z); run h { s(); () } }
  >   ()
  > }
  > KEL
  $ diktor --type-check regheapesc.kel
  mk : (A) => () => Int32 @ {Heap[h]}
  ! regheapesc.kel:3:45: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]

リージョンの位置を直接に合わせるのでなく、run の外の値の型の変数に Ref の型を束縛するときも同じである。
regescref は、まだ決まっていない値の型の変数(z の型)に、run のスコーレム定数を含む Ref の型を束縛しようとして、
脱出のエラーになる:

  $ cat > regescref.kel <<'KEL'
  > let eq[A](x: A, y: A): Unit = ()
  > let f(): Unit = {
  >   let k = fn(z) => { run h { let t = Ref.new(0); eq(z, t); () } }
  >   ()
  > }
  > KEL
  $ diktor --type-check regescref.kel
  eq : (A, A) => {}
  ! regescref.kel:3:56: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]

リージョンのカインドは Region であり、値の型のカインド Type とも、行のカインドとも別である(LangSpec §3.2、§14.1)。
Heap の引数と、Ref と MutableArray の第 1 引数には、値の型を書けない:

  $ printf 'let a(): Unit @ Heap[Int32] = ()\n' > kheapint.kel
  $ diktor --type-check kheapint.kel
  ! kheapint.kel:1:22: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Int32 :: Type
  [1]
  $ printf 'let f(r: Ref[Int32, Int32]): Int32 = 0\n' > krefint.kel
  $ diktor --type-check krefint.kel
  ! krefint.kel:1:10: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが Int32 は Type です
  [1]
  $ printf 'let f(a: MutableArray[String, Int32]): Int32 = 0\n' > kmaint.kel
  $ diktor --type-check kmaint.kel
  ! kmaint.kel:1:10: 型エラー: 型構成子 MutableArray の第1引数のカインドが一致しません: Region を期待しましたが String は Type です
  [1]

リージョンを返す型構成子はない。Ref の型も、ユーザの newtype の適用も、リージョンの位置に書けない:

  $ printf 'let g[h](r: Ref[h, Int32], s: Ref[Ref[h, Int32], Int32]): Unit = ()\n' > knest.kel
  $ diktor --type-check knest.kel
  ! knest.kel:1:31: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが Ref[ς1, Int32] は Type です
  [1]
  $ cat > ktag.kel <<'KEL'
  > newtype Tag[A] = MkTag
  > let tie[H](x: H, f: () => Unit @ Heap[Tag[H]]): H = x
  > KEL
  $ diktor --type-check ktag.kel
  ! ktag.kel:2:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Tag[ς1] :: Type
  [1]

1 個の型パラメータを、値の型とリージョンの両方には使えない。関数の型パラメータに注釈がなくても(kshare、kshare2、
klist)、Region と注釈しても(kvalue)、型エラーになる。リージョンの型パラメータは、エフェクト行そのものにもならない
(keffrow)。run のリージョン変数も、値の型の位置に書けない(krunval):

  $ printf 'let tie[H](x: H, f: () => Unit @ Heap[H]): H = x\n' > kshare.kel
  $ diktor --type-check kshare.kel
  ! kshare.kel:1:39: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: Type
  [1]
  $ printf 'let f[h](r: Ref[h, Int32], x: h): Unit = ()\n' > kshare2.kel
  $ diktor --type-check kshare2.kel
  ! kshare2.kel:1:31: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  [1]
  $ printf 'let f[h](x: List[h], r: Ref[h, Int32]): Unit = ()\n' > klist.kel
  $ diktor --type-check klist.kel
  ! klist.kel:1:25: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  [1]
  $ printf 'let f[h: Region](x: h): Unit = ()\n' > kvalue.kel
  $ diktor --type-check kvalue.kel
  ! kvalue.kel:1:21: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  [1]
  $ printf 'let f[h](r: Ref[h, Int32], g: () => Unit @ h): Unit = ()\n' > keffrow.kel
  $ diktor --type-check keffrow.kel
  ! keffrow.kel:1:44: 型エラー: 型パラメータ h のカインドは Region なので、エフェクト行の位置には書けません
  [1]
  $ printf 'let f(): Int32 = run h { let x: h = ???; 0 }\n' > krunval.kel
  $ diktor --type-check krunval.kel
  ! krunval.kel:1:33: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  [1]

newtype と型エイリアスのパラメータは、Region と注釈したときだけリージョンになる。注釈がなければカインドは Type で、
リージョンの位置に書けない(kbox)。注釈したパラメータは、リージョンの位置にだけ書ける(kcellvalue)。関数の型パラメータは、
注釈があってもなくても、使う位置からリージョンになる(kcell の read と bump)。Region のパラメータへの型引数には、
値の型も {} も書けない(kcellint、kcellunit):

  $ printf 'newtype Box[k] = Box(Ref[k, Int32])\n' > kbox.kel
  $ diktor --type-check kbox.kel
  ! kbox.kel:1:22: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが A は Type です
  [1]
  $ printf 'newtype Cell[k: Region] = Cell(Ref[k, Int32], k)\n' > kcellvalue.kel
  $ diktor --type-check kcellvalue.kel
  ! kcellvalue.kel:1:47: 型エラー: コンストラクタ Cell のフィールドの型のカインドが Type ではありません: A :: Region
  [1]
  $ cat > kcell.kel <<'KEL'
  > newtype Cell[k: Region] = Cell(Ref[k, Int32])
  > type Slot[k: Region, A] = Ref[k, A]
  > type St[k: Region]: EffectRow = {Heap[k], Console}
  > let read[k: Region](c: Cell[k]): Int32 @ Heap[k] = c match { case Cell(r) => Ref.get(r) }
  > let bump[k](c: Cell[k]): Unit @ Heap[k] = c match { case Cell(r) => Ref.set(r, Ref.get(r) + 1) }
  > let log[k](r: Slot[k, Int32]): Int32 @ St[k] = { echoln("log"); Ref.get(r) }
  > let demo(): Int32 = run h { let c = Cell(Ref.new(41)); bump(c); read(c) + log(Ref.new(0)) }
  > echoln(show(demo()))
  > KEL
  $ diktor --type-check kcell.kel
  read : (Cell[h]) => Int32 @ {Heap[h]}
  bump : (Cell[h]) => {} @ {Heap[h]}
  log : (Ref[h, Int32]) => Int32 @ {Heap[h], Console}
  demo : () => Int32 @ {Console extends R1}
  _ : {}
  $ diktor kcell.kel
  log
  42
  $ cat > kcellint.kel <<'KEL'
  > newtype Cell[k: Region] = Cell(Ref[k, Int32])
  > let f(c: Cell[Int32]): Int32 = 0
  > KEL
  $ diktor --type-check kcellint.kel
  ! kcellint.kel:2:10: 型エラー: 型構成子 Cell の第1引数のカインドが一致しません: Region を期待しましたが Int32 は Type です
  [1]
  $ cat > kcellunit.kel <<'KEL'
  > newtype Cell[k: Region] = Cell(Ref[k, Int32])
  > let f(c: Cell[{}]): Int32 = 0
  > KEL
  $ diktor --type-check kcellunit.kel
  ! kcellunit.kel:2:10: 型エラー: 型構成子 Cell の第1引数のカインドが一致しません: Region を期待しましたが {} は Type です
  [1]

リージョンに名前を付ける型エイリアスは書けない。エイリアスの結果の注釈にも Region は書けない。値の型のエイリアス Id を
リージョンに使うこともできない。Ref の第 1 引数(kalias3)、Heap の引数(kaliasheap)、MutableArray の第 1 引数(kaliasarr)、
Region のパラメータへの型引数(kaliascell)のどれでも拒否する(§3.3)。Heap の引数では、Id の型引数にリージョンを
書いた位置を報告する:

  $ printf 'type IdH[h: Region] = h\n' > kalias.kel
  $ diktor --type-check kalias.kel
  ! kalias.kel:1:23: 型エラー: Type エイリアス IdH の本体のカインドが Type ではありません: ς1 :: Region(リージョンに名前を付ける型エイリアスは書けません)
  [1]
  $ printf 'type IdH[h: Region]: Region = h\n' > kalias2.kel
  $ diktor --type-check kalias2.kel
  ! kalias2.kel:1:1: 型エラー: 型エイリアス IdH の結果のカインドの注釈に Region は書けません(書けるのは Type、EffectRow です)
  [1]
  $ cat > kalias3.kel <<'KEL'
  > type Id[A] = A
  > let f[h](r: Ref[Id[h], Int32]): Int32 @ Heap[h] = Ref.get(r)
  > KEL
  $ diktor --type-check kalias3.kel
  ! kalias3.kel:2:13: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  [1]
  $ cat > kaliasheap.kel <<'KEL'
  > type Id[A] = A
  > let f[h](r: Ref[h, Int32]): Int32 @ Heap[Id[h]] = Ref.get(r)
  > KEL
  $ diktor --type-check kaliasheap.kel
  ! kaliasheap.kel:2:42: 型エラー: 型エイリアス Id の型引数のカインドが一致しません: Type を期待しましたが ς1 は Region です
  [1]
  $ cat > kaliasarr.kel <<'KEL'
  > type Id[A] = A
  > let f[h](r: MutableArray[Id[h], Int32]): Int32 = 0
  > KEL
  $ diktor --type-check kaliasarr.kel
  ! kaliasarr.kel:2:13: 型エラー: 型構成子 MutableArray の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  [1]
  $ cat > kaliascell.kel <<'KEL'
  > type Id[A] = A
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > let f[h](r: Cell[Id[h]]): Int32 = 0
  > KEL
  $ diktor --type-check kaliascell.kel
  ! kaliascell.kel:3:13: 型エラー: 型構成子 Cell の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  [1]

リージョンの型パラメータには、型クラスの制約を付けられない。カインドの注釈と + で並べても同じである:

  $ printf 'let g[h: Show](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)\n' > kshow.kel
  $ diktor --type-check kshow.kel
  ! kshow.kel:1:5: 型エラー: 型パラメータ h に Show 制約を付けられません(クラス Show は Type のクラスですが、h のカインドは Region です)
  [1]
  $ printf 'let g[h: Region + Show](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)\n' > kshow2.kel
  $ diktor --type-check kshow2.kel
  ! kshow2.kel:1:5: 型エラー: 型パラメータ h のカインドの注釈 Region は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]

メソッドと extern の型パラメータは、リージョンにできる。注釈は書いても書かなくてもよい:

  $ cat > kmethod.kel <<'KEL'
  > type class Peek[A] {
  >   val peek[h]: (Ref[h, A]) => A @ Heap[h]
  >   val poke[h: Region]: (Ref[h, A], A) => Unit @ Heap[h]
  > }
  > type instance Peek[Int32] {
  >   let peek(r) = Ref.get(r) + 1
  >   let poke(r, x) = Ref.set(r, x * 2)
  > }
  > echoln(show(run h { let r = Ref.new(3); poke(r, 5); peek(r) }))
  > KEL
  $ diktor kmethod.kel
  11
  $ printf 'extern "prim" let frob[h: Region](r: Ref[h, Int32]): Int32 @ Heap[h]\n' > kextern.kel
  $ diktor --type-check kextern.kel
  frob : (Ref[h, Int32]) => Int32 @ {Heap[h]}

インスタンスの型パラメータのカインドは、対象の型から決まる。Box[_] のパラメータはリージョンなので、
インスタンスの型パラメータ h もリージョンになり、型クラスの制約を付けられない:

  $ cat > kinst.kel <<'KEL'
  > newtype Box[h: Region] = Box(Ref[h, Int32])
  > type instance [h] Show[Box[_]] { let show(x) = "box" }
  > echoln(run h { show(Box(Ref.new(1))) })
  > KEL
  $ diktor kinst.kel
  box
  $ cat > kinstshow.kel <<'KEL'
  > newtype Box[h: Region] = Box(Ref[h, Int32])
  > type instance [h: Show] Show[Box[_]] { let show(x) = "box" }
  > KEL
  $ diktor --type-check kinstshow.kel
  ! kinstshow.kel:2:1: 型エラー: インスタンスの型パラメータ h に Show 制約を付けられません(クラス Show は Type のクラスですが、h のカインドは Region です)
  [1]

参照や可変配列をキャプチャした関数も、型に h が現れなければ run の結果にできる(LangSpec §14.1)。
g は可変配列を読み書きしないので、型に Heap[h] が現れない。実行時エラーの診断には、可変配列の内容が現れる:

  $ cat > capt.kel <<'KEL'
  > let f: () => Unit @ {} = run h {
  >   let a = MutableArray.new(2, 42)
  >   let g() = (a, false) match { case (_, true) => () }
  >   MutableArray.set(a, 0, 7)
  >   g
  > }
  > f()
  > KEL
  $ diktor capt.kel
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
  実行時エラー: match のどの節にも一致しません: (<mutable [7, 42]>, false)
  [3]

可変配列を読む関数は、型に Heap[h] が残るので、run の結果にできない:

  $ cat > captread.kel <<'KEL'
  > let f = run h {
  >   let a = MutableArray.new(2, 42)
  >   fn() => MutableArray.get(a, 0)
  > }
  > KEL
  $ diktor --type-check captread.kel
  ! captread.kel:1:9: 型エラー: スコープ付きの型 ς1 がスコープの外に漏れています
  [1]

対話的な実行では、こうした関数は後の入力まで残る(LangSpec §6.6):

  $ diktor --repl <<'EOF2'
  > let f = run h { let a = Ref.new(5); let g(n: Int32): Int32 = (a, n) match { case (_, 2) => 1 }; g }
  > f(2)
  > f(1)
  > EOF2
  ⚠ match が非網羅的です。たとえば (_, 0) が漏れています
  f : (Int32) => Int32 = <fn>
  _ : Int32 = 1
  実行時エラー: match のどの節にも一致しません: (<ref>, 1)
