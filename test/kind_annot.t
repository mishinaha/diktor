カインドの注釈のテストである(LangSpec §3.2、§3.3、§12.1、§12.2)。
型パラメータのカインドは、パラメータに書いた形で表す。
`[E: EffectRow]`、`[R: RecordRow]`、`[Q: VariantRow]`、`[h: Region]` のように、型クラスの制約を書く位置に 4 語のどれか 1 語だけを書くと、
その語はカインドの注釈になる。`[_]` も注釈も書かない newtype と型エイリアスのパラメータは Type である。
ここでは、注釈を書ける宣言と書けない宣言、注釈と使い方の不一致、4 語の名前の扱い、
型エイリアスの結果の注釈、対話的な実行での注釈を扱う。
期待出力を変えるときは dune promote で更新し、差分を目で確認する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

注釈を書ける宣言
================

newtype と型エイリアスのパラメータに、4 語を書ける。型エイリアスの結果に書けるのは、行の語では EffectRow だけである。
Same はエフェクト行の変数に別の名前を付けるエイリアス、Tail は末尾が VariantRow のパラメータであるエイリアスである(decl):

  $ cat > decl.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > type Fn[E: EffectRow] = () => Unit @ E
  > type Ext[R: RecordRow] = {x: Int32 extends R}
  > type Slot[h: Region] = Ref[h, Int32]
  > type Same[E: EffectRow]: EffectRow = E
  > type Tail[Q: VariantRow] = #A | Q
  > let call[E](c: Cb[Same[E]]): Unit @ E = c match { case Cb(g) => g() }
  > let wrap[E](g: Fn[E]): Cb[E] = Cb(g)
  > let getx[S](r: Rec[S]): Int32 = r match { case Rec(p) => p.x }
  > let px[S, Q](p: Ext[S], t: Tail[Q]): Int32 = p.x
  > let read[h](c: Cell[h]): Int32 @ Heap[h] = c match { case Cell(r) => Ref.get(r) }
  > let bump[h](s: Slot[h]): Unit @ Heap[h] = Ref.set(s, Ref.get(s) + 1)
  > call(wrap(fn() => echoln("cb")))
  > echoln(show(getx(Rec({x = 1, y = 2})) + px({x = 10, z = "z"}, #B)))
  > echoln(show(run h { let r = Ref.new(3); bump(r); read(Cell(r)) }))
  > KEL
  $ diktor --type-check decl.kel
  call : (Cb[R1]) => {} @ R1
  wrap : (() => {} @ R1) => Cb[R1]
  getx : (Rec[R1]) => Int32
  px : ({x: Int32 extends R1}, #A | R2) => Int32
  read : (Cell[h]) => Int32 @ {Heap[h]}
  bump : (Ref[h, Int32]) => {} @ {Heap[h]}
  _ : {}
  _ : {}
  _ : {}
  $ diktor decl.kel
  cb
  11
  4

関数の型パラメータにも書ける(fn):

  $ cat > fn.kel <<'KEL'
  > let call[E: EffectRow](g: () => Unit @ E): Unit @ E = g()
  > let getx[R: RecordRow](p: {x: Int32 extends R}): Int32 = p.x
  > let read[h: Region](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > call(fn() => echoln("fn"))
  > echoln(show(getx({x = 1, y = 2})))
  > echoln(show(run h { read(Ref.new(4)) }))
  > KEL
  $ diktor --type-check fn.kel
  call : (() => {} @ R1) => {} @ R1
  getx : ({x: Int32 extends R1}) => Int32
  read : (Ref[h, Int32]) => Int32 @ {Heap[h]}
  _ : {}
  _ : {}
  _ : {}
  $ diktor fn.kel
  fn
  1
  4

関数の型パラメータは、注釈を書かなくても、シグネチャでの使い方からカインドが決まる。
上の fn から注釈を除いた形は、同じ型になる(fnplain):

  $ cat > fnplain.kel <<'KEL'
  > let call[E](g: () => Unit @ E): Unit @ E = g()
  > let getx[R](p: {x: Int32 extends R}): Int32 = p.x
  > let read[h](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > KEL
  $ diktor --type-check fnplain.kel
  call : (() => {} @ R1) => {} @ R1
  getx : ({x: Int32 extends R1}) => Int32
  read : (Ref[h, Int32]) => Int32 @ {Heap[h]}

型クラスのメソッドの型パラメータにも書ける(method):

  $ cat > method.kel <<'KEL'
  > type class Each[A] {
  >   val each[E: EffectRow]: (A, (Int32) => Unit @ E) => Unit @ E
  >   val pick[R: RecordRow]: (A, {x: Int32 extends R}) => Int32
  >   val load[h: Region]: (A, Ref[h, Int32]) => Int32 @ Heap[h]
  > }
  > type instance Each[Int32] {
  >   let each(n, f) = f(n)
  >   let pick(n, p) = n + p.x
  >   let load(n, r) = n + Ref.get(r)
  > }
  > each(1, fn(n) => echoln(show(n)))
  > echoln(show(pick(1, {x = 2, y = 3})))
  > echoln(show(run h { load(1, Ref.new(5)) }))
  > KEL
  $ diktor method.kel
  1
  3
  6

extern の型パラメータにも書ける(extern):

  $ cat > extern.kel <<'KEL'
  > extern "C" let c_call[E: EffectRow](g: () => Unit @ E): Unit @ E
  > extern "C" let c_getx[R: RecordRow](p: {x: Int32 extends R}): Int32
  > extern "C" let c_read[h: Region](r: Ref[h, Int32]): Int32 @ Heap[h]
  > KEL
  $ diktor --type-check extern.kel
  c_call : (() => {} @ R1) => {} @ R1
  c_getx : ({x: Int32 extends R1}) => Int32 @ {Blocking}
  c_read : (Ref[h, Int32]) => Int32 @ {Heap[h]}

ローカル関数の型パラメータにも書ける(local):

  $ cat > local.kel <<'KEL'
  > let outer(): Int32 = {
  >   let call[E: EffectRow](g: () => Unit @ E): Unit @ E = g()
  >   let getx[R: RecordRow](p: {x: Int32 extends R}): Int32 = p.x
  >   let read[h: Region](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  >   call(fn() => ())
  >   getx({x = 1, y = 2}) + run h { read(Ref.new(4)) }
  > }
  > echoln(show(outer()))
  > KEL
  $ diktor local.kel
  5

型引数の {} の読み方
====================

型引数の {} は、対応するパラメータのカインドに従って読む。
Type なら空レコード型、EffectRow なら空のエフェクト行、RecordRow ならレコードの空の行である(empty):

  $ cat > empty.kel <<'KEL'
  > newtype Box[A] = Box(A)
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let b: Box[{}] = Box(())
  > let c: Cb[{}] = Cb(fn() => ())
  > let r: Rec[{}] = Rec({x = 1})
  > KEL
  $ diktor --type-check empty.kel
  b : Box[{}]
  c : Cb[{}]
  r : Rec[{}]

Cb[{}] の {} は空のエフェクト行なので、エフェクトを持つ関数は入らない(emptyeff):

  $ cat > emptyeff.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > let c: Cb[{}] = Cb(fn() => println("x"))
  > KEL
  $ diktor --type-check emptyeff.kel
  ! emptyeff.kel:2:5: 型エラー: 注釈された型を満たしません(ラベル Print がありません(行は閉じています))
  [1]

Rec[{}] の {} はレコードの空の行なので、フィールドの多いレコードは入らない(emptyrow):

  $ cat > emptyrow.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let r: Rec[{}] = Rec({x = 1, y = 2})
  > KEL
  $ diktor --type-check emptyrow.kel
  ! emptyrow.kel:2:5: 型エラー: 注釈された型を満たしません(ラベル y がありません(行は閉じています))
  [1]

Region のパラメータへの型引数には、{} を書けない。空レコード型と読むので、カインドが合わない(emptyreg):

  $ cat > emptyreg.kel <<'KEL'
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > let f(c: Cell[{}]): Int32 = 1
  > KEL
  $ diktor --type-check emptyreg.kel
  ! emptyreg.kel:2:10: 型エラー: 型構成子 Cell の第1引数のカインドが一致しません: Region を期待しましたが {} は Type です
  [1]

注釈のない形の拒否
==================

newtype と型エイリアスのパラメータは、`[_]` も注釈も書かなければ Type である。本体での使い方は、カインドを決めない。
上の decl の宣言から注釈を除くと、どれも型エラーになる。

エフェクト行の位置(noneeff):

  $ cat > noneeff.kel <<'KEL'
  > newtype Cb[E] = Cb(() => Unit @ E)
  > KEL
  $ diktor --type-check noneeff.kel
  ! noneeff.kel:1:33: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]

レコード型の extends の右(nonerow)と、ヴァリアント型の末尾(nonevar):

  $ cat > nonerow.kel <<'KEL'
  > newtype Rec[R] = Rec({x: Int32 extends R})
  > KEL
  $ diktor --type-check nonerow.kel
  ! nonerow.kel:1:22: 型エラー: 型パラメータ R のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に R: RecordRow と書いてください)
  [1]
  $ cat > nonevar.kel <<'KEL'
  > type Or[R] = #A | R
  > KEL
  $ diktor --type-check nonevar.kel
  ! nonevar.kel:1:14: 型エラー: 型パラメータ R のカインドは Type なので、ヴァリアントの行の位置には書けません(ヴァリアントの行のパラメータは、束縛子に R: VariantRow と書いてください)
  [1]

Ref の第 1 引数(nonereg)と、Heap の引数(noneheap):

  $ cat > nonereg.kel <<'KEL'
  > newtype Cell[h] = Cell(Ref[h, Int32])
  > KEL
  $ diktor --type-check nonereg.kel
  ! nonereg.kel:1:24: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが A は Type です
  [1]
  $ cat > noneheap.kel <<'KEL'
  > type Rd[h] = () => Int32 @ Heap[h]
  > KEL
  $ diktor --type-check noneheap.kel
  ! noneheap.kel:1:33: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: Type
  [1]

行変数に別の名前を付けるエイリアスも、パラメータと結果の両方に注釈が要る。
注釈のない `type Same[E] = E` は、値の型のエイリアスであり、エフェクト行の位置には書けない(nonealias):

  $ cat > nonealias.kel <<'KEL'
  > type Same[E] = E
  > let f[E](g: () => Unit @ Same[E]): Unit @ E = g()
  > KEL
  $ diktor --type-check nonealias.kel
  ! nonealias.kel:2:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  [1]

注釈と使い方の不一致
====================

パラメータを、注釈したカインドと違うカインドの位置で使った宣言は、型エラーになる。

EffectRow のパラメータを値の型の位置に書く(useeffval)。レコードの行の位置に書く(useeffrow):

  $ cat > useeffval.kel <<'KEL'
  > newtype Bad[E: EffectRow] = Bad(E)
  > KEL
  $ diktor --type-check useeffval.kel
  ! useeffval.kel:1:33: 型エラー: コンストラクタ Bad のフィールドの型のカインドが Type ではありません: R1 :: EffectRow
  [1]
  $ cat > useeffrow.kel <<'KEL'
  > newtype Bad[E: EffectRow] = Bad({x: Int32 extends E})
  > KEL
  $ diktor --type-check useeffrow.kel
  ! useeffrow.kel:1:33: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  [1]

RecordRow のパラメータをエフェクト行の位置に書く(useroweff)。リージョンの位置に書く(userowreg):

  $ cat > useroweff.kel <<'KEL'
  > newtype Bad[R: RecordRow] = Bad(() => Unit @ R)
  > KEL
  $ diktor --type-check useroweff.kel
  ! useroweff.kel:1:46: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > userowreg.kel <<'KEL'
  > newtype Bad[R: RecordRow] = Bad(Ref[R, Int32])
  > KEL
  $ diktor --type-check userowreg.kel
  ! userowreg.kel:1:33: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが R1 は RecordRow です
  [1]

Region のパラメータを値の型の位置に書く(useregval)。エフェクト行の位置に書く(useregeff):

  $ cat > useregval.kel <<'KEL'
  > newtype Bad[h: Region] = Bad(h)
  > KEL
  $ diktor --type-check useregval.kel
  ! useregval.kel:1:30: 型エラー: コンストラクタ Bad のフィールドの型のカインドが Type ではありません: A :: Region
  [1]
  $ cat > useregeff.kel <<'KEL'
  > type Bad[h: Region] = () => Unit @ h
  > KEL
  $ diktor --type-check useregeff.kel
  ! useregeff.kel:1:36: 型エラー: 型パラメータ h のカインドは Region なので、エフェクト行の位置には書けません
  [1]

型エイリアスの結果の注釈と右辺のカインドも、一致しなければならない。
RecordRow のパラメータを右辺に書いたエイリアスの結果を、EffectRow と注釈する(aliasres1)。注釈を省いて Type にする(aliasres2):

  $ cat > aliasres1.kel <<'KEL'
  > type V[S: RecordRow]: EffectRow = S
  > KEL
  $ diktor --type-check aliasres1.kel
  ! aliasres1.kel:1:35: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): S
  [1]
  $ cat > aliasres2.kel <<'KEL'
  > type V[S: RecordRow] = S
  > KEL
  $ diktor --type-check aliasres2.kel
  ! aliasres2.kel:1:24: 型エラー: Type エイリアス V の本体のカインドが Type ではありません: ς1 :: RecordRow(レコードの行に名前を付ける型エイリアスは書けません)
  [1]

関数、ローカル関数、メソッド、extern の型パラメータも、注釈したカインドと違う位置では使えない(usefn、uselocal、usemethod、useextern):

  $ cat > usefn.kel <<'KEL'
  > let f[E: EffectRow](x: E): E = x
  > KEL
  $ diktor --type-check usefn.kel
  ! usefn.kel:1:24: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: EffectRow
  [1]
  $ cat > usefn2.kel <<'KEL'
  > let f[h: Region](x: h): Int32 = 1
  > KEL
  $ diktor --type-check usefn2.kel
  ! usefn2.kel:1:21: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  [1]
  $ cat > uselocal.kel <<'KEL'
  > let outer(): Int32 = {
  >   let f[E: EffectRow](x: E): Int32 = 1
  >   1
  > }
  > KEL
  $ diktor --type-check uselocal.kel
  ! uselocal.kel:2:26: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: EffectRow
  [1]
  $ cat > usemethod.kel <<'KEL'
  > type class C[A] { val m[E: EffectRow]: (A, E) => Int32 }
  > KEL
  $ diktor --type-check usemethod.kel
  ! usemethod.kel:1:44: 型エラー: 矢印の引数の型のカインドが Type ではありません: R1 :: EffectRow
  [1]
  $ cat > useextern.kel <<'KEL'
  > extern "C" let c_bad[R: RecordRow](g: () => Unit @ R): Unit
  > KEL
  $ diktor --type-check useextern.kel
  ! useextern.kel:1:52: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]

型引数は、対応するパラメータの注釈のカインドで読む。値の型は、EffectRow のパラメータにも Region のパラメータにも渡せない(arg1、arg2)。
エフェクト行は、RecordRow のパラメータに渡せない(arg3)。型エイリアスの型引数も同じである(arg4):

  $ cat > arg1.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > let f(c: Cb[Int32]): Unit = ()
  > KEL
  $ diktor --type-check arg1.kel
  ! arg1.kel:2:13: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]
  $ cat > arg2.kel <<'KEL'
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > let f(c: Cell[Int32]): Int32 = 1
  > KEL
  $ diktor --type-check arg2.kel
  ! arg2.kel:2:10: 型エラー: 型構成子 Cell の第1引数のカインドが一致しません: Region を期待しましたが Int32 は Type です
  [1]
  $ cat > arg3.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let f(r: Rec[{Console}]): Int32 = 1
  > KEL
  $ diktor --type-check arg3.kel
  ! arg3.kel:2:14: 型エラー: レコードの行の位置に、エフェクト行は書けません
  [1]
  $ cat > arg4.kel <<'KEL'
  > type Fn[E: EffectRow] = () => Unit @ E
  > let f(g: Fn[Int32]): Unit = ()
  > KEL
  $ diktor --type-check arg4.kel
  ! arg4.kel:2:13: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]

1 個の型パラメータが持つカインドは 1 つである。関数の型パラメータを、EffectRow のパラメータと RecordRow のパラメータの両方には渡せない(arg5)。
RecordRow と注釈した型パラメータは、EffectRow のパラメータに渡せない(arg6)。Region のパラメータに渡した型パラメータは、値の型の位置に書けない(arg7):

  $ cat > arg5.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let f[X](c: Cb[X], r: Rec[X]): Int32 = 1
  > KEL
  $ diktor --type-check arg5.kel
  ! arg5.kel:3:27: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): X
  [1]
  $ cat > arg6.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > let f[X: RecordRow](c: Cb[X]): Int32 = 1
  > KEL
  $ diktor --type-check arg6.kel
  ! arg6.kel:2:27: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): X
  [1]
  $ cat > arg7.kel <<'KEL'
  > type Slot[h: Region] = Ref[h, Int32]
  > let f[A](s: Slot[A], x: A): Int32 = 1
  > KEL
  $ diktor --type-check arg7.kel
  ! arg7.kel:2:25: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  [1]

本体で使わないパラメータ
========================

本体で使わないパラメータも、書いた形のカインドを持つ。型引数は、そのカインドで読む(unused):

  $ cat > unused.kel <<'KEL'
  > newtype P[E: EffectRow] = P(Int32)
  > newtype Q[R: RecordRow] = Q(Int32)
  > newtype S[h: Region] = S(Int32)
  > type T[A, R: RecordRow] = A
  > let f(p: P[{Console}], q: Q[{}], t: T[Int32, {}]): Int32 = 1
  > let g[E, R](p: P[E], q: Q[R], k: () => Unit @ E, r: {x: Int32 extends R}): Int32 = 2
  > let tag[h](r: Ref[h, Int32]): S[h] = S(Ref.get(r))
  > let untag[h](s: S[h], r: Ref[h, Int32]): Int32 = s match { case S(n) => n }
  > KEL
  $ diktor --type-check unused.kel
  f : (P[{Console}], Q[{}], Int32) => Int32
  g : (P[R1], Q[R2], () => {} @ R1, {x: Int32 extends R2}) => Int32
  tag : (Ref[h, Int32]) => S[h] @ {Heap[h] extends R1}
  untag : (S[h], Ref[h, Int32]) => Int32

違うカインドの型引数は渡せない(unused1〜unused3)。本体で使わないパラメータに渡した型パラメータも、そのカインドに決まる(unused4、unused5):

  $ cat > unused1.kel <<'KEL'
  > newtype P[E: EffectRow] = P(Int32)
  > let g(p: P[Int32]): Int32 = 1
  > KEL
  $ diktor --type-check unused1.kel
  ! unused1.kel:2:12: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  [1]
  $ cat > unused2.kel <<'KEL'
  > newtype Q[R: RecordRow] = Q(Int32)
  > let f(q: Q[{Console}]): Int32 = 1
  > KEL
  $ diktor --type-check unused2.kel
  ! unused2.kel:2:12: 型エラー: レコードの行の位置に、エフェクト行は書けません
  [1]
  $ cat > unused3.kel <<'KEL'
  > newtype S[h: Region] = S(Int32)
  > let f(s: S[Int32]): Int32 = 1
  > KEL
  $ diktor --type-check unused3.kel
  ! unused3.kel:2:10: 型エラー: 型構成子 S の第1引数のカインドが一致しません: Region を期待しましたが Int32 は Type です
  [1]
  $ cat > unused4.kel <<'KEL'
  > newtype P[E: EffectRow] = P(Int32)
  > let g[X](p: P[X], x: X): Int32 = 1
  > KEL
  $ diktor --type-check unused4.kel
  ! unused4.kel:2:22: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: EffectRow
  [1]
  $ cat > unused5.kel <<'KEL'
  > type T[A, R: RecordRow] = A
  > let g[X](t: T[Int32, X], k: () => Unit @ X): Int32 = 1
  > KEL
  $ diktor --type-check unused5.kel
  ! unused5.kel:2:42: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): X
  [1]

注釈を書かなければ、本体で使わないパラメータは Type である。エフェクト行は渡せない(unused6):

  $ cat > unused6.kel <<'KEL'
  > newtype P[E] = P(Int32)
  > let f(p: P[{Console}]): Int32 = 1
  > KEL
  $ diktor --type-check unused6.kel
  ! unused6.kel:2:12: 型エラー: エフェクトラベルはこの位置(レコード型)では使えません
  [1]

関数の型パラメータも、シグネチャで使わなくても、注釈を書ける(unused7):

  $ cat > unused7.kel <<'KEL'
  > let f[E: EffectRow](x: Int32): Int32 = x
  > let g[X: RecordRow](x: Int32): Int32 = x
  > echoln(show(f(1) + g(2)))
  > KEL
  $ diktor unused7.kel
  3

`[_]` とカインドの注釈
======================

カインドの注釈は、`[_]` を付けたパラメータには書けない。
newtype、型エイリアス、関数、メソッド、extern、ローカル関数のどれでも同じである(both1〜both6):

  $ cat > both1.kel <<'KEL'
  > newtype App[F[_]: EffectRow] = App(F[Int32])
  > KEL
  $ diktor --type-check both1.kel
  ! both1.kel:1:1: 型エラー: 型パラメータ F に、[_] とカインドの注釈の両方は書けません
  [1]
  $ cat > both2.kel <<'KEL'
  > type App[F[_]: RecordRow] = F[Int32]
  > KEL
  $ diktor --type-check both2.kel
  ! both2.kel:1:1: 型エラー: 型パラメータ F に、[_] とカインドの注釈の両方は書けません
  [1]
  $ cat > both3.kel <<'KEL'
  > let f[F[_]: Region](x: F[Int32]): Int32 = 1
  > KEL
  $ diktor --type-check both3.kel
  ! both3.kel:1:5: 型エラー: 型パラメータ F に、[_] とカインドの注釈の両方は書けません
  [1]
  $ cat > both4.kel <<'KEL'
  > type class C[A] { val m[F[_]: EffectRow]: (A, F[Int32]) => Int32 }
  > KEL
  $ diktor --type-check both4.kel
  ! both4.kel:1:1: 型エラー: 型パラメータ F に、[_] とカインドの注釈の両方は書けません
  [1]
  $ cat > both5.kel <<'KEL'
  > extern "C" let c_f[F[_]: RecordRow](x: F[Int32]): Int32
  > KEL
  $ diktor --type-check both5.kel
  ! both5.kel:1:1: 型エラー: 型パラメータ F に、[_] とカインドの注釈の両方は書けません
  [1]
  $ cat > both6.kel <<'KEL'
  > let outer(): Int32 = {
  >   let f[F[_]: Region](x: F[Int32]): Int32 = 1
  >   1
  > }
  > KEL
  $ diktor --type-check both6.kel
  ! both6.kel:2:7: 型エラー: 型パラメータ F に、[_] とカインドの注釈の両方は書けません
  [1]

4 語と `+`
==========

4 語をカインドの注釈として読むのは、1 語だけを書いたときである。`+` で型クラスの制約と並べた形は型エラーになる。
4 語が先でも後でも、4 語どうしを並べても同じである(plus1〜plus5):

  $ cat > plus1.kel <<'KEL'
  > newtype Cb[E: EffectRow + Show] = Cb(() => Unit @ E)
  > KEL
  $ diktor --type-check plus1.kel
  ! plus1.kel:1:1: 型エラー: 型パラメータ E のカインドの注釈 EffectRow は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]
  $ cat > plus2.kel <<'KEL'
  > let f[A: Show + RecordRow](x: A): String = show(x)
  > KEL
  $ diktor --type-check plus2.kel
  ! plus2.kel:1:5: 型エラー: 型パラメータ A のカインドの注釈 RecordRow は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]
  $ cat > plus3.kel <<'KEL'
  > type class C[A] { val m[h: Region + Eq]: (A, Ref[h, Int32]) => Int32 }
  > KEL
  $ diktor --type-check plus3.kel
  ! plus3.kel:1:1: 型エラー: 型パラメータ h のカインドの注釈 Region は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]
  $ cat > plus4.kel <<'KEL'
  > let f[E: EffectRow + RecordRow](g: () => Unit @ E): Unit @ E = g()
  > KEL
  $ diktor --type-check plus4.kel
  ! plus4.kel:1:5: 型エラー: 型パラメータ E のカインドの注釈 EffectRow は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]
  $ cat > plus5.kel <<'KEL'
  > type T[R: RecordRow + Region] = {x: Int32 extends R}
  > KEL
  $ diktor --type-check plus5.kel
  ! plus5.kel:1:1: 型エラー: 型パラメータ R のカインドの注釈 RecordRow は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]

Type はカインドの注釈に書けない。関数では、Type という名前の型クラスの制約として読む(type1)。
newtype のパラメータには、型クラスの制約を書けない(type2):

  $ cat > type1.kel <<'KEL'
  > let f[A: Type](x: A): A = x
  > KEL
  $ diktor --type-check type1.kel
  ! type1.kel:1:5: 型エラー: 未知のクラス: Type
  [1]
  $ cat > type2.kel <<'KEL'
  > newtype Box[A: Type] = Box(A)
  > KEL
  $ diktor --type-check type2.kel
  ! type2.kel:1:1: 型エラー: newtype Box の型パラメータ A には型クラスの制約を書けません
  [1]

4 語の名前
==========

EffectRow、RecordRow、Region という名前の型クラスは宣言できない(cls1〜cls3):

  $ cat > cls1.kel <<'KEL'
  > type class EffectRow[A] { val m: (A) => Int32 }
  > KEL
  $ diktor --type-check cls1.kel
  ! cls1.kel:1:1: 型エラー: EffectRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]
  $ cat > cls2.kel <<'KEL'
  > type class RecordRow[A] { val m: (A) => Int32 }
  > KEL
  $ diktor --type-check cls2.kel
  ! cls2.kel:1:1: 型エラー: RecordRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]
  $ cat > cls3.kel <<'KEL'
  > type class Region[F[_]] { val m[A]: (F[A]) => Int32 }
  > KEL
  $ diktor --type-check cls3.kel
  ! cls3.kel:1:1: 型エラー: Region はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]

標準環境を読まないときも同じである:

  $ diktor --no-prelude --type-check cls1.kel
  ! cls1.kel:1:1: 型エラー: EffectRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]

--prelude で差し替えたプレリュードのファイルでも宣言できない。診断はプレリュードのファイルの位置を指す:

  $ cat > clspre.kel <<'KEL'
  > type class RecordRow[A] { val m: (A) => Int32 }
  > KEL
  $ printf '%s\n' 'let x = 1' > clsuse.kel
  $ diktor --prelude clspre.kel --type-check clsuse.kel
  ! clspre.kel:1:1: 型エラー: RecordRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]
  $ diktor --prelude clspre.kel clsuse.kel
  ! clspre.kel:1:1: 型エラー: RecordRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]

4 語は予約語ではない。型、型エイリアス、エフェクトの名前に使える(name1):

  $ cat > name1.kel <<'KEL'
  > newtype RecordRow = RecordRow(Int32)
  > type EffectRow = (RecordRow, RecordRow)
  > effect Region = { here: () => Int32 }
  > let first(p: EffectRow): RecordRow = p._0
  > let unrow(r: RecordRow): Int32 = r match { case RecordRow(n) => n }
  > let where_(): Int32 @ Region = perform Region.here()
  > let n = where_() handle { case here() => resume(7) }
  > echoln(show(unrow(first((RecordRow(n), RecordRow(2))))))
  > KEL
  $ diktor name1.kel
  7

型パラメータの名前にも使える(name2):

  $ cat > name2.kel <<'KEL'
  > let id[RecordRow](x: RecordRow): RecordRow = x
  > let const_[EffectRow, Region](x: EffectRow, y: Region): EffectRow = x
  > newtype Wrap[VariantRow] = Wrap(VariantRow)
  > echoln(show(id(1) + const_(2, "s")))
  > KEL
  $ diktor name2.kel
  3

RecordRow という名前の型があっても、制約の位置の `RecordRow` はカインドの注釈である。
getx の `S: RecordRow` は注釈で、`w: RecordRow` は newtype の RecordRow を指す(name3)。
パラメータの名前と注釈に同じ語を書いた `[RecordRow: RecordRow]` と `[Region: Region]` も読める(name4):

  $ cat > name3.kel <<'KEL'
  > newtype RecordRow = RecordRow(Int32)
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let getx[S: RecordRow](r: Rec[S], w: RecordRow): Int32 = r match { case Rec(p) => p.x }
  > echoln(show(getx(Rec({x = 1, y = 2}), RecordRow(0))))
  > KEL
  $ diktor --type-check name3.kel
  getx : (Rec[R1], RecordRow) => Int32
  _ : {}
  $ diktor name3.kel
  1
  $ cat > name4.kel <<'KEL'
  > newtype Rec[RecordRow: RecordRow] = Rec({x: Int32 extends RecordRow})
  > let getx[Region: Region](r: Ref[Region, Int32]): Int32 @ Heap[Region] = Ref.get(r)
  > echoln(show(run h { getx(Ref.new(1)) }))
  > KEL
  $ diktor name4.kel
  1

エフェクトの名前 RecordRow、EffectRow のエイリアスの名前 EffectRow、EffectRow の型パラメータの名前 Region を、同時に使える(name5):

  $ cat > name5.kel <<'KEL'
  > effect RecordRow = { get: () => Int32 }
  > type EffectRow: EffectRow = {RecordRow}
  > let f[Region: EffectRow](g: () => Int32 @ {RecordRow extends Region}): Int32 @ Region = g() handle { case get() => resume(5) }
  > let ask(): Int32 @ EffectRow = perform RecordRow.get()
  > echoln(show(f(ask)))
  > KEL
  $ diktor name5.kel
  5

型エイリアスの結果の注釈
========================

型エイリアスの結果の注釈に書けるのは、Type と EffectRow の 2 語である。ほかの語は型エラーになる。
宣言のない名前(res1)、型クラスの名前(res2)、Region(res3):

  $ cat > res1.kel <<'KEL'
  > type K: Foo = Int32
  > KEL
  $ diktor --type-check res1.kel
  ! res1.kel:1:1: 型エラー: 型エイリアス K の結果のカインドの注釈に Foo は書けません(書けるのは Type、EffectRow です)
  [1]
  $ cat > res2.kel <<'KEL'
  > type K: Show = Int32
  > KEL
  $ diktor --type-check res2.kel
  ! res2.kel:1:1: 型エラー: 型エイリアス K の結果のカインドの注釈に Show は書けません(書けるのは Type、EffectRow です)
  [1]
  $ cat > res3.kel <<'KEL'
  > type IdH[h: Region]: Region = h
  > KEL
  $ diktor --type-check res3.kel
  ! res3.kel:1:1: 型エラー: 型エイリアス IdH の結果のカインドの注釈に Region は書けません(書けるのは Type、EffectRow です)
  [1]

リージョンは、エイリアスの結果にならない。注釈を省いても、右辺がリージョンになるエイリアスは型エラーである(res4):

  $ cat > res4.kel <<'KEL'
  > type IdH[h: Region] = h
  > KEL
  $ diktor --type-check res4.kel
  ! res4.kel:1:23: 型エラー: Type エイリアス IdH の本体のカインドが Type ではありません: ς1 :: Region(リージョンに名前を付ける型エイリアスは書けません)
  [1]

`: Type` は、注釈を省略した形と同じである(res5)。
どちらの Id も値の型のエイリアスなので、エフェクト行の位置に書くと同じ診断になる(res6、res7):

  $ cat > res5.kel <<'KEL'
  > type Id[A]: Type = A
  > type Id2[A] = A
  > let f(x: Id[Int32]): Id2[Int32] = x
  > echoln(show(f(1)))
  > KEL
  $ diktor --type-check res5.kel
  f : (Int32) => Int32
  _ : {}
  $ diktor res5.kel
  1
  $ cat > res6.kel <<'KEL'
  > type Id[A]: Type = A
  > let f[E](g: () => Unit @ Id[E]): Unit = ()
  > KEL
  $ diktor --type-check res6.kel
  ! res6.kel:2:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  [1]
  $ cat > res7.kel <<'KEL'
  > type Id[A] = A
  > let f[E](g: () => Unit @ Id[E]): Unit = ()
  > KEL
  $ diktor --type-check res7.kel
  ! res7.kel:2:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1 :: Type
  [1]

右辺のカインドは、結果のカインドと一致しなければならない。エフェクト行のエイリアスに注釈のない別名は付けられない(res8):

  $ cat > res8.kel <<'KEL'
  > type Out: EffectRow = {Console}
  > type Q = Out
  > KEL
  $ diktor --type-check res8.kel
  ! res8.kel:2:10: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: {Console} :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)
  [1]

データの行のエイリアスは宣言できない。`type E = {}` は空のレコード型のエイリアスで、レコード型の extends の右に書ける(res9)。
結果を RecordRow と注釈した宣言は、右辺が {} でも型エラーになる(res10):

  $ cat > res9.kel <<'KEL'
  > type E = {}
  > type Closed = {x: Int32 extends E}
  > let f(p: Closed): Int32 = p.x
  > echoln(show(f({x = 1})))
  > KEL
  $ diktor res9.kel
  1
  $ cat > res10.kel <<'KEL'
  > type E: RecordRow = {}
  > let g(x: {a: Int32 extends E}): Int32 = x.a
  > KEL
  $ diktor --type-check res10.kel
  ! res10.kel:1:1: 型エラー: 型エイリアス E の結果のカインドの注釈に RecordRow は書けません(書けるのは Type、EffectRow です)
  [1]

型構成子は、エイリアスの結果にならない。右辺が型構成子のカインドを持つエイリアスは型エラーである(ctor1、ctor2):

  $ cat > ctor1.kel <<'KEL'
  > type Q[H[_]] = H
  > KEL
  $ diktor --type-check ctor1.kel
  ! ctor1.kel:1:16: 型エラー: Type エイリアス Q の本体のカインドが Type ではありません: ς1 :: [_] Type(型構成子に名前を付ける型エイリアスは書けません)
  [1]
  $ cat > ctor2.kel <<'KEL'
  > type P[G[_, _], A] = G[A]
  > KEL
  $ diktor --type-check ctor2.kel
  ! ctor2.kel:1:22: 型エラー: Type エイリアス P の本体のカインドが Type ではありません: ς1[ς2] :: [_] Type(型構成子に名前を付ける型エイリアスは書けません)
  [1]

型構成子のパラメータに型引数をすべて付けた右辺は Type なので、書ける(ctor3):

  $ cat > ctor3.kel <<'KEL'
  > type Ap[F[_], A] = F[A]
  > let f[G[_]](x: Ap[G, Int32]): Int32 = 1
  > echoln(show(f(Some(1))))
  > KEL
  $ diktor ctor3.kel
  1

注釈を書けないパラメータ
========================

型クラスのパラメータに、カインドの注釈は書けない(cp1〜cp3):

  $ cat > cp1.kel <<'KEL'
  > type class C[E: EffectRow] { val m: (Int32) => Int32 @ E }
  > KEL
  $ diktor --type-check cp1.kel
  ! cp1.kel:1:1: 型エラー: クラスパラメータ E にカインドの注釈は書けません(クラスパラメータのカインドは、Type か、E[_] と書いた型構成子です)
  [1]
  $ cat > cp2.kel <<'KEL'
  > type class C[A: RecordRow] { val m: (A) => Int32 }
  > KEL
  $ diktor --type-check cp2.kel
  ! cp2.kel:1:1: 型エラー: クラスパラメータ A にカインドの注釈は書けません(クラスパラメータのカインドは、Type か、A[_] と書いた型構成子です)
  [1]
  $ cat > cp3.kel <<'KEL'
  > type class C[h: Region] { val m: (Ref[h, Int32]) => Int32 }
  > KEL
  $ diktor --type-check cp3.kel
  ! cp3.kel:1:1: 型エラー: クラスパラメータ h にカインドの注釈は書けません(クラスパラメータのカインドは、Type か、h[_] と書いた型構成子です)
  [1]

型クラスの制約を書いた形は、別の診断になる(cp4)。
注釈を書かない型クラスのパラメータは Type なので、エフェクト行の位置には書けない。診断は注釈を案内しない(cp5):

  $ cat > cp4.kel <<'KEL'
  > type class C[A: Show] { val m: (A) => Int32 }
  > KEL
  $ diktor --type-check cp4.kel
  ! cp4.kel:1:1: 型エラー: クラスパラメータに制約は書けません(スーパークラスは入れないという設計上の決定です。両方が必要なときは [A: Eq + Ord] のように並べて書いてください)
  [1]
  $ cat > cp5.kel <<'KEL'
  > type class C[E] { val m: (Int32) => Int32 @ E }
  > KEL
  $ diktor --type-check cp5.kel
  ! cp5.kel:1:45: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(クラスパラメータのカインドは、Type か、E[_] と書いた型構成子です)
  [1]

インスタンスの型パラメータにも、カインドの注釈は書けない(inst1)。
インスタンスの型パラメータは、対応する `_` の位置で型構成子のパラメータが持つカインドを持つので、注釈のない形で EffectRow になる(inst2):

  $ cat > inst1.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance [E: EffectRow] Sz[Cb[_]] { let sz(c) = 1 }
  > KEL
  $ diktor --type-check inst1.kel
  ! inst1.kel:3:1: 型エラー: インスタンスの型パラメータ E にカインドの注釈は書けません(カインドは対象の型から決まります)
  [1]
  $ cat > inst2.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance [E] Sz[Cb[_]] {
  >   let sz(c) = { let d: Cb[E] = c; 1 }
  > }
  > echoln(show(sz(Cb(fn() => ()))))
  > KEL
  $ diktor inst2.kel
  1

対話的な実行
============

注釈つきの宣言を、後の入力で使える。カインドの合わない入力は拒否し、その後の入力も受け付ける:

  $ diktor --repl <<'EOF2'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > type Ext[R: RecordRow] = {x: Int32 extends R}
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > let call[E](c: Cb[E]): Unit @ E = c match { case Cb(g) => g() }
  > let px[S](p: Ext[S]): Int32 = p.x
  > let read[h](c: Cell[h]): Int32 @ Heap[h] = c match { case Cell(r) => Ref.get(r) }
  > call(Cb(fn() => echoln("cb")))
  > px({x = 1, y = "y"})
  > run h { read(Cell(Ref.new(3))) }
  > let bad(c: Cb[Int32]): Unit = ()
  > let bad2[X](c: Cb[X], p: Ext[X]): Int32 = 1
  > let bad3[h](c: Cell[h], x: h): Int32 = 1
  > px({x = 2})
  > EOF2
  call : (Cb[R1]) => {} @ R1 = <fn>
  px : ({x: Int32 extends R1}) => Int32 = <fn>
  read : (Cell[h]) => Int32 @ {Heap[h]} = <fn>
  cb
  _ : Int32 = 1
  _ : Int32 = 3
  ! <stdin>:10:15: 型エラー: 型 Int32 はエフェクトではありません(ここにはエフェクト行が必要です)
  ! <stdin>:11:30: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): X
  ! <stdin>:12:28: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: Region
  _ : Int32 = 2

注釈のない宣言を拒否した後に、同じ名前を注釈つきで宣言し直せる。拒否した宣言の名前は残らない:

  $ diktor --repl <<'EOF2'
  > newtype N[E] = N(() => Unit @ E)
  > N(fn() => ())
  > newtype N[E: EffectRow] = N(() => Unit @ E)
  > let run_n[E](n: N[E]): Unit @ E = n match { case N(g) => g() }
  > run_n(N(fn() => echoln("n")))
  > type T[R] = {x: Int32 extends R}
  > type T[R: RecordRow] = {x: Int32 extends R}
  > let tx[S](p: T[S]): Int32 = p.x
  > tx({x = 4, y = 5})
  > EOF2
  ! <stdin>:1:31: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  ! <stdin>:2:1: 型エラー: 未知のコンストラクタ: N
  run_n : (N[R1]) => {} @ R1 = <fn>
  n
  ! <stdin>:6:13: 型エラー: 型パラメータ R のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に R: RecordRow と書いてください)
  tx : ({x: Int32 extends R1}) => Int32 = <fn>
  _ : Int32 = 4

:reset の後は、前の宣言の注釈も残らない。同じ名前を、別のカインドのパラメータで宣言できる:

  $ diktor --repl <<'EOF2'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > let call[E](c: Cb[E]): Unit @ E = c match { case Cb(g) => g() }
  > :reset
  > let call2[E](c: Cb[E]): Unit @ E = ()
  > newtype Cb[R: RecordRow] = Cb({x: Int32 extends R})
  > let getx[S](c: Cb[S]): Int32 = c match { case Cb(p) => p.x }
  > getx(Cb({x = 1, y = 2}))
  > let f[E](c: Cb[E], g: () => Unit @ E): Unit = ()
  > EOF2
  call : (Cb[R1]) => {} @ R1 = <fn>
  ! <stdin>:4:17: 型エラー: 未知の型: Cb
  getx : (Cb[R1]) => Int32 = <fn>
  _ : Int32 = 1
  ! <stdin>:8:36: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E

4 語の名前の型クラスは、対話的な実行でも宣言できない。拒否の後に、同じ名前の型を宣言でき、制約の位置の語は注釈のままである:

  $ diktor --repl <<'EOF2'
  > type class RecordRow[A] { val m: (A) => Int32 }
  > type class Region[F[_]] { val m[A]: (F[A]) => Int32 }
  > type class EffectRow[A] { val m: (A) => Int32 }
  > newtype RecordRow = RecordRow(Int32)
  > type T[R: RecordRow] = {x: Int32 extends R}
  > let w[R: RecordRow](p: T[R], r: RecordRow): Int32 = p.x
  > w({x = 6, z = 0}, RecordRow(0))
  > EOF2
  ! <stdin>:1:1: 型エラー: RecordRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  ! <stdin>:2:1: 型エラー: Region はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  ! <stdin>:3:1: 型エラー: EffectRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  w : ({x: Int32 extends R1}, RecordRow) => Int32 = <fn>
  _ : Int32 = 6

--prelude で差し替えたプレリュードのファイルが 4 語の名前の型クラスを宣言していると、対話的な実行は始まらない:

  $ printf '%s\n' '1 + 1' > clsin.txt
  $ diktor --repl --prelude clspre.kel < clsin.txt
  ! clspre.kel:1:1: 型エラー: RecordRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]

`[A: Type]` の Type は型クラスの名前として読む(LangSpec §3.2)。Type という名前の型クラスを宣言していれば、
その型クラスの制約になる:

  $ cat > typeclass.kel <<'KEL'
  > type class Type[A] { val mention: (A) => String }
  > type instance Type[Int32] { let mention(x) = show(x) }
  > let speak[A: Type](a: A): String = mention(a)
  > echoln(speak(2))
  > echoln(speak("s"))
  > KEL
  $ diktor --type-check typeclass.kel
  speak : [A: Type] (A) => String
  _ : {}
  ! typeclass.kel:5:14: 型エラー: String は Type のインスタンスではありません
  [1]

VariantRow と Row
=================

VariantRow は、ヴァリアント型の行のカインドの注釈である。newtype、型エイリアス、関数、メソッド、extern の型パラメータに書ける。
VariantRow のパラメータへの型引数の {} は、ヴァリアントの空の行である(variant):

  $ cat > variant.kel <<'KEL'
  > newtype V[Q: VariantRow] = MkV(#Z | Q)
  > type Or[Q: VariantRow] = #A(Int32) | Q
  > let get[Q: VariantRow](x: Or[Q]): Int32 = x match { case #A(n) => n case _ => 0 }
  > type class Tag[A] { val tag[Q: VariantRow]: (A, #A | Q) => Int32 }
  > extern "C" let c_tag[Q: VariantRow](x: #A | Q): Int32
  > let v: V[{}] = MkV(#Z)
  > let w: Or[{}] = #A(3)
  > echoln(show(get(w) + get(#B)))
  > KEL
  $ diktor --type-check variant.kel
  get : (#A(Int32) | R1) => Int32
  c_tag : (#A | R1) => Int32 @ {Blocking}
  v : V[{}]
  w : #A(Int32)
  _ : {}

VariantRow のパラメータは、レコード型の extends の右、エフェクト行の位置、値の型の位置に書けない(varrec、vareff、varval)。
注釈のない newtype と型エイリアスのパラメータをヴァリアント型の末尾に書いたときは、VariantRow の注釈を案内する(varnone)。
データの行に名前を付ける型エイリアスは書けない(varalias)。制約の並びには入れられない(varplus):

  $ cat > varrec.kel <<'KEL'
  > newtype Bad[Q: VariantRow] = Bad({x: Int32 extends Q})
  > KEL
  $ diktor --type-check varrec.kel
  ! varrec.kel:1:34: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): Q
  [1]
  $ cat > vareff.kel <<'KEL'
  > newtype Bad[Q: VariantRow] = Bad(() => Unit @ Q)
  > KEL
  $ diktor --type-check vareff.kel
  ! vareff.kel:1:47: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): Q
  [1]
  $ cat > varval.kel <<'KEL'
  > newtype Bad[Q: VariantRow] = Bad(Q)
  > KEL
  $ diktor --type-check varval.kel
  ! varval.kel:1:34: 型エラー: コンストラクタ Bad のフィールドの型のカインドが Type ではありません: R1 :: VariantRow
  [1]
  $ cat > varnone.kel <<'KEL'
  > newtype Bad[Q] = Bad(#A | Q)
  > KEL
  $ diktor --type-check varnone.kel
  ! varnone.kel:1:22: 型エラー: 型パラメータ Q のカインドは Type なので、ヴァリアントの行の位置には書けません(ヴァリアントの行のパラメータは、束縛子に Q: VariantRow と書いてください)
  [1]
  $ cat > varalias.kel <<'KEL'
  > type Bad[Q: VariantRow] = Q
  > KEL
  $ diktor --type-check varalias.kel
  ! varalias.kel:1:27: 型エラー: Type エイリアス Bad の本体のカインドが Type ではありません: ς1 :: VariantRow(ヴァリアントの行に名前を付ける型エイリアスは書けません)
  [1]
  $ cat > varplus.kel <<'KEL'
  > let f[Q: VariantRow + Show](x: #A | Q): Int32 = 1
  > KEL
  $ diktor --type-check varplus.kel
  ! varplus.kel:1:5: 型エラー: 型パラメータ Q のカインドの注釈 VariantRow は、型クラスの制約と + で並べて書けません(カインドの注釈は 1 語だけで書きます)
  [1]

型エイリアスの結果を VariantRow と注釈した宣言と、VariantRow という名前の型クラスの宣言は、型エラーになる(varres、varcls):

  $ cat > varres.kel <<'KEL'
  > type E: VariantRow = {}
  > KEL
  $ diktor --type-check varres.kel
  ! varres.kel:1:1: 型エラー: 型エイリアス E の結果のカインドの注釈に VariantRow は書けません(書けるのは Type、EffectRow です)
  [1]
  $ cat > varcls.kel <<'KEL'
  > type class VariantRow[A] { val m: (A) => Int32 }
  > KEL
  $ diktor --type-check varcls.kel
  ! varcls.kel:1:1: 型エラー: VariantRow はカインドの注釈に使う語です(EffectRow、RecordRow、VariantRow、Region という名前の型クラスは宣言できません)
  [1]

Row はカインドの注釈の語ではなく、普通の名前である。制約の位置に書くと、型クラスの名前として読む。
newtype と型エイリアスのパラメータ(oldnew、oldalias)、関数、メソッド、extern の型パラメータ(oldfn、oldmethod、oldextern)、
型エイリアスの結果(oldres)のどれでも、型エラーになる:

  $ cat > oldnew.kel <<'KEL'
  > newtype N[R: Row] = N({a: Int32 extends R})
  > KEL
  $ diktor --type-check oldnew.kel
  ! oldnew.kel:1:1: 型エラー: newtype N の型パラメータ R には型クラスの制約を書けません
  [1]
  $ cat > oldalias.kel <<'KEL'
  > type T[R: Row] = {a: Int32 extends R}
  > KEL
  $ diktor --type-check oldalias.kel
  ! oldalias.kel:1:1: 型エラー: 型エイリアス T の型パラメータ R には型クラスの制約を書けません
  [1]
  $ cat > oldfn.kel <<'KEL'
  > let f[R: Row](x: {a: Int32 extends R}): Int32 = x.a
  > KEL
  $ diktor --type-check oldfn.kel
  ! oldfn.kel:1:5: 型エラー: 未知のクラス: Row
  [1]
  $ cat > oldmethod.kel <<'KEL'
  > type class C[A] { val m[R: Row]: (A, {extends R}) => Int32 }
  > KEL
  $ diktor --type-check oldmethod.kel
  ! oldmethod.kel:1:1: 型エラー: 未知のクラス: Row
  [1]
  $ cat > oldextern.kel <<'KEL'
  > extern "C" let c_f[R: Row](x: {a: Int32 extends R}): Int32
  > KEL
  $ diktor --type-check oldextern.kel
  ! oldextern.kel:1:1: 型エラー: 未知のクラス: Row
  [1]
  $ cat > oldres.kel <<'KEL'
  > type E: Row = {}
  > KEL
  $ diktor --type-check oldres.kel
  ! oldres.kel:1:1: 型エラー: 型エイリアス E の結果のカインドの注釈に Row は書けません(書けるのは Type、EffectRow です)
  [1]

Row という名前の型クラスは宣言でき、`[A: Row]` はその型クラスの制約になる(rowclass):

  $ cat > rowclass.kel <<'KEL'
  > type class Row[A] { val width: (A) => Int32 }
  > type instance Row[String] { let width(s) = 7 }
  > let twice[A: Row](x: A): Int32 = width(x) + width(x)
  > echoln(show(twice("ab")))
  > echoln(show(twice(1)))
  > KEL
  $ diktor --type-check rowclass.kel
  twice : [A: Row] (A) => Int32
  _ : {}
  ! rowclass.kel:5:13: 型エラー: Int32 は Row のインスタンスではありません
  [1]
