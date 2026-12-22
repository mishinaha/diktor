行を書く位置と、行を書けない位置の検査である(LangSpec §3.2、§3.3、§13.1、§14.1)。

Heap は、カインド Region の型引数を 1 個取る。行は渡せない。
同じ型パラメータを Heap の引数と行の両方に使うこともできない:

  $ cat > heaprow.kel <<'KEL'
  > type R: EffectRow = {Print}
  > let a(): Unit @ Heap[R] = ()
  > KEL
  $ diktor heaprow.kel
  ! heaprow.kel:2:22: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: {Print} :: EffectRow
  [1]
  $ cat > heapbrace.kel <<'KEL'
  > type R: EffectRow = {Print}
  > let a(x: () => Unit @ {Heap[R], Console}): Unit = ()
  > KEL
  $ diktor heapbrace.kel
  ! heapbrace.kel:2:29: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: {Print} :: EffectRow
  [1]
  $ cat > heapvar.kel <<'KEL'
  > let f[E](g: () => Unit @ E, h: () => Unit @ Heap[E]): Unit = ()
  > KEL
  $ diktor heapvar.kel
  ! heapvar.kel:1:50: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: ς1 :: EffectRow
  [1]
  $ cat > heapnt.kel <<'KEL'
  > newtype Bx[R: EffectRow] = Bx(() => Unit @ R, () => Unit @ Heap[R])
  > KEL
  $ diktor heapnt.kel
  ! heapnt.kel:1:65: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: R1 :: EffectRow
  [1]
  $ cat > heapbare.kel <<'KEL'
  > let a(): Unit @ Heap = ()
  > KEL
  $ diktor heapbare.kel
  ! heapbare.kel:1:17: 型エラー: エフェクト Heap には型引数が 1 個必要です
  [1]
  $ cat > heapbare2.kel <<'KEL'
  > let a(): Unit @ {Print, Heap} = ()
  > KEL
  $ diktor heapbare2.kel
  ! heapbare2.kel:1:17: 型エラー: エフェクト Heap には型引数が 1 個必要です
  [1]
  $ cat > heaptwo.kel <<'KEL'
  > let a(): Unit @ Heap[Int32, Int32] = ()
  > KEL
  $ diktor heaptwo.kel
  ! heaptwo.kel:1:17: 型エラー: エフェクト Heap には型引数が 1 個必要です
  [1]

Unit はリージョンではない。Ref の第 1 引数にも、Heap の引数にも書けない。{} と書いても同じである:

  $ cat > heapunit.kel <<'KEL'
  > let f(r: Ref[Unit, Int32]) = Ref.get(r)
  > KEL
  $ diktor --type-check heapunit.kel
  ! heapunit.kel:1:10: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが {} は Type です
  [1]
  $ cat > heapunit2.kel <<'KEL'
  > let g(x: () => Unit @ {Heap[{}]}): Int32 = 1
  > KEL
  $ diktor --type-check heapunit2.kel
  ! heapunit2.kel:1:29: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: {} :: Type
  [1]

ほかのエフェクトは型引数を取らない。エフェクトの宣言には型パラメータを書けない:

  $ cat > printarg.kel <<'KEL'
  > let a(): Unit @ Print[Int32] = ()
  > KEL
  $ diktor printarg.kel
  ! printarg.kel:1:17: 型エラー: エフェクト Print は型引数を取りません
  [1]
  $ cat > userarg.kel <<'KEL'
  > effect Ask = { ask: () => Int32 }
  > let a(): Unit @ {Print, Ask[Int32]} = ()
  > KEL
  $ diktor userarg.kel
  ! userarg.kel:2:17: 型エラー: エフェクト Ask は型引数を取りません
  [1]

リージョンの型パラメータを書いた Heap[h] は、型検査に通る。値の型を書いた Heap[Int32] は、型エラーになる:

  $ cat > heapint.kel <<'KEL'
  > let g(x: () => Unit @ Heap[Int32]): Int32 = 1
  > KEL
  $ diktor heapint.kel
  ! heapint.kel:1:28: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: Int32 :: Type
  [1]
  $ cat > heapok.kel <<'KEL'
  > let get[h](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > echoln(show(run h { get(Ref.new(3)) }))
  > KEL
  $ diktor heapok.kel
  3

EffectRow のエイリアスは、ヴァリアント型の要素と、レコード型の extends の右に書けない。
エイリアスが空の行でも、引数を付けても、module で修飾しても同じである:

  $ cat > varrow.kel <<'KEL'
  > type O: EffectRow = {Print}
  > type V = #A | O
  > KEL
  $ diktor varrow.kel
  ! varrow.kel:2:10: 型エラー: ヴァリアント型の要素に EffectRow の型エイリアスは書けません
  [1]
  $ cat > varempty.kel <<'KEL'
  > type O: EffectRow = {}
  > let f(x: #A | O): Int32 = 1
  > KEL
  $ diktor varempty.kel
  ! varempty.kel:2:10: 型エラー: ヴァリアント型の要素に EffectRow の型エイリアスは書けません
  [1]
  $ cat > varargs.kel <<'KEL'
  > type W[E: EffectRow]: EffectRow = {Print extends E}
  > let f[R](x: #A | W[R]): Int32 = 1
  > KEL
  $ diktor varargs.kel
  ! varargs.kel:2:13: 型エラー: ヴァリアント型の要素に EffectRow の型エイリアスは書けません
  [1]
  $ cat > varmid.kel <<'KEL'
  > type O: EffectRow = {}
  > let f(x: O | #A): Int32 = 1
  > KEL
  $ diktor varmid.kel
  ! varmid.kel:2:10: 型エラー: ヴァリアント型の要素に EffectRow の型エイリアスは書けません
  [1]
  $ cat > recrow.kel <<'KEL'
  > type O: EffectRow = {Print}
  > let f(x: {a: Int32 extends O}): Int32 = x.a
  > KEL
  $ diktor recrow.kel
  ! recrow.kel:2:10: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]
  $ cat > recargs.kel <<'KEL'
  > type W[E: EffectRow]: EffectRow = E
  > let f[R](x: {a: Int32 extends W[R]}): Int32 = x.a
  > KEL
  $ diktor recargs.kel
  ! recargs.kel:2:13: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]
  $ cat > recmod.kel <<'KEL'
  > module M { pub type O: EffectRow = {Print} }
  > let f(x: {a: Int32 extends M.O}): Int32 = x.a
  > KEL
  $ diktor recmod.kel
  ! recmod.kel:2:10: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]

エフェクト行の extends の右には書ける。VariantRow の型パラメータはヴァリアント型の末尾に、RecordRow の型パラメータはレコード型の extends の右に書ける。
同じ名前の型パラメータがあれば、名前は型パラメータを指す。newtype と型エイリアスのパラメータは、注釈しなければ
カインドが Type なので、どちらの位置にも書けない(rowno、rowno2):

  $ cat > rowok.kel <<'KEL'
  > type O: EffectRow = {Console}
  > let f(x: Int32): Int32 @ {Print extends O} = x
  > type Open[R: VariantRow] = #A | R
  > let g(x: Open[{}]): Int32 = x match { case #A => 1 }
  > let h[O, Q](x: {a: Int32 extends O}, y: #A | Q): Int32 = x.a
  > type Id[A: RecordRow] = {extends A}
  > type V[R: RecordRow] = {a: Int32 extends Id[R]}
  > let i(x: V[{}]): Int32 = x.a
  > echoln(show(g(#A) + h({a = 3, b = 4}, #A) + i({a = 2})))
  > KEL
  $ diktor rowok.kel
  6
  $ cat > rowno.kel <<'KEL'
  > type Open[R] = #A | R
  > KEL
  $ diktor rowno.kel
  ! rowno.kel:1:16: 型エラー: 型パラメータ R のカインドは Type なので、ヴァリアントの行の位置には書けません(ヴァリアントの行のパラメータは、束縛子に R: VariantRow と書いてください)
  [1]
  $ cat > rowno2.kel <<'KEL'
  > newtype Ext[R] = Ext({a: Int32 extends R})
  > KEL
  $ diktor rowno2.kel
  ! rowno2.kel:1:22: 型エラー: 型パラメータ R のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に R: RecordRow と書いてください)
  [1]

エフェクト行のカインド EffectRow、レコード型の行のカインド RecordRow、ヴァリアント型の行のカインド VariantRow は、
互いに別のカインドである。1 個の型パラメータを、エフェクト行の位置とデータの行の位置の両方には使えない。注釈のない関数の型パラメータを
両方の位置で使っても(rowshare、rowshare2)、注釈と違う種類の行の位置で使っても(rowshare3、rowshare4)、
型エラーになる。型パラメータを 2 個に分ければ、型検査に通る(rowsplit):

  $ cat > rowshare.kel <<'KEL'
  > let tie[E](r: {extends E}, f: () => Unit @ E): {extends E} = r
  > KEL
  $ diktor rowshare.kel
  ! rowshare.kel:1:44: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  [1]
  $ cat > rowshare2.kel <<'KEL'
  > let tie[E](f: () => Unit @ E, v: #A | E): Int32 = 1
  > KEL
  $ diktor rowshare2.kel
  ! rowshare2.kel:1:34: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  [1]
  $ cat > rowshare3.kel <<'KEL'
  > let tie[E: RecordRow](f: () => Unit @ E): Int32 = 1
  > KEL
  $ diktor rowshare3.kel
  ! rowshare3.kel:1:39: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  [1]
  $ cat > rowshare4.kel <<'KEL'
  > newtype T[E: EffectRow] = T(() => Unit @ E, #A | E)
  > KEL
  $ diktor rowshare4.kel
  ! rowshare4.kel:1:45: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  [1]
  $ cat > rowsplit.kel <<'KEL'
  > let tie[E, Q](r: {extends Q}, f: () => Unit @ E): {extends Q} = r
  > echoln(show(tie({x = 1}, fn() => ()).x))
  > KEL
  $ diktor rowsplit.kel
  1

レコード型の行とヴァリアント型の行も、別のカインドである。1 個の型パラメータを、両方には使えない:

  $ cat > rowboth.kel <<'KEL'
  > let f[R](x: #A | R, y: {a: Int32 extends R}): Int32 = y.a
  > newtype Both[R: RecordRow] = Both(#A | R, {a: Int32 extends R})
  > let g[R](b: Both[R]): Int32 = b match { case Both(_, r) => r.a }
  > echoln(show(f(#A, {a = 1}) + g(Both(#A, {a = 2}))))
  > KEL
  $ diktor rowboth.kel
  ! rowboth.kel:2:35: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]

型エイリアスを通しても、2 つのカインドを取り違えられない。エイリアスの本体でパラメータを注釈と違う種類の行に
使った宣言(aliasmis、aliasmis2)と、1 個の型パラメータを EffectRow のパラメータと RecordRow のパラメータの両方に
渡した使用(aliasarg)は、型エラーになる:

  $ cat > aliasmis.kel <<'KEL'
  > type W[E: EffectRow] = {a: Int32 extends E}
  > KEL
  $ diktor aliasmis.kel
  ! aliasmis.kel:1:24: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): E
  [1]
  $ cat > aliasmis2.kel <<'KEL'
  > type W[R: RecordRow]: EffectRow = {Print extends R}
  > KEL
  $ diktor aliasmis2.kel
  ! aliasmis2.kel:1:50: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > aliasarg.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > type R[Q: RecordRow] = {x: Int32 extends Q}
  > let f[Q](c: Cb[Q], r: R[Q]): Unit = ()
  > KEL
  $ diktor aliasarg.kel
  ! aliasarg.kel:3:25: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): Q
  [1]

型引数の {} は、パラメータのカインドに従って、空のエフェクト行とも、レコードやヴァリアントの空の行とも読む:

  $ cat > rowempty.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Int32 @ E)
  > type R[Q: RecordRow] = {x: Int32 extends Q}
  > type V[Q: VariantRow] = #A | Q
  > let c: Cb[{}] = Cb(fn() => 1)
  > let r: R[{}] = {x = 1}
  > let v: V[{}] = #A
  > let n: Int32 = c match { case Cb(f) => f() }
  > echoln(show(r.x + n + (v match { case #A => 1 })))
  > KEL
  $ diktor rowempty.kel
  3

データの行のエイリアスは宣言できない(§3.3)。空のレコード型に展開される Type のエイリアスは、パラメータのない形も、
RecordRow のパラメータに {} を渡した形も、レコード型の extends の右に書ける(emptyrow)。
エイリアスの結果を RecordRow と注釈した宣言は、型エラーになる(rowfields):

  $ cat > emptyrow.kel <<'KEL'
  > type E = {}
  > type V[R: RecordRow] = {extends R}
  > type E2 = V[{}]
  > newtype Rec[R: RecordRow] = MkRec({a: Int32 extends R})
  > let g(x: {a: Int32 extends E}): Int32 = x.a
  > let h(x: {b: Int32 extends E2}): Int32 = x.b
  > let k(x: Rec[{}]): Int32 = x match { case MkRec(r) => r.a }
  > echoln(show(g({a = 1}) + h({b = 5}) + k(MkRec({a = 7}))))
  > KEL
  $ diktor --type-check emptyrow.kel
  g : ({a: Int32}) => Int32
  h : ({b: Int32}) => Int32
  k : (Rec[{}]) => Int32
  _ : {}
  $ diktor emptyrow.kel
  13
  $ cat > rowfields.kel <<'KEL'
  > type E: RecordRow = {a: Int32}
  > KEL
  $ diktor rowfields.kel
  ! rowfields.kel:1:1: 型エラー: 型エイリアス E の結果のカインドの注釈に RecordRow は書けません(書けるのは Type、EffectRow です)
  [1]

フィールドを並べたレコード型の行と、ケースを並べたヴァリアント型の行は、RecordRow のパラメータへの型引数に書けない(§3.2)。
newtype のパラメータ(rowargfields)でも、型エイリアスのパラメータ(rowargalias)でも同じである。
ヴァリアント型は、値の型として読まれて拒否される(rowargvariant):

  $ cat > rowargfields.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let f(r: Rec[{y: Int32}]): Int32 = 1
  > KEL
  $ diktor rowargfields.kel
  ! rowargfields.kel:2:14: 型エラー: RecordRow のパラメータへの型引数に、フィールド y を並べた行は書けません(書けるのは、RecordRow の型パラメータ、空の行 {} です)
  [1]
  $ cat > rowargalias.kel <<'KEL'
  > type Ext[R: RecordRow] = {x: Int32 extends R}
  > let f(r: Ext[{y: Int32}]): Int32 = 1
  > KEL
  $ diktor rowargalias.kel
  ! rowargalias.kel:2:14: 型エラー: RecordRow のパラメータへの型引数に、フィールド y を並べた行は書けません(書けるのは、RecordRow の型パラメータ、空の行 {} です)
  [1]
  $ cat > rowargvariant.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({x: Int32 extends R})
  > let f(r: Rec[#A | #B]): Int32 = 1
  > KEL
  $ diktor rowargvariant.kel
  ! rowargvariant.kel:2:10: 型エラー: 型構成子 Rec の第1引数のカインドが一致しません: RecordRow を期待しましたが #A | #B は Type です
  [1]

Type のエイリアスは、展開した結果が空のレコード型でも、エフェクト行の位置には書けない。@ の右(emptyat)、エフェクト行の
extends の右(emptyext)、EffectRow のエイリアスの右辺(emptyrhs)、EffectRow のパラメータへの型引数(emptyarg)の
どれも型エラーになる。値の型の位置には書ける(emptyty):

  $ cat > emptyat.kel <<'KEL'
  > type E = {}
  > let f(x: Int32): Int32 @ E = x
  > KEL
  $ diktor emptyat.kel
  ! emptyat.kel:2:26: 型エラー: エフェクト位置に Type エイリアス E は使えません(: EffectRow を付けてください)
  [1]
  $ cat > emptyext.kel <<'KEL'
  > type E = {}
  > let f(x: Int32): Int32 @ {Print extends E} = x
  > KEL
  $ diktor emptyext.kel
  ! emptyext.kel:2:41: 型エラー: エフェクト位置に Type エイリアス E は使えません(: EffectRow を付けてください)
  [1]
  $ cat > emptyrhs.kel <<'KEL'
  > type E = {}
  > type Bad: EffectRow = E
  > KEL
  $ diktor emptyrhs.kel
  ! emptyrhs.kel:2:23: 型エラー: エフェクト位置に Type エイリアス E は使えません(: EffectRow を付けてください)
  [1]
  $ cat > emptyarg.kel <<'KEL'
  > type E = {}
  > newtype Cb[X: EffectRow] = MkCb(() => Unit @ X)
  > let f(x: Cb[E]): Int32 = 1
  > KEL
  $ diktor emptyarg.kel
  ! emptyarg.kel:3:13: 型エラー: エフェクト位置に Type エイリアス E は使えません(: EffectRow を付けてください)
  [1]
  $ cat > emptyty.kel <<'KEL'
  > type E = {}
  > let f(x: E): Int32 = 1
  > KEL
  $ diktor --type-check emptyty.kel
  f : ({}) => Int32

引数のあるエイリアスに空の行を渡した形 V[{}] も、展開した結果は空のレコード型で、エフェクト行の位置には書けない。
@ の右(appat)、EffectRow のエイリアスの右辺(apprhs)、EffectRow のパラメータへの型引数(apparg)のどれも型エラーになる。
module の中のエイリアスを修飾名で書いた形も同じである(qualat)。
Type のエイリアスの右辺と、レコード型の extends の右には書ける(appok、qualok):

  $ cat > appat.kel <<'KEL'
  > type V[R: RecordRow] = {extends R}
  > let f(x: Int32): Int32 @ V[{}] = x
  > KEL
  $ diktor appat.kel
  ! appat.kel:2:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: {} :: Type
  [1]
  $ cat > apprhs.kel <<'KEL'
  > type V[R: RecordRow] = {extends R}
  > type Bad: EffectRow = V[{}]
  > KEL
  $ diktor apprhs.kel
  ! apprhs.kel:2:23: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: {} :: Type
  [1]
  $ cat > apparg.kel <<'KEL'
  > type V[R: RecordRow] = {extends R}
  > newtype Cb[X: EffectRow] = MkCb(() => Unit @ X)
  > let f(x: Cb[V[{}]]): Int32 = 1
  > KEL
  $ diktor apparg.kel
  ! apparg.kel:3:10: 型エラー: 型構成子 Cb の第1引数のカインドが一致しません: EffectRow を期待しましたが {} は Type です
  [1]
  $ cat > qualat.kel <<'KEL'
  > module M { pub type E = {} }
  > let f(x: Int32): Int32 @ M.E = x
  > KEL
  $ diktor qualat.kel
  ! qualat.kel:2:26: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: {} :: Type
  [1]
  $ cat > appok.kel <<'KEL'
  > type V[R: RecordRow] = {extends R}
  > type A3 = V[{}]
  > let f(x: {a: Int32 extends A3}): Int32 = x.a
  > echoln(show(f({a = 1})))
  > KEL
  $ diktor appok.kel
  1
  $ cat > qualok.kel <<'KEL'
  > module M { pub type E0 = {}
  >   pub type VV[R: RecordRow] = {a: Int32 extends R} }
  > type A = M.VV[{}]
  > let f(x: {extends A}, y: {b: Int32 extends M.E0}): Int32 = x.a + y.b
  > echoln(show(f({a = 2}, {b = 0})))
  > KEL
  $ diktor qualok.kel
  2

逆に、空の EffectRow のエイリアスは、エフェクト行の位置には書けるが(effempty)、Type のエイリアスの右辺(effrhs)と
RecordRow のパラメータへの型引数(effarg)には書けない。ヴァリアント型の要素に書けないことは、上の varempty で確かめた。
レコード型の extends の右でも同じである(effext):

  $ cat > effempty.kel <<'KEL'
  > type O: EffectRow = {}
  > type O2: EffectRow = O
  > newtype Cb[X: EffectRow] = MkCb(() => Int32 @ X)
  > let f(c: Cb[O]): Int32 @ O2 = c match { case MkCb(g) => g() }
  > echoln(show(f(MkCb(fn() => 3))))
  > KEL
  $ diktor effempty.kel
  3
  $ cat > effrhs.kel <<'KEL'
  > type O: EffectRow = {}
  > type E = O
  > KEL
  $ diktor effrhs.kel
  ! effrhs.kel:2:10: 型エラー: Type エイリアス E の本体のカインドが Type ではありません: {} :: EffectRow(エフェクト行に名前を付けるには : EffectRow を付けてください)
  [1]
  $ cat > effarg.kel <<'KEL'
  > type O: EffectRow = {}
  > newtype Rec[R: RecordRow] = MkRec({a: Int32 extends R})
  > let f(x: Rec[O]): Int32 = 1
  > KEL
  $ diktor effarg.kel
  ! effarg.kel:3:14: 型エラー: レコードの行の位置に、エフェクト行は書けません
  [1]
  $ cat > effext.kel <<'KEL'
  > type O: EffectRow = {}
  > let f(x: {a: Int32 extends O}): Int32 = x.a
  > KEL
  $ diktor effext.kel
  ! effext.kel:2:10: 型エラー: extends の右に EffectRow の型エイリアスは書けません
  [1]

module の中の空の EffectRow のエイリアスを修飾名で書いた形も、RecordRow のパラメータへの型引数には書けない:

  $ cat > qualarg.kel <<'KEL'
  > module M { pub type W0: EffectRow = {} }
  > newtype Rec[R: RecordRow] = MkRec({a: Int32 extends R})
  > let f(x: Rec[M.W0]): Int32 = 1
  > KEL
  $ diktor qualarg.kel
  ! qualarg.kel:3:10: 型エラー: 型構成子 Rec の第1引数のカインドが一致しません: RecordRow を期待しましたが {} は EffectRow です
  [1]

module の中の型が、トップレベルの EffectRow のエイリアスと同じ名前を持つときは、module の中の型を指す:

  $ cat > modname.kel <<'KEL'
  > type O: EffectRow = {Print}
  > module M {
  >   pub type O = {b: Int32}
  >   pub let f(x: {a: Int32 extends O}): Int32 = x.a + x.b
  > }
  > module N {
  >   pub type O = #B | #C
  >   pub let f(x: #A | O): Int32 = x match { case #A => 1 case #B => 2 case #C => 3 }
  > }
  > echoln(show(M.f({a = 1, b = 2}) + N.f(#B)))
  > KEL
  $ diktor modname.kel
  5

型引数に行変数を渡すエイリアスでも同じである(§15.1)。レコード型の extends の右とヴァリアント型の末尾では、module の中の
Type のエイリアス V と U が、同じ名前のトップレベルの EffectRow のエイリアスを隠す(modrowarg)。
module の宣言は、エイリアスでなくても、同じ名前のトップレベルのエイリアスを隠す。
隠したのが newtype であれば、行の位置で型エラーになる(modrownew)。
エイリアスの右辺でも、module の中の宣言を指す。modrowrhs は、RecordRow のパラメータを持つエイリアス RA のある M の RB を通し、
newtype の RA を持つ M2 の RB を報告する:

  $ cat > modrowarg.kel <<'KEL'
  > type V[E: EffectRow]: EffectRow = E
  > type U[E: EffectRow]: EffectRow = E
  > module M {
  >   type V[R: RecordRow] = {a: Int32 extends R}
  >   type U[Q: VariantRow] = #B | Q
  >   pub let f[R](x: {b: Int32 extends V[R]}): Int32 = x.a
  >   pub let g[Q](x: #A | U[Q]): Int32 = 2
  > }
  > echoln(show(M.f({a = 1, b = 0}) + M.g(#B)))
  > KEL
  $ diktor --type-check modrowarg.kel
  M.f : ({b: Int32, a: Int32 extends R1}) => Int32 @ {}
  M.g : (#A | #B | R1) => Int32 @ {}
  _ : {}
  $ diktor modrowarg.kel
  3
  $ cat > modrownew.kel <<'KEL'
  > type V[E: EffectRow]: EffectRow = E
  > newtype Rec[R: RecordRow] = MkRec({a: Int32 extends R})
  > module M {
  >   newtype V[A] = MkV(A)
  >   pub let f(x: Rec[V[Int32]]): Int32 = 1
  > }
  > KEL
  $ diktor modrownew.kel
  ! modrownew.kel:5:16: 型エラー: 型構成子 Rec の第1引数のカインドが一致しません: RecordRow を期待しましたが M.V[Int32] は Type です
  [1]
  $ cat > modrowrhs.kel <<'KEL'
  > type RA[R: RecordRow] = {extends R}
  > module M {
  >   type RA[R: RecordRow] = {extends R}
  >   type RB[R: RecordRow] = RA[R]
  > }
  > module M2 {
  >   newtype RA[A] = MkRA(A)
  >   type RB[R: RecordRow] = RA[R]
  > }
  > KEL
  $ diktor modrowrhs.kel
  ! modrowrhs.kel:8:27: 型エラー: 型構成子 RA の第1引数のカインドが一致しません: Type を期待しましたが ς1 は RecordRow です
  [1]

ヴァリアントのラベルの引数は 1 回だけ書ける。() も引数であり、#V(()) は #V(u) と同じ値である。
2 回目の括弧は、ヴァリアントの値の呼び出しになる:

  $ cat > twice1.kel <<'KEL'
  > let x = #V(())(42)
  > KEL
  $ diktor twice1.kel
  ! twice1.kel:1:9: 型エラー: 型が一致しません: #V | _R1 と _A => _B @ {Console, Blocking}
  [1]
  $ cat > twice2.kel <<'KEL'
  > let x = #V()(42)
  > KEL
  $ diktor twice2.kel
  ! twice2.kel:1:9: 型エラー: 型が一致しません: #V | _R1 と _A => _B @ {Console, Blocking}
  [1]
  $ cat > twice3.kel <<'KEL'
  > let u = ()
  > let x = #V(u)(42)
  > KEL
  $ diktor twice3.kel
  ! twice3.kel:2:9: 型エラー: 型が一致しません: #V | _R1 と _A => _B @ {Console, Blocking}
  [1]
  $ cat > once.kel <<'KEL'
  > let a: #V(Int32) = #V(42)
  > let b: #V(Int32) = (#V)(42)
  > let c: #V(Int32) = { #V }(42)
  > let e: #V = #V(())
  > echoln(show(a == b && b == c && e == #V))
  > KEL
  $ diktor once.kel
  true

module の外から見えないエイリアスを書いたときは、位置の規則より先に、見えないことを報告する:

  $ cat > rowhidden.kel <<'KEL'
  > module M {
  >   type O: EffectRow = {Print}
  >   pub type V = Int32
  > }
  > type X = #A | M.O
  > KEL
  $ diktor rowhidden.kel
  ! rowhidden.kel:5:15: 型エラー: 型 M.O は module M の外からは参照できません(pub を付けてください)
  [1]

レコード型の extends の右には、行のほかに、レコード型を書ける(§7.1)。右のレコード型のフィールドと
末尾の行が、書いたフィールドの後ろに続く。Type のエイリアスは、展開した結果がレコード型であれば書ける。
タプル型もレコード型である:

  $ cat > extrec.kel <<'KEL'
  > type P = {b: Int32}
  > type Id[A] = A
  > type F[A] = {b: A}
  > let f1(r: {a: Int32 extends {b: Int32}}): Int32 = r.a + r.b
  > let f2(r: {a: Int32 extends P}): Int32 = r.a + r.b
  > let f3(r: {a: Int32 extends Id[{b: Int32}]}): Int32 = r.a + r.b
  > let f4(r: {a: Int32 extends F[Int32]}): Int32 = r.a + r.b
  > let f5[R](r: {a: Int32 extends {b: Int32 extends R}}): Int32 = r.a + r.b
  > let f6(r: {extends P}): Int32 = r.b
  > let f7(r: {a: Int32 extends {a: String}}): String = (r \ a).a
  > let f8(r: {a: Int32 extends (Int32, Int32)}): Int32 = r.a + r._0 + r._1
  > let f9(r: {a: Int32 extends ()}): Int32 = r.a
  > let same(r: {a: Int32 extends P}): {b: Int32, a: Int32} = r
  > let v = {a = 1, b = 2}
  > echoln(show(f1(v) + f2(v) + f3(v) + f4(v) + f6({b = 2}) + same(v).b))
  > echoln(show(f5({a = 1, b = 2, c = 3})))
  > echoln(f7({a = 1 extends {a = "s"}}))
  > echoln(show(f8({a = 1 extends (2, 3)}) + f9({a = 4})))
  > KEL
  $ diktor extrec.kel
  16
  3
  s
  10

レコード型でない Type の型は、extends の右に書けない:

  $ cat > extint.kel <<'KEL'
  > let f(r: {a: Int32 extends Int32}): Int32 = r.a
  > KEL
  $ diktor extint.kel
  ! extint.kel:1:10: 型エラー: extends の右は行かレコード型でなければなりません
  [1]
  $ cat > extnew.kel <<'KEL'
  > newtype N = MkN({b: Int32})
  > let f(r: {a: Int32 extends N}): Int32 = r.a
  > KEL
  $ diktor extnew.kel
  ! extnew.kel:2:10: 型エラー: extends の右は行かレコード型でなければなりません
  [1]
  $ cat > extvar.kel <<'KEL'
  > type Id[A] = A
  > let f[B](r: {a: Int32 extends Id[B]}): Int32 = r.a
  > KEL
  $ diktor extvar.kel
  ! extvar.kel:2:13: 型エラー: extends の右は行かレコード型でなければなりません
  [1]
  $ cat > extparam.kel <<'KEL'
  > let f[B](x: B, r: {a: Int32 extends B}): Int32 = r.a
  > KEL
  $ diktor extparam.kel
  ! extparam.kel:1:19: 型エラー: 型パラメータ B のカインドは Type なので、レコードの行の位置には書けません(レコードの行のパラメータは、束縛子に B: RecordRow と書いてください)
  [1]

ヴァリアント型の末尾と、RecordRow のパラメータへの型引数には、フィールドを並べたレコード型に展開されるエイリアスを書けない:

  $ cat > vartail.kel <<'KEL'
  > type P = {b: Int32}
  > let f(v: #A | P): Int32 = 1
  > KEL
  $ diktor vartail.kel
  ! vartail.kel:2:10: 型エラー: ヴァリアント型の要素になれない型です: {b: Int32}
  [1]
  $ cat > rowargrec.kel <<'KEL'
  > newtype Rec[R: RecordRow] = MkRec({extends R})
  > type P = {b: Int32}
  > let f(r: Rec[P]): Int32 = 1
  > KEL
  $ diktor rowargrec.kel
  ! rowargrec.kel:3:10: 型エラー: 型構成子 Rec の第1引数のカインドが一致しません: RecordRow を期待しましたが {b: Int32} は Type です
  [1]

1 個の型パラメータを、レコード型の行とヴァリアント型の行の両方に使う宣言は、どの種類の宣言でも型エラーになる。
関数(bothfn)、レコードの行をヴァリアントの行へ移す関数(trans)と逆向き(transrev)、クラスのメソッド(bothmethod)、
extern(bothextern)、型エイリアス(bothalias)、newtype(bothnew):

  $ cat > bothfn.kel <<'KEL'
  > let h[O](x: {a: Int32 extends O}, y: #A | O): Int32 = x.a
  > KEL
  $ diktor --type-check bothfn.kel
  ! bothfn.kel:1:38: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): O
  [1]
  $ cat > trans.kel <<'KEL'
  > let trans[R](r: {extends R}): #OK | R = #OK
  > let u = trans({x = 42})
  > let y = u match { case #OK => 42 }
  > KEL
  $ diktor --type-check trans.kel
  ! trans.kel:1:31: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > transrev.kel <<'KEL'
  > let rest[R](r: {extends R}, v: #OK | R): {extends R} = r
  > KEL
  $ diktor --type-check transrev.kel
  ! transrev.kel:1:32: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothmethod.kel <<'KEL'
  > type class C[A] { val m[R]: (A, {extends R}) => #K | R }
  > KEL
  $ diktor --type-check bothmethod.kel
  ! bothmethod.kel:1:49: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothextern.kel <<'KEL'
  > extern "prim" let foo[R](x: {extends R}, y: #A | R): Int32
  > KEL
  $ diktor --type-check bothextern.kel
  ! bothextern.kel:1:45: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothalias.kel <<'KEL'
  > type B[R: RecordRow] = ({a: Int32 extends R}, #A | R)
  > KEL
  $ diktor --type-check bothalias.kel
  ! bothalias.kel:1:47: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothnew.kel <<'KEL'
  > newtype Both[R: VariantRow] = Both(#A | R, {a: Int32 extends R})
  > KEL
  $ diktor --type-check bothnew.kel
  ! bothnew.kel:1:44: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]

本体で使わないパラメータも、書いた語のカインドを持つ。RecordRow のパラメータを持つ Ph は、ヴァリアントの行と組にできない(bothphantom)。
行を直接書かず、型引数だけで両方に使う形も同じである(bothargs):

  $ cat > bothphantom.kel <<'KEL'
  > newtype Ph[R: RecordRow] = MkPh
  > let pr[R](p: Ph[R], r: {extends R}): Int32 = 1
  > let pv[R](p: Ph[R], v: #A | R): Int32 = 1
  > KEL
  $ diktor --type-check bothphantom.kel
  pr : (Ph[R1], {extends R1}) => Int32
  ! bothphantom.kel:3:24: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothargs.kel <<'KEL'
  > newtype Ph[R: RecordRow] = MkPh
  > newtype Pv[R: VariantRow] = MkPv
  > let conv[R](p: Ph[R]): Pv[R] = MkPv
  > KEL
  $ diktor --type-check bothargs.kel
  ! bothargs.kel:3:27: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]

本体の中の注釈で、外側の型パラメータを両方の行に使う形も型エラーになる。関数の本体の let(bothlet)と fn(bothlam)、
インスタンスのメソッドの本体(bothinst):

  $ cat > bothlet.kel <<'KEL'
  > let f[R](r: Int32) = {
  >   let g(x: #A | R): Int32 = 1
  >   let h(x: {extends R}): Int32 = 1
  >   2
  > }
  > KEL
  $ diktor --type-check bothlet.kel
  ! bothlet.kel:3:12: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothlam.kel <<'KEL'
  > let f[R](r: {extends R}) = {
  >   let g = fn(x: #A | R) => 1
  >   2
  > }
  > KEL
  $ diktor --type-check bothlam.kel
  ! bothlam.kel:2:17: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]
  $ cat > bothinst.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({a: Int32 extends R})
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance [R] Sz[Rec[_]] {
  >   let sz(x) = {
  >     let y: Rec[R] = x
  >     let g(v: #A | R): Int32 = 1
  >     1
  >   }
  > }
  > KEL
  $ diktor --type-check bothinst.kel
  ! bothinst.kel:6:14: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  [1]

型パラメータを 2 個に分ければ、どの形も型検査に通る(splitall)。
trans を分けた形では、渡したレコードのフィールドは、結果のヴァリアント型に現れない。#OK だけの match に警告は出ず、
関数をフィールドに持つレコードを渡しても、match で行が閉じた結果を == で比べられる(splittrans):

  $ cat > splitall.kel <<'KEL'
  > let h[O, Q](x: {a: Int32 extends O}, y: #A | Q): Int32 = x.a
  > let rest[R, Q](r: {extends R}, v: #OK | Q): {extends R} = r
  > type class C[A] { val m[R, Q]: (A, {extends R}) => #K | Q }
  > type instance C[Int32] { let m(n, r) = #K }
  > extern "prim" let foo[R, Q](x: {extends R}, y: #A | Q): Int32
  > type B[R: RecordRow, Q: VariantRow] = ({a: Int32 extends R}, #A | Q)
  > newtype Both[R: RecordRow, Q: VariantRow] = Both(#A | Q, {a: Int32 extends R})
  > newtype Ph[R: RecordRow] = MkPh
  > newtype Pv[Q: VariantRow] = MkPv
  > let pr[R](p: Ph[R], r: {extends R}): Int32 = 1
  > let pv[Q](p: Pv[Q], v: #A | Q): Int32 = 1
  > let conv[R, Q](p: Ph[R]): Pv[Q] = MkPv
  > let b(x: B[{}, {}]): Int32 = x._0.a
  > let body[R, Q](r: Int32) = {
  >   let g(x: #A | Q): Int32 = 1
  >   let k(x: {extends R}): Int32 = 2
  >   g(#A) + r
  > }
  > echoln(show(h({a = 1, z = 0}, #B) + b(({a = 10}, #A)) + body(100)))
  > KEL
  $ diktor --type-check splitall.kel
  h : ({a: Int32 extends R1}, #A | R2) => Int32
  rest : ({extends R1}, #OK | R2) => {extends R1}
  foo : ({extends R1}, #A | R2) => Int32
  pr : (Ph[R1], {extends R1}) => Int32
  pv : (Pv[R1], #A | R1) => Int32
  conv : (Ph[R1]) => Pv[R2]
  b : (({a: Int32}, #A)) => Int32
  body : (Int32) => Int32
  _ : {}
  $ cat > splittrans.kel <<'KEL'
  > let trans[R, Q](r: {extends R}): #OK | Q = #OK
  > let u = trans({x = 42})
  > let y = u match { case #OK => 42 }
  > let w = trans({f = fn(n: Int32) => n})
  > let z = w match { case #OK => 1 }
  > echoln(show(y + z) + show(w == w))
  > KEL
  $ diktor --type-check splittrans.kel
  trans : ({extends R1}) => #OK | R2
  u : #OK | _R1
  y : Int32
  w : #OK | _R1
  z : Int32
  _ : {}
  $ diktor splittrans.kel
  43true

空のレコード型に展開される Type のエイリアスは、ヴァリアント型の末尾には書けない(§3.3)。行を閉じるときは、末尾に何も書かない(varianttail)。
VariantRow のパラメータへの型引数に、エフェクト行(vararg_eff)、行でない型(vararg_type)、レコード型の行(vararg_rec)は書けない:

  $ cat > varianttail.kel <<'KEL'
  > type E = {}
  > let ok(x: #A): Int32 = 1
  > let f(x: #A | E): Int32 = 1
  > KEL
  $ diktor varianttail.kel
  ! varianttail.kel:3:10: 型エラー: ヴァリアント型の要素になれない型です: {}
  [1]
  $ cat > vararg_eff.kel <<'KEL'
  > type O: EffectRow = {}
  > newtype V[Q: VariantRow] = MkV(#A | Q)
  > let f(x: V[O]): Int32 = 1
  > KEL
  $ diktor vararg_eff.kel
  ! vararg_eff.kel:3:12: 型エラー: ヴァリアントの行の位置に、エフェクト行は書けません
  [1]
  $ cat > vararg_type.kel <<'KEL'
  > newtype V[Q: VariantRow] = MkV(#A | Q)
  > let f(x: V[Int32]): Int32 = 1
  > KEL
  $ diktor vararg_type.kel
  ! vararg_type.kel:2:10: 型エラー: 型構成子 V の第1引数のカインドが一致しません: VariantRow を期待しましたが Int32 は Type です
  [1]
  $ cat > vararg_rec.kel <<'KEL'
  > newtype V[Q: VariantRow] = MkV(#A | Q)
  > let f(x: V[{a: Int32}]): Int32 = 1
  > KEL
  $ diktor vararg_rec.kel
  ! vararg_rec.kel:2:12: 型エラー: VariantRow のパラメータへの型引数に、フィールド a を並べた行は書けません(書けるのは、VariantRow の型パラメータ、空の行 {} です)
  [1]

RecordRow のパラメータへの型引数でも、module の中の Type のエイリアス V が、同じ名前のトップレベルの EffectRow のエイリアスを隠す。
診断は、エフェクト行ではなく、module の中の V を展開した型を報告する(modrowargty):

  $ cat > modrowargty.kel <<'KEL'
  > type V[E: EffectRow]: EffectRow = E
  > newtype Rec[R: RecordRow] = MkRec({a: Int32 extends R})
  > module M {
  >   type V[R: RecordRow] = {b: Int32 extends R}
  >   pub let f[R](x: Rec[V[R]]): Int32 = 1
  > }
  > KEL
  $ diktor modrowargty.kel
  ! modrowargty.kel:5:19: 型エラー: 型構成子 Rec の第1引数のカインドが一致しません: RecordRow を期待しましたが {b: Int32 extends ς1} は Type です
  [1]
