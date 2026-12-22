`[_]` を書かない型パラメータに型引数を付けた形の検査のテストである(LangSpec §3.2)。
型パラメータが型構成子であることは、束縛子に `F[_]` や `F[_, _]` と書いて表す。
`[_]` を書かない型パラメータは型構成子ではない。型引数を付けた形 `F[A]` は、どの宣言でも型エラーである。
本体やほかの宣言での使い方が、型パラメータを型構成子に決めることはない。
`F[_]` と書いたパラメータの引数と結果のカインドは Type なので、行やリージョンは引数にも結果にもならない。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

`[_]` を書いた型パラメータには、書いた個数の型引数を付けられる。
関数、newtype、インスタンスの型パラメータ、クラスパラメータのどれでも同じである:

  $ cat > hkok.kel <<'KEL'
  > newtype Pair[A, B] = MkPair(A, B)
  > let f[F[_], A](x: F[A]): F[A] = x
  > let g[G[_, _], A, B](x: G[A, B]): G[A, B] = x
  > newtype H[F[_]] = MkH(F[Int32])
  > type instance [F[_]] Show[H[_]] { let show(x) = "h" }
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type instance Fu[Option[_]] { let mp(x, f) = x match { case Some(a) => Some(f(a)) case None => None } }
  > echoln(show(f(Some(1))))
  > echoln(show(g(MkPair(2, "b")) match { case MkPair(n, _) => n }))
  > echoln(show(MkH(Some(3))))
  > echoln(show(mp(Some(4), fn(n) => n + 1)))
  > KEL
  $ diktor hkok.kel
  Some(1)
  2
  h
  Some(5)

`[_]` を書かない型パラメータに型引数を付けた形は、宣言の種類ごとに拒否する。診断は、型引数を付けた型パラメータを指す。

newtype のフィールド:

  $ cat > ntfield.kel <<'KEL'
  > newtype N[F, A] = MkN(F[A])
  > KEL
  $ diktor --type-check ntfield.kel
  ! ntfield.kel:1:23: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

型エイリアスの本体:

  $ cat > alias.kel <<'KEL'
  > type T[F, A] = (F[A], Int32)
  > KEL
  $ diktor --type-check alias.kel
  ! alias.kel:1:17: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

関数のシグネチャ:

  $ cat > fnsig.kel <<'KEL'
  > let f[F, A](x: F[A]): F[A] = x
  > KEL
  $ diktor --type-check fnsig.kel
  ! fnsig.kel:1:16: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

診断の `_` の個数は、書いた型引数の個数である:

  $ cat > fnsig2.kel <<'KEL'
  > let f[F, A, B](x: F[A, B]): Int32 = 0
  > KEL
  $ diktor --type-check fnsig2.kel
  ! fnsig2.kel:1:19: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_, _] と書いてください)
  [1]

関数の本体の中の型注釈:

  $ cat > fnbody.kel <<'KEL'
  > let f[F](x: Int32): Int32 = { let y: F[Int32] = x; 0 }
  > KEL
  $ diktor --type-check fnbody.kel
  ! fnbody.kel:1:38: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

ローカル関数。エラーの前の行は出力する:

  $ cat > local.kel <<'KEL'
  > let y = 1
  > let g(u: Int32): Int32 = {
  >   let f[F](x: F[Int32]): Int32 = 0
  >   1
  > }
  > KEL
  $ diktor --type-check local.kel
  y : Int32
  ! local.kel:3:15: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

型クラスのメソッドの型パラメータ:

  $ cat > method.kel <<'KEL'
  > type class C[T] {
  >   val m[F]: (T, F[Int32]) => Int32
  > }
  > KEL
  $ diktor --type-check method.kel
  ! method.kel:2:17: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

クラスパラメータ:

  $ cat > classparam.kel <<'KEL'
  > type class C[F] { val m[A]: (F[A]) => Int32 }
  > KEL
  $ diktor --type-check classparam.kel
  ! classparam.kel:1:30: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

インスタンスのメソッドの型パラメータ:

  $ cat > instmethod.kel <<'KEL'
  > type class C[T] {
  >   val m[X]: (T, X) => Int32
  > }
  > type instance C[Int32] { let m[F](a, b: F[Int32]) = 0 }
  > KEL
  $ diktor --type-check instmethod.kel
  ! instmethod.kel:4:41: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

インスタンスの型パラメータを、メソッドの本体の中の型注釈で使う形:

  $ cat > instbody.kel <<'KEL'
  > newtype P[A] = MkP(A)
  > type instance [F] Show[P[_]] { let show(x) = { let y: F[Int32] = x; "p" } }
  > KEL
  $ diktor --type-check instbody.kel
  ! instbody.kel:2:55: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

extern の型パラメータ:

  $ cat > extern.kel <<'KEL'
  > extern "prim" let foo[F](x: F[Int32]): Int32
  > KEL
  $ diktor --type-check extern.kel
  ! extern.kel:1:29: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

module の中の宣言:

  $ cat > module.kel <<'KEL'
  > module M {
  >   pub newtype N[F] = MkN(F[Int32])
  > }
  > KEL
  $ diktor --type-check module.kel
  ! module.kel:2:26: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

インスタンスの型パラメータは、対象の型構成子の、対応する位置のパラメータと同じ形に書く(§12.2)。
`F[_]` のパラメータに `[_]` を書かない形も、Type のパラメータに `[_]` を書いた形も拒否する:

  $ cat > instnoarity.kel <<'KEL'
  > newtype H[F[_]] = MkH(F[Int32])
  > type instance [F] Show[H[_]] { let show(x) = "h" }
  > KEL
  $ diktor --type-check instnoarity.kel
  ! instnoarity.kel:2:1: 型エラー: インスタンスの型パラメータ F のカインドが対象の型 H の引数と一致しません
  [1]
  $ cat > instarity.kel <<'KEL'
  > newtype P[A] = MkP(A)
  > type instance [F[_]] Show[P[_]] { let show(x) = "p" }
  > KEL
  $ diktor --type-check instarity.kel
  ! instarity.kel:2:1: 型エラー: インスタンスの型パラメータ F のカインドが対象の型 P の引数と一致しません
  [1]

`_` の個数が、対応するパラメータと違う形も拒否する。個数が合えば受理する:

  $ cat > instfew.kel <<'KEL'
  > newtype W[F[_, _]] = W(F[Int32, Int32])
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance [G[_]] Sz[W[_]] { let sz(c) = 1 }
  > KEL
  $ diktor --type-check instfew.kel
  ! instfew.kel:3:1: 型エラー: インスタンスの型パラメータ G のカインドが対象の型 W の引数と一致しません
  [1]
  $ cat > instmany.kel <<'KEL'
  > newtype W[F[_]] = W(F[Int32])
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance [G[_, _]] Sz[W[_]] { let sz(c) = 1 }
  > KEL
  $ diktor --type-check instmany.kel
  ! instmany.kel:3:1: 型エラー: インスタンスの型パラメータ G のカインドが対象の型 W の引数と一致しません
  [1]
  $ cat > insttwook.kel <<'KEL'
  > newtype Pr[A, B] = Pr(A, B)
  > newtype W[F[_, _]] = W(F[Int32, Int32])
  > type class Sz[A] { val sz: (A) => Int32 }
  > type instance [G[_, _]] Sz[W[_]] { let sz(c) = 2 }
  > echoln(show(sz(W(Pr(1, 2)))))
  > KEL
  $ diktor insttwook.kel
  2

`[_]` を書いた型パラメータに、書いた個数と違う個数の型引数を付けた形と、型引数を付けない形は、別の診断で拒否する:

  $ cat > arity.kel <<'KEL'
  > let f[F[_]](x: F[Int32, Int32]): Int32 = 0
  > KEL
  $ diktor --type-check arity.kel
  ! arity.kel:1:16: 型エラー: 型構成子ではない型に型引数が適用されています
  [1]
  $ cat > bare.kel <<'KEL'
  > let f[F[_]](x: F): Int32 = 0
  > KEL
  $ diktor --type-check bare.kel
  ! bare.kel:1:16: 型エラー: 型注釈のカインドが Type ではありません: ς1 :: [_] Type
  [1]

使い方は、型パラメータを型構成子に決めない。

`F[_]` のパラメータへの型引数に書いても、`[_]` を書かない型パラメータは型構成子にならない。
宣言の順を替えても、同じ宣言の同じ型引数を報告する:

  $ cat > passnt.kel <<'KEL'
  > newtype B[F[_], G] = MkB(F[G])
  > newtype C[X] = MkC(B[X, X])
  > KEL
  $ diktor --type-check passnt.kel
  ! passnt.kel:2:20: 型エラー: 型構成子 B の第1引数のカインドが一致しません: [_] Type を期待しましたが A は Type です
  [1]
  $ cat > passntrev.kel <<'KEL'
  > newtype C[X] = MkC(B[X, X])
  > newtype B[F[_], G] = MkB(F[G])
  > KEL
  $ diktor --type-check passntrev.kel
  ! passntrev.kel:1:20: 型エラー: 型構成子 B の第1引数のカインドが一致しません: [_] Type を期待しましたが A は Type です
  [1]

関数の型パラメータでも同じである。`[_]` を書けば受理する。
`G[_, _]` のパラメータに型引数を 1 個だけ付けた形 `G[A]` も、`F[_]` のパラメータに渡せる:

  $ cat > passfn.kel <<'KEL'
  > newtype B[F[_], G] = MkB(F[G])
  > let f[X](b: B[X, Int32]): Int32 = 0
  > KEL
  $ diktor --type-check passfn.kel
  ! passfn.kel:2:13: 型エラー: 型構成子 B の第1引数のカインドが一致しません: [_] Type を期待しましたが ς1 は型構成子になりません(束縛子に [_] を書いていない型パラメータです)
  [1]
  $ cat > passfnok.kel <<'KEL'
  > newtype B[F[_], G] = MkB(F[G])
  > newtype Pair[A, B] = MkPair(A, B)
  > let f[X[_]](b: B[X, Int32]): Int32 = 1
  > let g[G[_, _], A](b: B[G[A], Int32]): Int32 = 2
  > echoln(show(f(MkB(Some(1)))))
  > echoln(show(g(MkB(MkPair("a", 1)))))
  > KEL
  $ diktor passfnok.kel
  1
  2

型引数を付けない型構成子の名前は、型引数に書けない:

  $ cat > passname.kel <<'KEL'
  > newtype H[F[_]] = MkH(F[Int32])
  > let g(x: H[Option]): Int32 = 0
  > KEL
  $ diktor --type-check passname.kel
  ! passname.kel:2:12: 型エラー: 型構成子 Option には型引数が必要です
  [1]

`Option[_]` の形は、インスタンスの対象にだけ書ける(§3.2)。型注釈にも、`F[_]` のパラメータへの型引数にも書けない:

  $ cat > holeannot.kel <<'KEL'
  > let f(x: Option[_]): Int32 = 1
  > KEL
  $ diktor --type-check holeannot.kel
  ! holeannot.kel:1:10: 型エラー: _ はこの位置では使えません(インスタンスの対象の型の List[_] 専用)
  [1]
  $ cat > holearg.kel <<'KEL'
  > newtype App[F[_]] = App(F[Int32])
  > let f(x: App[Option[_]]): Int32 = 1
  > KEL
  $ diktor --type-check holearg.kel
  ! holearg.kel:2:14: 型エラー: _ はこの位置では使えません(インスタンスの対象の型の List[_] 専用)
  [1]

型パラメータを自分自身に適用する形は、カインドが有限に決まらない。
`[_]` を書かなければ、型引数を付けた形として拒否する。`[_]` を書けば、引数のカインドが Type でないので拒否する。

  $ cat > self.kel <<'KEL'
  > newtype N[X] = MkN(X[X])
  > KEL
  $ diktor --type-check self.kel
  ! self.kel:1:20: 型エラー: 型パラメータ X に型引数は付けられません(型構成子のパラメータは、束縛子に X[_] と書いてください)
  [1]
  $ cat > selffn.kel <<'KEL'
  > let f[X](x: X[X]): Int32 = 0
  > KEL
  $ diktor --type-check selffn.kel
  ! selffn.kel:1:13: 型エラー: 型パラメータ X に型引数は付けられません(型構成子のパラメータは、束縛子に X[_] と書いてください)
  [1]
  $ cat > selfhk.kel <<'KEL'
  > newtype H[F[_]] = MkH(F[F])
  > KEL
  $ diktor --type-check selfhk.kel
  ! selfhk.kel:1:23: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが F は [_] Type です
  [1]

2 つの型パラメータを互いに適用する形と、宣言が自分自身を参照する形。診断は、最初の適用を指す:

  $ cat > mutual.kel <<'KEL'
  > newtype M[F, G] = MkM(F[G], G[F])
  > KEL
  $ diktor --type-check mutual.kel
  ! mutual.kel:1:23: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]
  $ cat > selfref.kel <<'KEL'
  > newtype Q[F, G] = MkQ(Q[F[G], G])
  > KEL
  $ diktor --type-check selfref.kel
  ! selfref.kel:1:25: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

入れ子の適用も、`[_]` を書かなければ拒否する。`[_]` を書いても、型構成子を型引数にする形は拒否する。
内側の適用のカインドが Type であれば、入れ子の適用は受理する(nestedok):

  $ cat > nested.kel <<'KEL'
  > newtype N[X, Y] = MkN(X[Y[X]])
  > KEL
  $ diktor --type-check nested.kel
  ! nested.kel:1:23: 型エラー: 型パラメータ X に型引数は付けられません(型構成子のパラメータは、束縛子に X[_] と書いてください)
  [1]
  $ cat > nestedhk.kel <<'KEL'
  > newtype N[X[_], Y[_]] = MkN(X[Y[X]])
  > KEL
  $ diktor --type-check nestedhk.kel
  ! nestedhk.kel:1:31: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが F は [_] Type です
  [1]
  $ cat > nestedok.kel <<'KEL'
  > newtype N[X[_], Y[_]] = MkN(X[Y[Int32]])
  > let f[F[_], G[_], A](x: F[G[A]]): F[G[A]] = x
  > echoln(show(MkN(Some(Some(1))) match { case MkN(o) => f(o) }))
  > KEL
  $ diktor nestedok.kel
  Some(Some(1))

`F[_]` と書いたパラメータの引数のカインドは Type である。エフェクト行、データの行、リージョンのパラメータは、型引数に書けない:

  $ cat > argeff.kel <<'KEL'
  > let f[F[_], E: EffectRow](p: F[E], g: () => Unit @ E): Unit = ()
  > KEL
  $ diktor --type-check argeff.kel
  ! argeff.kel:1:30: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが ς1 は EffectRow です
  [1]
  $ cat > argrow.kel <<'KEL'
  > let f[F[_], R: RecordRow](x: F[R], y: {a: Int32 extends R}): Unit = ()
  > KEL
  $ diktor --type-check argrow.kel
  ! argrow.kel:1:30: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが ς1 は RecordRow です
  [1]
  $ cat > argregion.kel <<'KEL'
  > let f[F[_], h: Region](x: F[h], r: Ref[h, Int32]): Unit = ()
  > KEL
  $ diktor --type-check argregion.kel
  ! argregion.kel:1:27: 型エラー: 型引数のカインドが一致しません: Type を期待しましたが ς1 は Region です
  [1]

カインドの注釈を書かない型パラメータは、`F[E]` の位置で Type に決まる。同じパラメータを行やリージョンの位置に書くと、そこで拒否する:

  $ cat > argeff2.kel <<'KEL'
  > let f[F[_], E](p: F[E], g: () => Unit @ E): Unit = ()
  > KEL
  $ diktor --type-check argeff2.kel
  ! argeff2.kel:1:41: 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  [1]
  $ cat > argregion2.kel <<'KEL'
  > let f[F[_], h](x: F[h], r: Ref[h, Int32]): Unit = ()
  > KEL
  $ diktor --type-check argregion2.kel
  ! argregion2.kel:1:28: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1 は Type です
  [1]

`F[A]` のカインドは Type である。エフェクト行の位置、リージョンの位置、レコード型の `extends` の右には書けない:

  $ cat > reseff.kel <<'KEL'
  > let f[F[_]](g: () => Unit @ F[Int32]): Unit = ()
  > KEL
  $ diktor --type-check reseff.kel
  ! reseff.kel:1:29: 型エラー: エフェクト位置の型のカインドが EffectRow ではありません: ς1[Int32] :: Type
  [1]
  $ cat > resregion.kel <<'KEL'
  > let f[F[_]](r: Ref[F[Int32], Int32]): Unit = ()
  > KEL
  $ diktor --type-check resregion.kel
  ! resregion.kel:1:16: 型エラー: 型構成子 Ref の第1引数のカインドが一致しません: Region を期待しましたが ς1[Int32] は Type です
  [1]
  $ cat > resrow.kel <<'KEL'
  > let f[F[_]](x: {a: Int32 extends F[Int32]}): Unit = ()
  > KEL
  $ diktor --type-check resrow.kel
  ! resrow.kel:1:16: 型エラー: extends の右は行かレコード型でなければなりません
  [1]

行やリージョンを取る型構成子は、`F[_]` の型パラメータに当てはまらない。値を渡す位置で拒否する:

  $ cat > ctoreff.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > let f[F[_]](x: F[Int32]): Int32 = 0
  > let g(c: Cb[{}]): Int32 = f(c)
  > KEL
  $ diktor --type-check ctoreff.kel
  f : (F[Int32]) => Int32
  ! ctoreff.kel:3:29: 型エラー: カインドが一致しません: _F :: [_] Type と Cb :: [EffectRow] Type
  [1]
  $ cat > ctorregion.kel <<'KEL'
  > newtype Box[h: Region] = Box(Ref[h, Int32])
  > let f[F[_]](x: F[Int32]): Int32 = 0
  > let g[h: Region](b: Box[h]): Int32 = f(b)
  > KEL
  $ diktor --type-check ctorregion.kel
  f : (F[Int32]) => Int32
  ! ctorregion.kel:3:40: 型エラー: カインドが一致しません: _F :: [_] Type と Box :: [Region] Type
  [1]
  $ cat > ctorref.kel <<'KEL'
  > let f[F[_, _]](x: F[Int32, Int32]): Int32 = 0
  > let g(n: Int32): Int32 = run h { f(Ref.new(n)) }
  > KEL
  $ diktor --type-check ctorref.kel
  f : (F[Int32, Int32]) => Int32
  ! ctorref.kel:2:36: 型エラー: カインドが一致しません: _F :: [_, _] Type と Ref :: [Region, Type] Type
  [1]

型構成子を取る型クラスのインスタンスの対象にもできない(§12.3):

  $ cat > insteff.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type instance Fu[Cb[_]] { let mp(x, f) = x }
  > KEL
  $ diktor --type-check insteff.kel
  ! insteff.kel:3:1: 型エラー: インスタンスの対象の型 Cb のカインドがクラス Fu のパラメータと一致しません(対象の型のカインドは [EffectRow] Type、クラス Fu のパラメータのカインドは [_] Type です)
  [1]
  $ cat > instrow.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({a: Int32 extends R})
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type instance Fu[Rec[_]] { let mp(x, f) = x }
  > KEL
  $ diktor --type-check instrow.kel
  ! instrow.kel:3:1: 型エラー: インスタンスの対象の型 Rec のカインドがクラス Fu のパラメータと一致しません(対象の型のカインドは [RecordRow] Type、クラス Fu のパラメータのカインドは [_] Type です)
  [1]
  $ cat > instregion.kel <<'KEL'
  > newtype Box[h: Region] = Box(Ref[h, Int32])
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type instance Fu[Box[_]] { let mp(x, f) = x }
  > KEL
  $ diktor --type-check instregion.kel
  ! instregion.kel:3:1: 型エラー: インスタンスの対象の型 Box のカインドがクラス Fu のパラメータと一致しません(対象の型のカインドは [Region] Type、クラス Fu のパラメータのカインドは [_] Type です)
  [1]
  $ cat > instref.kel <<'KEL'
  > type class Sz[F[_, _]] { val sz[A, B]: (F[A, B]) => Int32 }
  > type instance Sz[Ref[_, _]] { let sz(r) = 2 }
  > KEL
  $ diktor --type-check instref.kel
  ! instref.kel:2:1: 型エラー: インスタンスの対象の型 Ref のカインドがクラス Sz のパラメータと一致しません(対象の型のカインドは [Region, Type] Type、クラス Sz のパラメータのカインドは [_, _] Type です)
  [1]

残した引数のカインドがどれも Type であれば、リージョンを取る型構成子も渡せる。`Ref[h, _]` は `F[_]` に当てはまる:

  $ cat > refok.kel <<'KEL'
  > type class Sz[F[_]] { val sz[A]: (F[A]) => Int32 }
  > type instance [h] Sz[Ref[_, _]] { let sz(r) = 1 }
  > let f[F[_]](x: F[Int32]): Int32 = 2
  > let n: Int32 = run h { sz(Ref.new(7)) + f(Ref.new(8)) }
  > echoln(show(n))
  > KEL
  $ diktor refok.kel
  3

実行では、初期化を始める前に型エラーで終了する。before は出力しない:

  $ cat > runerr.kel <<'KEL'
  > echoln("before")
  > newtype N[F] = MkN(F[Int32])
  > echoln("after")
  > KEL
  $ diktor runerr.kel
  ! runerr.kel:2:20: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]

対話的な実行は、拒否した後も、続く入力を処理する。拒否した宣言の名前は、`[_]` を書いて宣言し直せる:

  $ diktor --repl <<'IN'
  > let y = 1
  > newtype N[F] = MkN(F[Int32])
  > let f[F, A](x: F[A]): F[A] = x
  > newtype N[F[_]] = MkN(F[Int32])
  > let f[F[_], A](x: F[A]): F[A] = x
  > f(Some(y))
  > MkN(Some(y)) match { case MkN(o) => o }
  > IN
  y : Int32 = 1
  ! <stdin>:2:20: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  ! <stdin>:3:16: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  f : (F[A]) => F[A] = <fn>
  _ : Option[Int32] = Some(1)
  _ : Option[Int32] = Some(1)

型エラーは宣言の順に報告する。型引数を付けた形を含む束縛より前に、その束縛を使う束縛があると、先に未束縛の変数を報告する:

  $ cat > fwdref.kel <<'KEL'
  > let g(): Int32 = f(1)
  > let f[F](x: F[Int32]): Int32 @ {} = 0
  > KEL
  $ diktor --type-check fwdref.kel
  ! fwdref.kel:1:18: 型エラー: 未束縛の変数: f(後ろで宣言しています。宣言をここより前に移すか、let rec と and でつないでください)
  [1]

前に型エラーがなければ、その束縛そのものを報告する:

  $ cat > fwdnoref.kel <<'KEL'
  > let h(u: Int32): Int32 @ {} = u
  > let g(u: Int32): Int32 @ {} = h(u)
  > let f[F](x: F[Int32]): Int32 @ {} = 0
  > KEL
  $ diktor --type-check fwdnoref.kel
  h : (Int32) => Int32 @ {}
  g : (Int32) => Int32 @ {}
  ! fwdnoref.kel:3:13: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  [1]
