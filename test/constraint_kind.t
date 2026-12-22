型パラメータに付けた型クラスの制約の、カインドの検査である(LangSpec §12.1)。
型クラスのパラメータのカインドと、型パラメータのカインドは一致しなければならない。
型クラスのパラメータのカインドは Type か `F[_]` の形の型構成子なので、
エフェクト行、データの行、リージョンの型パラメータに付けた制約はどれも拒否する:

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

関数を呼ばなくても、宣言の位置で型エラーにする。エフェクト行、レコードの行、ヴァリアントの行のどれでも同じである:

  $ cat > k01let.kel <<'KEL'
  > let f[E: Show](g: () => Int32 @ E): Int32 @ E = g()
  > echoln("ok")
  > KEL
  $ diktor k01let.kel; echo "exit: $?"
  ! k01let.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k02pub.kel <<'KEL'
  > pub let f[E: Show](g: () => Int32 @ E): Int32 @ E = g()
  > echoln("ok")
  > KEL
  $ diktor k02pub.kel; echo "exit: $?"
  ! k02pub.kel:1:9: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k03record.kel <<'KEL'
  > let f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > echoln(show(f({a = 1, b = 2})))
  > KEL
  $ diktor k03record.kel; echo "exit: $?"
  ! k03record.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは RecordRow です)
  exit: 1
  $ cat > k04variant.kel <<'KEL'
  > let f[R: Show](v: #A(Int32) | R): Int32 = v match { case #A(n) => n case _ => 0 }
  > echoln(show(f(#B)))
  > KEL
  $ diktor k04variant.kel; echo "exit: $?"
  ! k04variant.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは VariantRow です)
  exit: 1

行のカインドが、本体の中の注釈ではじめて決まる形:

  $ cat > k05bodyeff.kel <<'KEL'
  > let f[E: Show](g) = { let h: () => Int32 @ E = g
  >  h() }
  > echoln("ok")
  > KEL
  $ diktor k05bodyeff.kel; echo "exit: $?"
  ! k05bodyeff.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k06bodyrec.kel <<'KEL'
  > let f[R: Show](x) = { let y: {a: Int32 extends R} = x
  >  y.a }
  > echoln(show(f({a = 1, b = 2})))
  > KEL
  $ diktor k06bodyrec.kel; echo "exit: $?"
  ! k06bodyrec.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは RecordRow です)
  exit: 1

行がまだ決まっていない引数を渡す関数の中でだけ使う形:

  $ cat > k07via.kel <<'KEL'
  > let f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > let k = fn(u) => f({a = 1 extends u})
  > echoln(show(k({b = 1})))
  > KEL
  $ diktor k07via.kel; echo "exit: $?"
  ! k07via.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは RecordRow です)
  exit: 1

let rec の再帰群、ブロックの中の束縛、extern:

  $ cat > k08rec.kel <<'KEL'
  > let rec f[E: Show](n: Int32, g: () => Int32 @ E): Int32 = if n == 0 then 0 else f(n - 1, g)
  > echoln("ok")
  > KEL
  $ diktor k08rec.kel; echo "exit: $?"
  ! k08rec.kel:1:9: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k10recand.kel <<'KEL'
  > let rec f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > and g(): Int32 = { let h() = f({a = 1, b = 2})
  >  h() }
  > echoln("ok")
  > KEL
  $ diktor k10recand.kel; echo "exit: $?"
  ! k10recand.kel:1:9: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは RecordRow です)
  exit: 1
  $ cat > k11recsecond.kel <<'KEL'
  > let rec g(): Int32 = 1
  > and f[E: Show](h: () => Int32 @ E): Int32 @ E = h()
  > echoln("ok")
  > KEL
  $ diktor k11recsecond.kel; echo "exit: $?"
  ! k11recsecond.kel:2:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k12block.kel <<'KEL'
  > let outer(): Int32 = {
  >   let f[E: Show](g: () => Int32 @ E): Int32 @ E = g()
  >   3
  > }
  > echoln(show(outer()))
  > KEL
  $ diktor k12block.kel; echo "exit: $?"
  ! k12block.kel:2:7: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k13extern.kel <<'KEL'
  > extern "prim" let foo[R: Show](x: {a: Int32 extends R}): Int32
  > echoln("ok")
  > KEL
  $ diktor k13extern.kel; echo "exit: $?"
  ! k13extern.kel:1:1: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは RecordRow です)
  exit: 1

型クラスのメソッド、インスタンスのメソッド、インスタンスの前提:

  $ cat > k14method.kel <<'KEL'
  > type class M[A] { val m[E: Show]: (A) => Int32 @ E }
  > echoln("ok")
  > KEL
  $ diktor k14method.kel; echo "exit: $?"
  ! k14method.kel:1:1: 型エラー: メソッド m の型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k15instmethod.kel <<'KEL'
  > type class M[A] { val m[E]: (A, () => Int32 @ E) => Int32 @ E }
  > type instance M[Int32] { let m[E: Show](x: Int32, g: () => Int32 @ E): Int32 @ E = g() }
  > echoln("ok")
  > KEL
  $ diktor k15instmethod.kel; echo "exit: $?"
  ! k15instmethod.kel:2:30: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k16premise.kel <<'KEL'
  > newtype W[E: EffectRow] = W(() => Int32 @ E)
  > type instance [E: Show] Show[W[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor k16premise.kel; echo "exit: $?"
  ! k16premise.kel:2:1: 型エラー: インスタンスの型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > k17premisehk.kel <<'KEL'
  > newtype H[F[_]] = MkH(F[Int32])
  > type instance [F[_]: Show] Show[H[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor k17premisehk.kel; echo "exit: $?"
  ! k17premisehk.kel:2:1: 型エラー: インスタンスの型パラメータ F に Show 制約を付けられません(クラス Show は Type のクラスですが、F のカインドは [_] Type です)
  exit: 1

行でないカインドの食い違いも、同じ規則で拒否する:

  $ cat > k18hkshow.kel <<'KEL'
  > let f[F[_]: Show](x: F[Int32]): Int32 = 1
  > echoln("ok")
  > KEL
  $ diktor k18hkshow.kel; echo "exit: $?"
  ! k18hkshow.kel:1:5: 型エラー: 型パラメータ F に Show 制約を付けられません(クラス Show は Type のクラスですが、F のカインドは [_] Type です)
  exit: 1
  $ cat > k19typefu.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let g[A: Fu](x: A): Int32 = 1
  > echoln("ok")
  > KEL
  $ diktor k19typefu.kel; echo "exit: $?"
  ! k19typefu.kel:2:5: 型エラー: 型パラメータ A に Fu 制約を付けられません(クラス Fu は [_] Type のクラスですが、A のカインドは Type です)
  exit: 1
  $ cat > k21many.kel <<'KEL'
  > let f[E: Show + Eq](g: () => Int32 @ E): Int32 @ E = g()
  > KEL
  $ diktor k21many.kel; echo "exit: $?"
  ! k21many.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1

`[_]` を付けずに書いた型パラメータを、束縛の型にもメソッドの型にも書かず、本体の注釈でもカインドが決まらないとき、そのカインドは Type になる。
カインドが型クラスのパラメータと食い違えば、カインドの不一致を報告する(absent1、absent2)。
一致すれば、曖昧性のエラーのままである(k35ambiguous と、`[_]` を付けた absent3、absent4)。
本体の注釈でカインドが決まるときは、そのカインドで比べる(absent5):

  $ cat > absent1.kel <<'KEL'
  > type class Functor[F[_]] { val map[A, B]: (F[A], (A) => B) => F[B] }
  > let f[F: Functor](x: Int32): Int32 = x
  > KEL
  $ diktor absent1.kel; echo "exit: $?"
  ! absent1.kel:2:5: 型エラー: 型パラメータ F に Functor 制約を付けられません(クラス Functor は [_] Type のクラスですが、F のカインドは Type です)
  exit: 1
  $ cat > absent2.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type class P[A] { val pp[B: Fu]: (A) => String }
  > KEL
  $ diktor absent2.kel; echo "exit: $?"
  ! absent2.kel:2:1: 型エラー: メソッド pp の型パラメータ B に Fu 制約を付けられません(クラス Fu は [_] Type のクラスですが、B のカインドは Type です)
  exit: 1

  $ cat > k35ambiguous.kel <<'KEL'
  > let f[E: Show](g: () => Int32): Int32 = g()
  > KEL
  $ diktor k35ambiguous.kel; echo "exit: $?"
  ! k35ambiguous.kel:1:5: 型エラー: 曖昧な制約: 型パラメータ E の制約 Show を束縛の型から決められません(束縛の型に現れない型パラメータに制約が付いています)
  exit: 1
  $ cat > absent3.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type class P[A] { val pp[B[_]: Fu]: (A) => String }
  > KEL
  $ diktor absent3.kel; echo "exit: $?"
  ! absent3.kel:2:1: 型エラー: 曖昧な制約: メソッド pp の型パラメータ B の制約 Fu をメソッドの型から決められません(メソッドの型に現れない型パラメータに制約が付いています)
  exit: 1
  $ cat > absent4.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let f[F[_]: Fu](x: Int32): Int32 = x
  > KEL
  $ diktor absent4.kel; echo "exit: $?"
  ! absent4.kel:2:5: 型エラー: 曖昧な制約: 型パラメータ F の制約 Fu を束縛の型から決められません(束縛の型に現れない型パラメータに制約が付いています)
  exit: 1
  $ cat > absent5.kel <<'KEL'
  > let f[E: Show](): Int32 = { let g: () => Int32 @ E = fn() => 1; 1 }
  > KEL
  $ diktor absent5.kel; echo "exit: $?"
  ! absent5.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1

型エイリアスの引数にだけ書いた型パラメータは、展開した型に現れなくても、対応するパラメータのカインドに決まる(absent6、absent7、absent8)。
`F[_]` のパラメータに対応する型パラメータは、`[_]` を付けて書く。付けなければ、型構成子にならないので拒否する(absent6nohk):

  $ cat > absent6.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type Ph[F[_]] = Int32
  > type class P[A] { val pp[B[_]: Fu]: (A, Ph[B]) => String }
  > KEL
  $ diktor absent6.kel; echo "exit: $?"
  ! absent6.kel:3:1: 型エラー: 曖昧な制約: メソッド pp の型パラメータ B の制約 Fu をメソッドの型から決められません(メソッドの型に現れない型パラメータに制約が付いています)
  exit: 1
  $ cat > absent6nohk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type Ph[F[_]] = Int32
  > type class P[A] { val pp[B: Fu]: (A, Ph[B]) => String }
  > KEL
  $ diktor absent6nohk.kel; echo "exit: $?"
  ! absent6nohk.kel:3:38: 型エラー: 型エイリアス Ph の型引数のカインドが一致しません: [_] Type を期待しましたが [A: Fu] A は型構成子になりません(束縛子に [_] を書いていない型パラメータです)
  exit: 1
  $ cat > absent7.kel <<'KEL'
  > type Ph[E: EffectRow] = Int32
  > type class P[A] { val pp[E: Show]: (A, Ph[E]) => String }
  > KEL
  $ diktor absent7.kel; echo "exit: $?"
  ! absent7.kel:2:1: 型エラー: メソッド pp の型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1
  $ cat > absent8.kel <<'KEL'
  > type Ph[E: EffectRow] = Int32
  > let f[E: Show](x: Ph[E]): Int32 = x
  > KEL
  $ diktor absent8.kel; echo "exit: $?"
  ! absent8.kel:2:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  exit: 1

再帰群の中では、完全なシグネチャを持つ束縛を、宣言の検査より先に使えるので、使う位置の型エラーが先に出ることがある。
後ろの束縛への参照(k20forward)と、自分への参照(k09recfull)がその例である。
使う位置の制約が決まらないまま残るときは、使う位置ではエラーにならず、宣言の位置で報告する(fwdgen、fwdvar、fwdeff):

  $ cat > fwdgen.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let rec k(v) = g(v)
  > and g[A: Fu](x: A): Int32 @ {} = 1
  > KEL
  $ diktor fwdgen.kel; echo "exit: $?"
  ! fwdgen.kel:3:5: 型エラー: 型パラメータ A に Fu 制約を付けられません(クラス Fu は [_] Type のクラスですが、A のカインドは Type です)
  exit: 1

  $ cat > k20forward.kel <<'KEL'
  > let rec m() = f({a = 1, b = 2})
  > and f[R: Show](x: {a: Int32 extends R}): Int32 @ {} = x.a
  > echoln("ok")
  > KEL
  $ diktor k20forward.kel; echo "exit: $?"
  ! k20forward.kel:1:17: 型エラー: クラス Show は Type のクラスですが、{b[_A]} に要求されました
  exit: 1

  $ cat > fwdvar.kel <<'KEL'
  > let rec a() = f(#A(1))
  > and f[R: Show](v: #A(Int32) | R): Int32 @ {} = 1
  > KEL
  $ diktor fwdvar.kel; echo "exit: $?"
  ! fwdvar.kel:2:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは VariantRow です)
  exit: 1
  $ cat > fwdeff.kel <<'KEL'
  > let rec m() = f(fn() => 1)
  > and f[R: Show](x: () => Int32 @ R): Int32 @ {} = 1
  > KEL
  $ diktor fwdeff.kel; echo "exit: $?"
  ! fwdeff.kel:2:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは EffectRow です)
  exit: 1

  $ cat > k09recfull.kel <<'KEL'
  > let rec f[E: Show](n: Int32, g: () => Int32 @ E): Int32 @ E = if n == 0 then g() else f(n - 1, g)
  > echoln("ok")
  > KEL
  $ diktor k09recfull.kel; echo "exit: $?"
  ! k09recfull.kel:1:87: 型エラー: クラス Show は Type のクラスですが、ς1 に要求されました
  exit: 1

カインドの合う制約は受理する。型構成子を取る型クラスの制約は、`[_]` を付けた型パラメータに書く。
型クラスの制約は、型パラメータを型構成子にしない。`[_]` を付けずに型引数を付けた形は拒否する(k30nohk):

  $ cat > k30okhk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let g[F[_]: Fu, A](x: F[A]): F[A] = x
  > echoln("ok")
  > KEL
  $ diktor k30okhk.kel; echo "exit: $?"
  ok
  exit: 0
  $ cat > k30nohk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let f[F: Fu, A](x: F[A]): F[A] = x
  > echoln("ok")
  > KEL
  $ diktor k30nohk.kel; echo "exit: $?"
  ! k30nohk.kel:2:20: 型エラー: 型パラメータ F に型引数は付けられません(型構成子のパラメータは、束縛子に F[_] と書いてください)
  exit: 1

クラスパラメータのカインドは、Type か、`F[_]` と書いた型構成子である。
注釈のないクラスパラメータのカインドは Type なので、リージョンの位置には書けない(k31classbare)。
カインドの注釈も書けない(k31classregion、k31classeff、k31classrow):

  $ cat > k31classbare.kel <<'KEL'
  > type class C[h] { val c: () => Int32 @ {Heap[h]} }
  > echoln("ok")
  > KEL
  $ diktor k31classbare.kel; echo "exit: $?"
  ! k31classbare.kel:1:46: 型エラー: エフェクト Heap の型引数のカインドが Region ではありません: [A: C] A :: Type
  exit: 1
  $ cat > k31classregion.kel <<'KEL'
  > type class C[h: Region] { val c: () => Int32 @ {Heap[h]} }
  > echoln("ok")
  > KEL
  $ diktor k31classregion.kel; echo "exit: $?"
  ! k31classregion.kel:1:1: 型エラー: クラスパラメータ h にカインドの注釈は書けません(クラスパラメータのカインドは、Type か、h[_] と書いた型構成子です)
  exit: 1
  $ cat > k31classeff.kel <<'KEL'
  > type class C[E: EffectRow] { val c: (() => Int32 @ E) => Int32 @ E }
  > echoln("ok")
  > KEL
  $ diktor k31classeff.kel; echo "exit: $?"
  ! k31classeff.kel:1:1: 型エラー: クラスパラメータ E にカインドの注釈は書けません(クラスパラメータのカインドは、Type か、E[_] と書いた型構成子です)
  exit: 1
  $ cat > k31classrow.kel <<'KEL'
  > type class C[R: RecordRow] { val c: ({a: Int32 extends R}) => Int32 }
  > echoln("ok")
  > KEL
  $ diktor k31classrow.kel; echo "exit: $?"
  ! k31classrow.kel:1:1: 型エラー: クラスパラメータ R にカインドの注釈は書けません(クラスパラメータのカインドは、Type か、R[_] と書いた型構成子です)
  exit: 1

リージョンは、クラスパラメータにはできないが、メソッドの型パラメータにはできる。
リージョンのカインドは Region なので、リージョンの型パラメータに型クラスの制約は付けられない:

  $ cat > k31okregion.kel <<'KEL'
  > type class C[A] { val c[h]: (A, Ref[h, Int32]) => Int32 @ {Heap[h]} }
  > type instance C[Int32] { let c(a, r) = a + Ref.get(r) }
  > let f[h](r: Ref[h, Int32]): Int32 @ Heap[h] = c(1, r)
  > let g[h: Region](r: Ref[h, Int32]): Int32 @ Heap[h] = c(2, r)
  > echoln(show(run h { f(Ref.new(10)) + g(Ref.new(20)) }))
  > KEL
  $ diktor k31okregion.kel; echo "exit: $?"
  33
  exit: 0
  $ cat > k31region.kel <<'KEL'
  > let g[h: Show](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > echoln("ok")
  > KEL
  $ diktor k31region.kel; echo "exit: $?"
  ! k31region.kel:1:5: 型エラー: 型パラメータ h に Show 制約を付けられません(クラス Show は Type のクラスですが、h のカインドは Region です)
  exit: 1
  $ cat > k31regionmethod.kel <<'KEL'
  > type class C[A] { val c[h: Show]: (A, Ref[h, Int32]) => Int32 @ {Heap[h]} }
  > echoln("ok")
  > KEL
  $ diktor k31regionmethod.kel; echo "exit: $?"
  ! k31regionmethod.kel:1:1: 型エラー: メソッド c の型パラメータ h に Show 制約を付けられません(クラス Show は Type のクラスですが、h のカインドは Region です)
  exit: 1

インスタンスの前提。行のパラメータに対応する型パラメータは、制約を付けなければ受理する。
`F[_]` のパラメータに対応する型パラメータは、`[_]` を付けて書く(k33okpremisehk)。付けなければ、制約の検査より前に拒否する(k33premisenohk):

  $ cat > k32okpremise.kel <<'KEL'
  > newtype W[E: EffectRow] = W(() => Int32 @ E)
  > type instance [E] Show[W[_]] { let show(x) = "w" }
  > echoln(show(W(fn() => 1)))
  > KEL
  $ diktor k32okpremise.kel; echo "exit: $?"
  w
  exit: 0
  $ cat > k33okpremisehk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > newtype H[F[_]] = MkH(F[Int32])
  > type instance [F[_]: Fu] Show[H[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor k33okpremisehk.kel; echo "exit: $?"
  ok
  exit: 0
  $ cat > k33premisenohk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > newtype H[F[_]] = MkH(F[Int32])
  > type instance [F: Fu] Show[H[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor k33premisenohk.kel; echo "exit: $?"
  ! k33premisenohk.kel:3:1: 型エラー: インスタンスの型パラメータ F のカインドが対象の型 H の引数と一致しません
  exit: 1
  $ cat > k34okmixed.kel <<'KEL'
  > let f[A: Show, E](x: A, g: () => Int32 @ E): String @ E = show(x) + show(g())
  > echoln(f("a", fn() => 1))
  > KEL
  $ diktor k34okmixed.kel; echo "exit: $?"
  a1
  exit: 0

インスタンスの型パラメータは、対象の型構成子の、対応する位置のパラメータのカインドを持つ(§12.2)。
メソッドの本体の中に書いた型注釈でも、同じカインドを持つ。メソッドの引数に型注釈を書くかどうかは、結果を変えない。

エフェクト行、データの行、リージョンのパラメータに対応する型パラメータは、本体の中でも、そのカインドの位置に書ける:

  $ cat > instbodyok.kel <<'KEL'
  > newtype W[E: EffectRow] = W(() => Int32 @ E)
  > type instance [E] Show[W[_]] {
  >   let show(x) = {
  >     let g: () => Int32 @ E = x match { case W(f) => f }
  >     "w"
  >   }
  > }
  > newtype Rec[R: RecordRow] = Rec({a: Int32 extends R})
  > type instance [R] Show[Rec[_]] {
  >   let show(x) = {
  >     let r: {a: Int32 extends R} = x match { case Rec(r) => r }
  >     show(r.a)
  >   }
  > }
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > type instance [h] Show[Cell[_]] {
  >   let show(x) = {
  >     let r: Ref[h, Int32] = x match { case Cell(r) => r }
  >     "cell"
  >   }
  > }
  > echoln(show(W(fn() => 1)))
  > echoln(show(Rec({a = 1, b = "x"})))
  > echoln(run h { show(Cell(Ref.new(1))) })
  > KEL
  $ diktor instbodyok.kel; echo "exit: $?"
  w
  1
  cell
  exit: 0

`F[_]` のパラメータに対応する型パラメータは、本体の中で型引数を付けて使える。引数の型注釈を書いても書かなくても受理する:

  $ cat > instbodyhk.kel <<'KEL'
  > newtype Wrap[F[_], A] = Wrap(F[A], A)
  > type instance [F[_], A] Show[Wrap[_, _]] {
  >   let show(x) = {
  >     let pp[T](v: F[T]): String = "wrapped"
  >     x match { case Wrap(v, _) => pp(v) }
  >   }
  > }
  > echoln(show(Wrap(Some(1), 2)))
  > KEL
  $ diktor instbodyhk.kel; echo "exit: $?"
  wrapped
  exit: 0
  $ cat > instbodyhktyped.kel <<'KEL'
  > newtype Wrap[F[_], A] = Wrap(F[A], A)
  > type instance [F[_], A] Show[Wrap[_, _]] {
  >   let show(x: Wrap[F, A]) = {
  >     let pp[T](v: F[T]): String = "wrapped"
  >     x match { case Wrap(v, _) => pp(v) }
  >   }
  > }
  > echoln(show(Wrap(Some(1), 2)))
  > KEL
  $ diktor instbodyhktyped.kel; echo "exit: $?"
  wrapped
  exit: 0

対応するパラメータのカインドと違うカインドの位置に書いた型注釈は、本体の中でも拒否する。
Type のパラメータに対応する型パラメータに型引数を付けた形。引数の型注釈を書いても書かなくても、同じ診断である:

  $ cat > instbodyapp.kel <<'KEL'
  > newtype Box[A] = Box(A)
  > type instance [A] Show[Box[_]] {
  >   let show(x) = { let y: Option[A[Int32]] = None; "ok" }
  > }
  > echoln(show(Box(1)))
  > KEL
  $ diktor instbodyapp.kel; echo "exit: $?"
  ! instbodyapp.kel:3:33: 型エラー: 型パラメータ A に型引数は付けられません(型構成子のパラメータは、束縛子に A[_] と書いてください)
  exit: 1
  $ cat > instbodyapptyped.kel <<'KEL'
  > newtype Box[A] = Box(A)
  > type instance [A] Show[Box[_]] {
  >   let show(x: Box[A]) = { let y: Option[A[Int32]] = None; "ok" }
  > }
  > echoln(show(Box(1)))
  > KEL
  $ diktor instbodyapptyped.kel; echo "exit: $?"
  ! instbodyapptyped.kel:3:41: 型エラー: 型パラメータ A に型引数は付けられません(型構成子のパラメータは、束縛子に A[_] と書いてください)
  exit: 1

Type のパラメータに対応する型パラメータを、エフェクト行の位置に書いた形:

  $ cat > instbodyeff.kel <<'KEL'
  > newtype Box[A] = Box(A)
  > type instance [A] Show[Box[_]] {
  >   let show(x) = { let g: Option[() => Int32 @ A] = None; "box" }
  > }
  > echoln(show(Box(1)))
  > KEL
  $ diktor instbodyeff.kel; echo "exit: $?"
  ! instbodyeff.kel:3:47: 型エラー: 型パラメータ A のカインドは Type なので、エフェクト行の位置には書けません(インスタンスの型パラメータのカインドは対象の型から決まります)
  exit: 1

エフェクト行やリージョンのパラメータに対応する型パラメータを値の型の位置に書いた形と、データの行のパラメータに対応する型パラメータをエフェクト行の位置に書いた形:

  $ cat > instbodytype.kel <<'KEL'
  > newtype W[E: EffectRow] = W(() => Int32 @ E)
  > type instance [E] Show[W[_]] {
  >   let show(x) = { let y: Option[E] = None; "w" }
  > }
  > echoln("ok")
  > KEL
  $ diktor instbodytype.kel; echo "exit: $?"
  ! instbodytype.kel:3:26: 型エラー: 型構成子 Option の第1引数のカインドが一致しません: Type を期待しましたが ς1 は EffectRow です
  exit: 1
  $ cat > instbodyregion.kel <<'KEL'
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > type instance [h] Show[Cell[_]] {
  >   let show(x) = { let y: Option[h] = None; "cell" }
  > }
  > echoln("ok")
  > KEL
  $ diktor instbodyregion.kel; echo "exit: $?"
  ! instbodyregion.kel:3:26: 型エラー: 型構成子 Option の第1引数のカインドが一致しません: Type を期待しましたが ς1 は Region です
  exit: 1
  $ cat > instbodyrow.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({a: Int32 extends R})
  > type instance [R] Show[Rec[_]] {
  >   let show(x) = { let g: Option[() => Int32 @ R] = None; "rec" }
  > }
  > echoln("ok")
  > KEL
  $ diktor instbodyrow.kel; echo "exit: $?"
  ! instbodyrow.kel:3:47: 型エラー: 行の種類が合いません(エフェクト行、レコードの行、ヴァリアントの行は別のカインドです): R
  exit: 1

インスタンスの型パラメータのカインドは対象の型から決まるので、カインドの注釈は書けない。
データの行とリージョンのパラメータに対応する型パラメータにも、型クラスの制約は付けられない:

  $ cat > instannot.kel <<'KEL'
  > newtype W[E: EffectRow] = W(() => Int32 @ E)
  > type instance [E: EffectRow] Show[W[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor instannot.kel; echo "exit: $?"
  ! instannot.kel:2:1: 型エラー: インスタンスの型パラメータ E にカインドの注釈は書けません(カインドは対象の型から決まります)
  exit: 1
  $ cat > instpremiserow.kel <<'KEL'
  > newtype Rec[R: RecordRow] = Rec({a: Int32 extends R})
  > type instance [R: Eq] Show[Rec[_]] { let show(x) = "rec" }
  > echoln("ok")
  > KEL
  $ diktor instpremiserow.kel; echo "exit: $?"
  ! instpremiserow.kel:2:1: 型エラー: インスタンスの型パラメータ R に Eq 制約を付けられません(クラス Eq は Type のクラスですが、R のカインドは RecordRow です)
  exit: 1
  $ cat > instpremiseregion.kel <<'KEL'
  > newtype Cell[h: Region] = Cell(Ref[h, Int32])
  > type instance [h: Show] Show[Cell[_]] { let show(x) = "cell" }
  > echoln("ok")
  > KEL
  $ diktor instpremiseregion.kel; echo "exit: $?"
  ! instpremiseregion.kel:2:1: 型エラー: インスタンスの型パラメータ h に Show 制約を付けられません(クラス Show は Type のクラスですが、h のカインドは Region です)
  exit: 1

対話的な実行では、この誤りの後も次の入力を受け付ける:

  $ diktor --repl <<'EOF2'
  > let f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > let g[E: Show](h: () => Int32 @ E): Int32 = { let h2: () => Int32 @ E = h; 1 }
  > 1 + 1
  > EOF2
  ! <stdin>:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは RecordRow です)
  ! <stdin>:2:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは EffectRow です)
  _ : Int32 = 2
