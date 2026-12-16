型パラメータに付けた型クラスの制約の、カインドの検査である(LangSpec §12.1)。
型クラスのパラメータのカインドと、型パラメータのカインドは一致しなければならない。
型クラスのパラメータは行のカインドを取らないので、行変数に付けた制約はどれも拒否する:

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

関数を呼ばなくても、宣言の位置で型エラーにする。エフェクト行、レコードの行、ヴァリアントの行のどれでも同じである:

  $ cat > k01let.kel <<'KEL'
  > let f[E: Show](g: () => Int32 @ E): Int32 @ E = g()
  > echoln("ok")
  > KEL
  $ diktor k01let.kel; echo "exit: $?"
  ! k01let.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k02pub.kel <<'KEL'
  > pub let f[E: Show](g: () => Int32 @ E): Int32 @ E = g()
  > echoln("ok")
  > KEL
  $ diktor k02pub.kel; echo "exit: $?"
  ! k02pub.kel:1:9: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k03record.kel <<'KEL'
  > let f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > echoln(show(f({a = 1, b = 2})))
  > KEL
  $ diktor k03record.kel; echo "exit: $?"
  ! k03record.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  exit: 1
  $ cat > k04variant.kel <<'KEL'
  > let f[R: Show](v: #A(Int32) | R): Int32 = v match { case #A(n) => n case _ => 0 }
  > echoln(show(f(#B)))
  > KEL
  $ diktor k04variant.kel; echo "exit: $?"
  ! k04variant.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  exit: 1

行のカインドが、本体の中の注釈ではじめて決まる形:

  $ cat > k05bodyeff.kel <<'KEL'
  > let f[E: Show](g) = { let h: () => Int32 @ E = g
  >  h() }
  > echoln("ok")
  > KEL
  $ diktor k05bodyeff.kel; echo "exit: $?"
  ! k05bodyeff.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k06bodyrec.kel <<'KEL'
  > let f[R: Show](x) = { let y: {a: Int32 extends R} = x
  >  y.a }
  > echoln(show(f({a = 1, b = 2})))
  > KEL
  $ diktor k06bodyrec.kel; echo "exit: $?"
  ! k06bodyrec.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  exit: 1

行がまだ決まっていない引数を渡す関数の中でだけ使う形:

  $ cat > k07via.kel <<'KEL'
  > let f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > let k = fn(u) => f({a = 1 extends u})
  > echoln(show(k({b = 1})))
  > KEL
  $ diktor k07via.kel; echo "exit: $?"
  ! k07via.kel:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  exit: 1

let rec の再帰群、ブロックの中の束縛、extern:

  $ cat > k08rec.kel <<'KEL'
  > let rec f[E: Show](n: Int32, g: () => Int32 @ E): Int32 = if n == 0 then 0 else f(n - 1, g)
  > echoln("ok")
  > KEL
  $ diktor k08rec.kel; echo "exit: $?"
  ! k08rec.kel:1:9: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k10recand.kel <<'KEL'
  > let rec f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > and g(): Int32 = { let h() = f({a = 1, b = 2})
  >  h() }
  > echoln("ok")
  > KEL
  $ diktor k10recand.kel; echo "exit: $?"
  ! k10recand.kel:1:9: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  exit: 1
  $ cat > k11recsecond.kel <<'KEL'
  > let rec g(): Int32 = 1
  > and f[E: Show](h: () => Int32 @ E): Int32 @ E = h()
  > echoln("ok")
  > KEL
  $ diktor k11recsecond.kel; echo "exit: $?"
  ! k11recsecond.kel:2:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k12block.kel <<'KEL'
  > let outer(): Int32 = {
  >   let f[E: Show](g: () => Int32 @ E): Int32 @ E = g()
  >   3
  > }
  > echoln(show(outer()))
  > KEL
  $ diktor k12block.kel; echo "exit: $?"
  ! k12block.kel:2:7: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k13extern.kel <<'KEL'
  > extern "prim" let foo[R: Show](x: {a: Int32 extends R}): Int32
  > echoln("ok")
  > KEL
  $ diktor k13extern.kel; echo "exit: $?"
  ! k13extern.kel:1:1: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  exit: 1

型クラスのメソッド、インスタンスのメソッド、インスタンスの前提:

  $ cat > k14method.kel <<'KEL'
  > type class M[A] { val m[E: Show]: (A) => Int32 @ E }
  > echoln("ok")
  > KEL
  $ diktor k14method.kel; echo "exit: $?"
  ! k14method.kel:1:1: 型エラー: メソッド m の型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k15instmethod.kel <<'KEL'
  > type class M[A] { val m[E]: (A, () => Int32 @ E) => Int32 @ E }
  > type instance M[Int32] { let m[E: Show](x: Int32, g: () => Int32 @ E): Int32 @ E = g() }
  > echoln("ok")
  > KEL
  $ diktor k15instmethod.kel; echo "exit: $?"
  ! k15instmethod.kel:2:30: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > k16premise.kel <<'KEL'
  > newtype W[E] = W(() => Int32 @ E)
  > type instance [E: Show] Show[W[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor k16premise.kel; echo "exit: $?"
  ! k16premise.kel:2:1: 型エラー: インスタンスの型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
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
  ! k21many.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1

`[_]` を付けずに書いた型パラメータを、束縛の型にもメソッドの型にも書かず、本体の注釈でもカインドが決まらないとき、そのカインドは Type になる。
カインドが型クラスのパラメータと食い違えば、カインドの不一致を報告する(absent1、absent2)。
一致すれば、曖昧性のエラーのままである(k35ambiguous と、`[_]` を付けた absent3、absent4)。
本体の注釈でカインドが決まるときは、そのカインドで比べる(absent5)。
型エイリアスの引数にだけ書いた型パラメータは、展開した型に現れなくても、書いた位置からカインドが決まる(absent6):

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
  ! absent5.kel:1:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  exit: 1
  $ cat > absent6.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > type Ph[F[_]] = Int32
  > type class P[A] { val pp[B: Fu]: (A, Ph[B]) => String }
  > KEL
  $ diktor absent6.kel; echo "exit: $?"
  ! absent6.kel:3:1: 型エラー: 曖昧な制約: メソッド pp の型パラメータ B の制約 Fu をメソッドの型から決められません(メソッドの型に現れない型パラメータに制約が付いています)
  exit: 1

完全なシグネチャを持つ束縛を、宣言の検査より先に使う形では、使う位置の型エラーが先に出ることがある。
前方参照(k20forward、fwdvar、fwdeff)と、再帰群の中の自己参照(k09recfull)がその例である。
使う位置の型変数が決まらないまま一般化されるときは、使う位置ではエラーにならず、宣言の位置で報告する(fwdgen):

  $ cat > fwdgen.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let k(v) = g(v)
  > let g[A: Fu](x: A): Int32 @ {} = 1
  > KEL
  $ diktor fwdgen.kel; echo "exit: $?"
  ! fwdgen.kel:3:5: 型エラー: 型パラメータ A に Fu 制約を付けられません(クラス Fu は [_] Type のクラスですが、A のカインドは Type です)
  exit: 1

  $ cat > k20forward.kel <<'KEL'
  > let m() = f({a = 1, b = 2})
  > let f[R: Show](x: {a: Int32 extends R}): Int32 @ {} = x.a
  > echoln("ok")
  > KEL
  $ diktor k20forward.kel; echo "exit: $?"
  ! k20forward.kel:1:13: 型エラー: クラス Show は Type のクラスですが、{b[_A]} に要求されました
  exit: 1

  $ cat > fwdvar.kel <<'KEL'
  > let a() = f(#A(1))
  > let f[R: Show](v: #A(Int32) | R): Int32 @ {} = 1
  > KEL
  $ diktor fwdvar.kel; echo "exit: $?"
  ! fwdvar.kel:1:11: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1
  $ cat > fwdeff.kel <<'KEL'
  > let m() = f(fn() => 1)
  > let f[R: Show](x: () => Int32 @ R): Int32 @ {} = 1
  > KEL
  $ diktor fwdeff.kel; echo "exit: $?"
  ! fwdeff.kel:1:11: 型エラー: 曖昧な制約: Show を満たす型が決まりません(結果の型に現れない型変数です。注釈で型を決めてください)
  exit: 1

  $ cat > k09recfull.kel <<'KEL'
  > let rec f[E: Show](n: Int32, g: () => Int32 @ E): Int32 @ E = if n == 0 then g() else f(n - 1, g)
  > echoln("ok")
  > KEL
  $ diktor k09recfull.kel; echo "exit: $?"
  ! k09recfull.kel:1:87: 型エラー: クラス Show は Type のクラスですが、ς1 に要求されました
  exit: 1

カインドの合う制約は受理する。リージョン変数のカインドは Type なので、制約を付けられる(k31okregion):

  $ cat > k30okhk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > let f[F: Fu, A](x: F[A]): F[A] = x
  > let g[F[_]: Fu, A](x: F[A]): F[A] = x
  > echoln("ok")
  > KEL
  $ diktor k30okhk.kel; echo "exit: $?"
  ok
  exit: 0
  $ cat > k31okregion.kel <<'KEL'
  > type class C[h] { val c: () => Int32 @ {Heap[h]} }
  > let f[h: C](r: Ref[h, Int32]): Int32 @ Heap[h] = c()
  > let g[h: Show](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > echoln("ok")
  > KEL
  $ diktor k31okregion.kel; echo "exit: $?"
  ok
  exit: 0
  $ cat > k32okpremise.kel <<'KEL'
  > newtype W[E] = W(() => Int32 @ E)
  > type instance [E] Show[W[_]] { let show(x) = "w" }
  > echoln(show(W(fn() => 1)))
  > KEL
  $ diktor k32okpremise.kel; echo "exit: $?"
  w
  exit: 0
  $ cat > k33okpremisehk.kel <<'KEL'
  > type class Fu[F[_]] { val mp[A, B]: (F[A], (A) => B) => F[B] }
  > newtype H[F[_]] = MkH(F[Int32])
  > type instance [F: Fu] Show[H[_]] { let show(x) = "w" }
  > echoln("ok")
  > KEL
  $ diktor k33okpremisehk.kel; echo "exit: $?"
  ok
  exit: 0
  $ cat > k34okmixed.kel <<'KEL'
  > let f[A: Show, E](x: A, g: () => Int32 @ E): String @ E = show(x) + show(g())
  > echoln(f("a", fn() => 1))
  > KEL
  $ diktor k34okmixed.kel; echo "exit: $?"
  a1
  exit: 0

対話的な実行では、この誤りの後も次の入力を受け付ける:

  $ diktor --repl <<'EOF2'
  > let f[R: Show](x: {a: Int32 extends R}): Int32 = x.a
  > let g[E: Show](h: () => Int32 @ E): Int32 = { let h2: () => Int32 @ E = h; 1 }
  > 1 + 1
  > EOF2
  ! <stdin>:1:5: 型エラー: 型パラメータ R に Show 制約を付けられません(クラス Show は Type のクラスですが、R のカインドは Row です)
  ! <stdin>:2:5: 型エラー: 型パラメータ E に Show 制約を付けられません(クラス Show は Type のクラスですが、E のカインドは Row です)
  _ : Int32 = 2
