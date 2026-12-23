型を表示するとき、型変数の名前には、プログラムが宣言した型、型エイリアス、エフェクト、型クラスの名前と
同じ綴りを使わない(LangSpec §3.2)。候補の並び(A、B、…、E、A1、…。F、G、H、F1、…。R1、R2、…)を
前から見て、宣言された綴りを飛ばす。表示に現れる名前のうち、宣言と同じ綴りのものは、その宣言を指す。

## newtype

id の型変数は A を避けて B になる。only の A は名目型である。
宣言が束縛より後ろにあっても避けるので、newtype A より前の id も B と表示する:

  $ cat > sn_newtype.kel <<'EOF'
  > let id[T](x: T): T = x
  > newtype A = MkA
  > let only(x: A): A = x
  > let fixed[T](x: T): A = MkA
  > let pair[T, U](x: T, y: U): (U, A, T) = (y, MkA, x)
  > EOF
  $ diktor --type-check sn_newtype.kel
  id : (B) => B
  only : (A) => A
  fixed : (B) => A
  pair : (B, C) => (C, A, B)

飛ばした候補は使わないまま、番号は先へ進む。プールを使い切った後の名前(A1、B1、…)も、宣言された綴りを飛ばす。
型構成子の変数の名前(F、G、H)も同じである:

  $ cat > sn_pool.kel <<'EOF'
  > newtype A1 = MkA1
  > newtype F[X] = MkF(X)
  > newtype B = MkB
  > let six[T1, T2, T3, T4, T5, T6](a: T1, b: T2, c: T3, d: T4, e: T5, f: T6): (T1, T2, T3, T4, T5, T6) = (a, b, c, d, e, f)
  > let g[M[_], X](x: M[X]): M[X] = x
  > let gf[M[_], X](x: M[X], y: F[X]): M[X] = x
  > EOF
  $ diktor --type-check sn_pool.kel
  six : (A, C, D, E, B1, C1) => (A, C, D, E, B1, C1)
  g : (G[A]) => G[A]
  gf : (G[A], F[A]) => G[A]

行変数の名前(R1、R2、…)も、宣言された綴りを飛ばす:

  $ cat > sn_row.kel <<'EOF'
  > newtype R1 = MkR1
  > newtype R3 = MkR3
  > let keep[R: RecordRow](r: {x: R1 extends R}): {x: R1 extends R} = r
  > let two[R: RecordRow, S: RecordRow](r: {x: R3 extends R}, s: {y: Int32 extends S}): ({x: R3 extends R}, {y: Int32 extends S}) = (r, s)
  > EOF
  $ diktor --type-check sn_row.kel
  keep : ({x: R1 extends R2}) => {x: R1 extends R2}
  two : ({x: R3 extends R2}, {y: Int32 extends R4}) => ({x: R3 extends R2}, {y: Int32 extends R4})

## 型エイリアス

型エイリアスの名前は、展開されて表示に現れなくても避ける。
Type のエイリアス、型構成子のエイリアス、レコード型のエイリアス、EffectRow のエイリアスのどれも同じである:

  $ cat > sn_alias.kel <<'EOF'
  > type A = Int32
  > type F[X] = List[X]
  > type R1 = {y: Int32}
  > type R2: EffectRow = {}
  > let id[T](x: T): T = x
  > let b: (A) => A = id
  > let g[M[_], X](x: M[X]): M[X] = x
  > let g2: (F[Int32]) => F[Int32] = g
  > let keep[R: RecordRow](r: {x: Int32 extends R}): {x: Int32 extends R} = r
  > let keep2: ({x: Int32 extends R1}) => {x: Int32 extends R1} = keep
  > let ap[E](f: () => Unit @ E): Unit @ E = f()
  > let ap2: (() => {} @ R2) => {} @ R2 = ap
  > EOF
  $ diktor --type-check sn_alias.kel
  id : (B) => B
  b : (Int32) => Int32
  g : (G[B]) => G[B]
  g2 : (List[Int32]) => List[Int32]
  keep : ({x: Int32 extends R3}) => {x: Int32 extends R3}
  keep2 : ({x: Int32, y: Int32}) => {x: Int32, y: Int32}
  ap : (() => {} @ R3) => {} @ R3
  ap2 : (() => {} @ {}) => {} @ {}

## エフェクト

エフェクトの名前も避ける。行変数は R1 を避け、Type の変数は A を避ける:

  $ cat > sn_effect.kel <<'EOF'
  > effect A = { opa: () => Unit }
  > effect R1 = { opr: () => Unit }
  > let j[T](x: T): T = x
  > let ap[E](f: () => Unit @ E): Unit @ E = f()
  > let lab(f: () => Unit @ {A, R1}): Unit @ {A, R1} = f()
  > let more[E](f: () => Unit @ {R1 extends E}): Unit @ {R1 extends E} = f()
  > EOF
  $ diktor --type-check sn_effect.kel
  j : (B) => B
  ap : (() => {} @ R2) => {} @ R2
  lab : (() => {} @ {A, R1}) => {} @ {A, R1}
  more : (() => {} @ {R1 extends R2}) => {} @ {R1 extends R2}

## 型クラス

型クラスの名前は型の名前空間に入らないが、制約の表示に現れるので避ける。
newtype と型クラスが同じ名前のときも同じである:

  $ cat > sn_class.kel <<'EOF'
  > type class A[T] { val m: (T) => T }
  > newtype B = MkB
  > type class B[T] { val n: (T) => T }
  > let j[T](x: T): T = x
  > let k[T: A](x: T): T = A.m(x)
  > let l[T: B, U: A](x: T, y: B, z: U): T = B.n(x)
  > EOF
  $ diktor --type-check sn_class.kel
  j : (C) => C
  k : [C: A] (C) => C
  l : [C: B, D: A] (C, B, D) => C

## module の中の型

module の中の宣言 M.T は、M と T の両方の綴りを避ける。
module C の中では D と書けば C.D を指し、module と同じ名前の型 A.A は、module の外でも A と書けば指せる。
型も型エイリアスも宣言しない module の名前(F)は避けない:

  $ cat > sn_module.kel <<'EOF'
  > module A {
  >   pub newtype A = MkA
  >   pub let id[T](x: T): T = x
  > }
  > module C {
  >   pub newtype D = MkD
  >   pub type H[X] = List[X]
  >   pub let id[T](x: T): T = x
  >   pub let only(x: D): D = x
  >   pub let back: (D) => D = id
  > }
  > module F {
  >   pub let v: Int32 = 1
  > }
  > let j[T](x: T): T = x
  > let only(x: A): A = x
  > let three[T, U, V](x: T, y: U, z: V): (T, U, V) = (x, y, z)
  > let g[M[_], N[_], O[_], X](x: M[X], y: N[X], z: O[X]): M[X] = x
  > EOF
  $ diktor --type-check sn_module.kel
  A.id : (B) => B @ {}
  C.id : (B) => B @ {}
  C.only : (C.D) => C.D @ {}
  C.back : (C.D) => C.D @ {}
  F.v : Int32
  j : (B) => B
  only : (A.A) => A.A
  three : (B, E, A1) => (B, E, A1)
  g : (F[B], G[B], F1[B]) => F[B]

## 診断の中の型

診断が並べる 2 つの型にも、弱い型変数(_ の後ろの部分)にも、同じ規則を当てる。
宣言が診断の位置より後ろにあっても避ける。スコーレム定数の ς は変わらない:

  $ cat > sn_diag1.kel <<'EOF'
  > newtype A = MkA
  > newtype R1 = MkR
  > let f[T](x: T): T = x
  > let a: Int32 = f
  > EOF
  $ diktor --type-check sn_diag1.kel
  f : (B) => B
  ! sn_diag1.kel:4:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と (_B) => _B)
  [1]
  $ cat > sn_diag2.kel <<'EOF'
  > let f[T](x: T): T = x
  > let p: (A) => Int32 = (f, f)
  > newtype A = MkA
  > newtype B = MkB
  > EOF
  $ diktor --type-check sn_diag2.kel
  f : (C) => C
  ! sn_diag2.kel:2:5: 型エラー: 注釈された型を満たしません(型が一致しません: (A) => Int32 と ((_C) => _C, (_D) => _D))
  [1]
  $ cat > sn_diag3.kel <<'EOF'
  > newtype A = MkA
  > let bad[T](x: T): A = x
  > EOF
  $ diktor --type-check sn_diag3.kel
  ! sn_diag3.kel:2:5: 型エラー: 注釈された返り値型を満たしません(スコープ付きの型が一致しません: A と ς1)
  [1]
  $ cat > sn_diag4.kel <<'EOF'
  > newtype R1 = MkR
  > let r = { let f = fn(x) => x.lab; f }
  > let bad: Int32 = r
  > EOF
  $ diktor --type-check sn_diag4.kel
  r : ({lab: _A extends _R2}) => _A
  ! sn_diag4.kel:3:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と ({lab: _A extends _R2}) => _A)
  [1]

宣言を登録するパスの診断も、同じファイルの後ろの宣言の名前を避ける。
Holder の型パラメータ F と E は、表示では G[B] になる:

  $ cat > sn_diag5.kel <<'EOF'
  > newtype Callback[E: EffectRow] = Callback(() => Unit @ E)
  > newtype Holder[F[_], E] = Holder(Callback[F[E]])
  > newtype A = MkA
  > newtype F[X] = MkF(X)
  > EOF
  $ diktor --type-check sn_diag5.kel
  ! sn_diag5.kel:2:34: 型エラー: 型構成子 Callback の第1引数のカインドが一致しません: EffectRow を期待しましたが G[B] は Type です
  [1]

## import

避けるのは、プログラムを構成するすべてのファイルが宣言する名前である。
import していない名前(M.B、C)も、pub でない名前(D)も避ける。
`from "./lib" import M.A` で持ち込んだ型は A と書けるが、表示は M.A である:

  $ mkdir sn_imp
  $ cat > sn_imp/lib.kel <<'EOF'
  > pub module M {
  >   pub newtype A = MkA
  >   pub newtype B = MkB
  > }
  > pub newtype C = MkC
  > newtype D = MkD
  > pub let mk(): M.A = M.MkA
  > pub let same[T](x: T): T = x
  > EOF
  $ printf '%s\n' 'from "./lib" import { M.A, mk, same }' 'let only(x: A): A = x' 'let id[T](x: T): T = x' 'let three[T, U, V](x: T, y: U, z: V): (T, U, V) = (x, y, z)' 'let s = same' > sn_imp/main.kel
  $ diktor --type-check sn_imp/main.kel
  only : (M.A) => M.A
  id : (E) => E
  three : (E, A1, B1) => (E, A1, B1)
  s : (E) => E

import される側のファイルの診断も、import する側のファイルが宣言する名前を避ける:

  $ cat > sn_imp/dep.kel <<'EOF'
  > pub let f[T](x: T): T = x
  > pub let bad: Int32 = f
  > EOF
  $ printf '%s\n' 'from "./dep" import f' 'newtype A = MkA' > sn_imp/usedep.kel
  $ diktor --type-check sn_imp/usedep.kel
  ! sn_imp/dep.kel:2:9: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と (_B) => _B)
  [1]
  $ diktor --type-check sn_imp/dep.kel
  f : (A) => A @ {}
  ! sn_imp/dep.kel:2:9: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と (_A) => _A)
  [1]

コマンド行に複数のファイルを渡したときも、すべてのファイルの名前を避ける:

  $ printf '%s\n' 'newtype A = MkA' > sn_two1.kel
  $ printf '%s\n' 'let id2[T, U](x: T, y: U): T = x' 'newtype B = MkB' > sn_two2.kel
  $ diktor --type-check sn_two1.kel sn_two2.kel
  id2 : (C, D) => C
  $ diktor --type-check sn_two2.kel sn_two1.kel
  id2 : (C, D) => C

## --prelude

差し替えたプレリュードが宣言する名前も避ける:

  $ cat > sn_pre.kel <<'EOF'
  > pub newtype A = MkA
  > pub type Unit = {}
  > EOF
  $ printf '%s\n' 'let id[T](x: T): T = x' 'let only(x: A): A = x' > sn_usepre.kel
  $ diktor --prelude sn_pre.kel --type-check sn_usepre.kel
  id : (B) => B
  only : (A) => A

プレリュードの診断も、利用者のファイルが宣言する名前を避ける:

  $ cat > sn_pre1.kel <<'EOF'
  > let idp[T](x: T): T = x
  > let bad: Int32 = idp
  > EOF
  $ printf '%s\n' 'newtype A = MkA' 'let z = 1' > sn_up1.kel
  $ diktor --prelude sn_pre1.kel --type-check sn_up1.kel
  ! sn_pre1.kel:2:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と (_B) => _B)
  [1]
  $ printf '%s\n' 'let z = 1' > sn_up2.kel
  $ diktor --prelude sn_pre1.kel --type-check sn_up2.kel
  ! sn_pre1.kel:2:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と (_A) => _A)
  [1]

## 対話的な実行

対話的な実行では、それまでに受理した入力と、表示する入力自身の宣言の名前を避ける。
newtype A を受理する前の表示は A を使い、受理した後は使わない。
3 つ目の入力は、自身が宣言する C を避ける:

  $ diktor --repl <<'EOF2'
  > let id[T](x: T): T = x
  > fn(x) => x
  > newtype C = MkC; let three[T, U, V](x: T, y: U, z: V): (T, U, V) = (x, y, z)
  > newtype A = MkA
  > id
  > let only(x: A): A = x
  > fn(x) => x
  > three
  > EOF2
  id : (A) => A = <fn>
  _ : (_A) => _A = <fn>
  three : (A, B, D) => (A, B, D) = <fn>
  _ : (_B) => _B = <fn>
  only : (A) => A = <fn>
  _ : (_B) => _B = <fn>
  _ : (_B, _D, _E) => (_B, _D, _E) = <fn>

受理しなかった入力の宣言は、避ける名前に入らない。
newtype B を宣言した入力は型エラーになるので、その前後で表示は変わらない。
:reset の後は、プレリュードの宣言だけを避ける:

  $ diktor --repl <<'EOF2'
  > newtype A = MkA
  > let pair[T, U](x: T, y: U): (T, U) = (x, y)
  > pair
  > newtype B = MkB; let bad: Int32 = "s"
  > pair
  > fn(x, y) => (x, y)
  > newtype B = MkB
  > pair
  > :reset
  > fn(x, y) => (x, y)
  > EOF2
  pair : (B, C) => (B, C) = <fn>
  _ : (_B, _C) => (_B, _C) = <fn>
  ! <stdin>:4:22: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と String)
  _ : (_B, _C) => (_B, _C) = <fn>
  _ : (_B, _C) => (_B, _C) = <fn>
  _ : (_C, _D) => (_C, _D) = <fn>
  _ : (_A, _B) => (_A, _B) = <fn>

## ヴァリアントの行、リージョン、型構成子の変数

ヴァリアントの行の変数も、レコードの行やエフェクトの行と同じ並び(R1、R2、…)から名前を採り、
newtype、エフェクト、型クラスのどの宣言の綴りも飛ばす。
リージョンの変数の名前(h)は小文字なので、宣言と重ならない:

  $ cat > sn_variant.kel <<'EOF'
  > newtype R1 = MkR1
  > effect R2 = { opr: () => Unit }
  > type class R3[T] { val m: (T) => T }
  > let v[Q: VariantRow](x: #A | #B(R1) | Q): #A | #B(R1) | Q = x
  > let h[r: Region](x: Ref[r, Int32]): Ref[r, Int32] = x
  > EOF
  $ diktor --type-check sn_variant.kel
  v : (#A | #B(R1) | R4) => #A | #B(R1) | R4
  h : (Ref[h, Int32]) => Ref[h, Int32]

型構成子の変数の名前(F、G、H、F1、…)は、型クラス、エフェクト、module の中の型エイリアスと、
その module の名前の綴りを飛ばす。F、G、H と H1 が宣言されているので、3 つの変数は F1、G1、F2 になる:

  $ cat > sn_ctor.kel <<'EOF'
  > type class F[T] { val m: (T) => T }
  > effect G = { opg: () => Unit }
  > module H1 {
  >   pub type H = Int32
  > }
  > let g[M[_], N[_], O[_], X](x: M[X], y: N[X], z: O[X]): M[X] = x
  > let k[M[_], X: F](x: M[X]): M[X] = x
  > EOF
  $ diktor --type-check sn_ctor.kel
  g : (F1[A], G1[A], F2[A]) => F1[A]
  k : [A: F] (F1[A]) => F1[A]

## import していないファイルの型クラスとエフェクト

import していない型クラス(A)とエフェクト(B、R1)も、pub でない型クラス(C)も避ける:

  $ mkdir sn_far
  $ cat > sn_far/lib.kel <<'EOF'
  > pub type class A[T] { val m: (T) => T }
  > pub effect B = { opb: () => Unit }
  > type class C[T] { val n: (T) => T }
  > effect R1 = { opr: () => Unit }
  > pub let one: Int32 = 1
  > EOF
  $ printf '%s\n' 'from "./lib" import one' 'let id[T](x: T): T = x' 'let ap[E](f: () => Unit @ E): Unit @ E = f()' 'let bad: Int32 = id' > sn_far/main.kel
  $ diktor --type-check sn_far/main.kel
  id : (D) => D
  ap : (() => {} @ R2) => {} @ R2
  ! sn_far/main.kel:4:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と (_D) => _D)
  [1]

## 対話的な実行での型クラスとエフェクト

対話的な実行でも、入力が宣言した型クラスとエフェクトの名前を避ける:

  $ diktor --repl <<'EOF2'
  > type class A[T] { val m: (T) => T }; let k[T: A](x: T): T = A.m(x)
  > effect B = { opb: () => Unit }; effect R1 = { opr: () => Unit }
  > let ap[E](f: () => Unit @ E): Unit @ E = f()
  > fn(x, y) => (x, y)
  > EOF2
  k : [B: A] (B) => B = <fn>
  ap : (() => {} @ R2) => {} @ R2 = <fn>
  _ : (_C, _D) => (_C, _D) = <fn>
