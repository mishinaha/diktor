行を書く位置と、行を書けない位置の検査である(LangSpec §3.2、§3.3、§13.1、§14.1)。

Heap は、リージョンを表すカインド Type の型引数を 1 個取る。行は渡せない。
同じ型パラメータを Heap の引数と行の両方に使うこともできない:

  $ cat > heaprow.kel <<'KEL'
  > type R: EffectRow = {Print}
  > let a(): Unit @ Heap[R] = ()
  > KEL
  $ diktor heaprow.kel
  ! heaprow.kel:2:22: 型エラー: エフェクト Heap の型引数のカインドが Type ではありません: {Print} :: Row
  [1]
  $ cat > heapbrace.kel <<'KEL'
  > type R: EffectRow = {Print}
  > let a(x: () => Unit @ {Heap[R], Console}): Unit = ()
  > KEL
  $ diktor heapbrace.kel
  ! heapbrace.kel:2:29: 型エラー: エフェクト Heap の型引数のカインドが Type ではありません: {Print} :: Row
  [1]
  $ cat > heapvar.kel <<'KEL'
  > let f[E](g: () => Unit @ E, h: () => Unit @ Heap[E]): Unit = ()
  > KEL
  $ diktor heapvar.kel
  ! heapvar.kel:1:50: 型エラー: エフェクト Heap の型引数のカインドが Type ではありません: ς1 :: Row
  [1]
  $ cat > heapnt.kel <<'KEL'
  > newtype Bx[R] = Bx(() => Unit @ R, () => Unit @ Heap[R])
  > KEL
  $ diktor heapnt.kel
  ! heapnt.kel:1:54: 型エラー: エフェクト Heap の型引数のカインドが Type ではありません: R1 :: Row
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

リージョンが Unit のときも、表示は引数を省かない。省くと、表示した型を注釈に書けない:

  $ cat > heapunit.kel <<'KEL'
  > let f(r: Ref[Unit, Int32]) = Ref.get(r)
  > let g(r: Ref[Unit, Int32]): Int32 @ {Heap[{}]} = Ref.get(r)
  > KEL
  $ diktor --type-check heapunit.kel
  f : (Ref[{}, Int32]) => Int32 @ {Heap[{}] extends R1}
  g : (Ref[{}, Int32]) => Int32 @ {Heap[{}]}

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

リージョンの型パラメータと、値の型を書いた Heap[Int32] は、型検査に通る:

  $ cat > heapok.kel <<'KEL'
  > let get[h](r: Ref[h, Int32]): Int32 @ Heap[h] = Ref.get(r)
  > let g(x: () => Unit @ Heap[Int32]): Int32 = 1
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
  > type W[E]: EffectRow = {Print extends E}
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
  > type W[E]: EffectRow = E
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

エフェクト行の extends の右には書ける。行を取る型パラメータは、どちらの位置にも書ける。
同じ名前の型パラメータがあれば、名前は型パラメータを指す:

  $ cat > rowok.kel <<'KEL'
  > type O: EffectRow = {Console}
  > let f(x: Int32): Int32 @ {Print extends O} = x
  > type Open[R] = #A | R
  > let g(x: Open[{}]): Int32 = x match { case #A => 1 }
  > let h[O](x: {a: Int32 extends O}, y: #A | O): Int32 = x.a
  > type Id[A] = A
  > type V[R] = #A | Id[R]
  > let i(x: V[{}]): Int32 = x match { case #A => 2 }
  > echoln(show(g(#A) + h({a = 3, b = 4}, #A) + i(#A)))
  > KEL
  $ diktor rowok.kel
  6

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
