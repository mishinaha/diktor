module の可視性検査のテストである。検査するのは module の境界だけである。
複数のファイルは 1 つのプログラムに連結するので、ファイルの境界は検査しない。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

pub でない let を module の外から修飾名で参照すると拒否する。型を表示する行は、エラーの前に宣言の順に出力する:

  $ cat > vis1.kel <<'KEL'
  > module M {
  >   pub let f(x: Int32): Int32 = x
  >   let g(x: Int32): Int32 = x
  > }
  > echoln(show(M.g(1)))
  > KEL
  $ diktor --type-check vis1.kel
  M.f : (Int32) => Int32 @ {}
  M.g : (Int32) => Int32
  ! vis1.kel:5:13: 型エラー: M.g は module M の外からは参照できません(pub を付けてください)
  [1]

pub の let は module の外から呼べる:

  $ cat > vis2.kel <<'KEL'
  > module M { pub let f(x: Int32): Int32 = x }
  > echoln(show(M.f(41) + 1))
  > KEL
  $ diktor vis2.kel
  42

pub でない型を module の外から修飾名で参照すると拒否する:

  $ cat > vis3.kel <<'KEL'
  > module M { newtype Priv = P(Int32) }
  > let u(x: M.Priv): Int32 = 0
  > KEL
  $ diktor --type-check vis3.kel
  ! vis3.kel:2:10: 型エラー: 型 M.Priv は module M の外からは参照できません(pub を付けてください)
  [1]

module の中の型は、外からは非修飾名では見えない。pub でない名前は修飾の候補としても
案内しない(案内に従っても可視性のエラーになるだけだからである):

  $ cat > vis4.kel <<'KEL'
  > module M { newtype Priv = P(Int32) }
  > let u(x: Priv): Int32 = 0
  > KEL
  $ diktor --type-check vis4.kel
  ! vis4.kel:2:10: 型エラー: 未知の型: Priv
  [1]

pub の型なら、修飾の候補として案内する:

  $ cat > vis4b.kel <<'KEL'
  > module M { pub newtype Pub = P(Int32) }
  > let u(x: Pub): Int32 = 0
  > KEL
  $ diktor --type-check vis4b.kel
  ! vis4b.kel:2:10: 型エラー: 未知の型: Pub(M.Pub と修飾してください)
  [1]

引数付きの型を修飾せずに書いたときも、vis4b と同じく pub の型を候補として案内する。
vis4c は pub の newtype の V[A]、vis4e は pub の Type エイリアスの T[A] で、どちらも修飾を案内する。
vis4d は pub でない newtype で、案内は付かない:

  $ printf 'module M { pub newtype V[A] = V(A) }\nlet u(x: V[Int32]): Int32 = 0\n' > vis4c.kel
  $ diktor --type-check vis4c.kel
  ! vis4c.kel:2:10: 型エラー: 未知の型: V(M.V と修飾してください)
  [1]
  $ printf 'module M { newtype V[A] = V(A) }\nlet u(x: V[Int32]): Int32 = 0\n' > vis4d.kel
  $ diktor --type-check vis4d.kel
  ! vis4d.kel:2:10: 型エラー: 未知の型: V
  [1]
  $ printf 'module M { pub type T[A] = (A, A) }\nlet u(x: T[Int32]): Int32 = 0\n' > vis4e.kel
  $ diktor --type-check vis4e.kel
  ! vis4e.kel:2:10: 型エラー: 未知の型: T(M.T と修飾してください)
  [1]

pub でない newtype のコンストラクタは module の外から使えない。コンストラクタの
可視性は、それが属する newtype の pub に従う:

  $ cat > vis5.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   pub let mk(n: Int32): Priv = P(n)
  > }
  > let x = P(1)
  > KEL
  $ diktor --type-check vis5.kel
  M.mk : (Int32) => M.Priv @ {}
  ! vis5.kel:5:9: 型エラー: コンストラクタ P は module M の外からは参照できません(newtype M.Priv に pub を付けてください)
  [1]

コンパニオン型(module 名と同名の pub 型)は module 名で参照できる(sample.kel §13)。
トップレベルのスコープに残る別名は、これだけである:

  $ cat > vis6.kel <<'KEL'
  > module Big {
  >   pub newtype Big = Small(Int32)
  >   pub let mk(n: Int32): Big = Small(n)
  > }
  > type MyBig = Big
  > let v(): MyBig = Big.mk(1)
  > KEL
  $ diktor --type-check vis6.kel
  Big.mk : (Int32) => Big.Big @ {}
  v : () => Big.Big

module の中では、pub でない名前を修飾名でも非修飾名でも参照できる(実行結果も一致する):

  $ cat > vis7.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   let helper(x: Priv): Int32 = x match { case P(n) => n }
  >   pub let go(n: Int32): Int32 = M.helper(P(n)) + 1
  > }
  > echoln(show(M.go(1)))
  > KEL
  $ diktor vis7.kel
  2

  $ cat > vis8.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   let helper(x: Priv): Int32 = x match { case P(n) => n }
  >   pub let go(n: Int32): Int32 = helper(P(n)) + 1
  > }
  > echoln(show(M.go(1)))
  > KEL
  $ diktor vis8.kel
  2

module の中の型エイリアスにも可視性の検査を適用する。pub のエイリアスは、module の外から
M.A の形の修飾名で参照できる:

  $ cat > vis9.kel <<'KEL'
  > module M { type A = Int32 }
  > let f(x: M.A): Int32 = x
  > KEL
  $ diktor --type-check vis9.kel
  ! vis9.kel:2:10: 型エラー: 型 M.A は module M の外からは参照できません(pub を付けてください)
  [1]

  $ cat > vis11.kel <<'KEL'
  > module M { pub type Pair[A] = (A, A) }
  > let f(x: M.Pair[Int32]): Int32 = x._0 + x._1
  > echoln(show(f((20, 22))))
  > KEL
  $ diktor vis11.kel
  42

pub のエイリアスの本体は、宣言のスコープで展開する。pub でない型を指す
pub のエイリアスは、module の作者がその型を外へ見せると決めたものとして扱う:

  $ cat > vis10.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   pub type Pub = Priv
  > }
  > let f(x: M.Pub): Int32 = 1
  > KEL
  $ diktor --type-check vis10.kel
  f : (M.Priv) => Int32

module の中で宣言した EffectRow エイリアスは、同じ module の中では修飾せずに、
@ の後ろ、行の要素、extends の右、行を取る型引数、EffectRow エイリアスの右辺に
書ける。どの位置でも W は Print を含む行を表し、@ の後ろに W を書いた関数は
実行もできる:

  $ cat > visrow1.kel <<'KEL'
  > newtype Cb[E: EffectRow] = Cb(() => Unit @ E)
  > module M {
  >   pub type W: EffectRow = {Print}
  >   type V: EffectRow = W
  >   let at(x: Int32): Int32 @ W = x
  >   let elem(x: Int32): Int32 @ {W, Console} = x
  >   let tail(x: Int32): Int32 @ {Console extends W} = x
  >   let arg(c: Cb[W]): Int32 = 0
  >   let rhs(x: Int32): Int32 @ V = x
  >   pub let say(s: String): Unit @ W = perform print(s + "\n")
  > }
  > with_stdout(fn() => M.say("hi"))
  > KEL
  $ diktor --type-check visrow1.kel
  M.at : (Int32) => Int32 @ {Print}
  M.elem : (Int32) => Int32 @ {Print, Console}
  M.tail : (Int32) => Int32 @ {Console, Print}
  M.arg : (Cb[{Print}]) => Int32
  M.rhs : (Int32) => Int32 @ {Print}
  M.say : (String) => {} @ {Print}
  _ : {}
  $ diktor visrow1.kel
  hi

行の要素の位置には、修飾名 M.W も書ける。module の外からは pub のエイリアスだけを
書ける。pub でなければ可視性の検査でエラーになる:

  $ cat > visrow2.kel <<'KEL'
  > module M {
  >   pub type W: EffectRow = {Print}
  >   let f(x: Int32): Int32 @ {M.W, Console} = x
  > }
  > let g(x: Int32): Int32 @ {M.W, Console} = x
  > KEL
  $ diktor --type-check visrow2.kel
  M.f : (Int32) => Int32 @ {Print, Console}
  g : (Int32) => Int32 @ {Print, Console}
  $ printf 'module M { type W: EffectRow = {Print} }\nlet g(x: Int32): Int32 @ {M.W, Console} = x\n' > visrow3.kel
  $ diktor --type-check visrow3.kel
  ! visrow3.kel:2:26: 型エラー: 型 M.W は module M の外からは参照できません(pub を付けてください)
  [1]

module の外から、引数のない W を修飾せずに @ の後ろに書くと、未知のエフェクトとして
拒否する。pub の EffectRow エイリアスなら修飾を案内し、pub でなければ案内しない:

  $ printf 'module M { pub type W: EffectRow = {Print} }\nlet g(x: Int32): Int32 @ W = x\n' > visrow4.kel
  $ diktor --type-check visrow4.kel
  ! visrow4.kel:2:26: 型エラー: 未知のエフェクト: W(M.W と修飾してください)
  [1]
  $ printf 'module M { type W: EffectRow = {Print} }\nlet g(x: Int32): Int32 @ W = x\n' > visrow5.kel
  $ diktor --type-check visrow5.kel
  ! visrow5.kel:2:26: 型エラー: 未知のエフェクト: W
  [1]

引数付きの W[E] を、module の外から修飾せずに @ の後ろに書いたときも、未知のエフェクトとして
拒否する。visrow4b は pub の EffectRow エイリアスで、引数のない visrow4 と同じ案内が付く。
visrow5b は pub でないエイリアスで、案内は付かない。visrow4c は extends の右、visrow4d は
行を取る型引数の位置に書いた形で、どちらも visrow4b と同じ案内が付く。visrow4e は案内のとおり
M.W[Console] と修飾した形で、型検査に通る:

  $ printf 'module M { pub type W[E: EffectRow]: EffectRow = {Print extends E} }\nlet g(x: Int32): Int32 @ W[Console] = x\n' > visrow4b.kel
  $ diktor --type-check visrow4b.kel
  ! visrow4b.kel:2:26: 型エラー: 未知のエフェクト: W(M.W と修飾してください)
  [1]
  $ printf 'module M { type W[E: EffectRow]: EffectRow = {Print extends E} }\nlet g(x: Int32): Int32 @ W[Console] = x\n' > visrow5b.kel
  $ diktor --type-check visrow5b.kel
  ! visrow5b.kel:2:26: 型エラー: 未知のエフェクト: W
  [1]
  $ printf 'module M { pub type W[E: EffectRow]: EffectRow = {Print extends E} }\nlet g(x: Int32): Int32 @ {Console extends W[Print]} = x\n' > visrow4c.kel
  $ diktor --type-check visrow4c.kel
  ! visrow4c.kel:2:43: 型エラー: 未知のエフェクト: W(M.W と修飾してください)
  [1]
  $ printf 'module M { pub type W[E: EffectRow]: EffectRow = {Print extends E} }\nnewtype Cb[E: EffectRow] = Cb(() => Unit @ E)\nlet h(c: Cb[W[Console]]): Int32 = 0\n' > visrow4d.kel
  $ diktor --type-check visrow4d.kel
  ! visrow4d.kel:3:13: 型エラー: 未知のエフェクト: W(M.W と修飾してください)
  [1]
  $ printf 'module M { pub type W[E: EffectRow]: EffectRow = {Print extends E} }\nlet g(x: Int32): Int32 @ M.W[Console] = x\n' > visrow4e.kel
  $ diktor --type-check visrow4e.kel
  g : (Int32) => Int32 @ {Print, Console}

型の位置では、module の中の非修飾名は、同名のトップレベルの宣言ではなく module の宣言を指す。
エフェクト位置の EffectRow エイリアスも、型の位置の T と同じく module の W を指す。
module の外では、W も T もトップレベルの宣言を指す:

  $ cat > visrow6.kel <<'KEL'
  > type W: EffectRow = {Console}
  > type T = String
  > module M {
  >   pub type W: EffectRow = {Print}
  >   pub type T = Int32
  >   let f(x: T): T @ W = x
  > }
  > let g(x: T): T @ W = x
  > KEL
  $ diktor --type-check visrow6.kel
  M.f : (Int32) => Int32 @ {Print}
  g : (String) => String @ {Console}

プレリュードや組み込みのエフェクト(Console、Heap)と同名の EffectRow エイリアスを
module に宣言すると、module の中では、引数のない形も引数付きの形も、@ の後ろでも
行の要素でも、そのエイリアスを指す。module の外では、Console も Heap[E] も
元のエフェクトのままである。module の中からも、トップレベルのエイリアス Out を
経由すれば、元の Console を書ける(Out の本体はトップレベルのスコープで解釈する):

  $ cat > visrow7.kel <<'KEL'
  > type Out: EffectRow = {Console}
  > module M {
  >   pub type Console: EffectRow = {Print}
  >   pub type Heap[E: EffectRow]: EffectRow = {Print extends E}
  >   let f(x: Int32): Int32 @ Console = x
  >   let g(x: Int32): Int32 @ {Console} = x
  >   let h[E](x: Int32): Int32 @ Heap[E] = x
  >   let k[E](x: Int32): Int32 @ {Heap[E]} = x
  >   let o(x: Int32): Int32 @ Out = x
  > }
  > let m(x: Int32): Int32 @ Console = x
  > let n[E](x: Int32): Int32 @ Heap[E] = x
  > KEL
  $ diktor --type-check visrow7.kel
  M.f : (Int32) => Int32 @ {Print}
  M.g : (Int32) => Int32 @ {Print}
  M.h : (Int32) => Int32 @ {Print extends R1}
  M.k : (Int32) => Int32 @ {Print extends R1}
  M.o : (Int32) => Int32 @ {Console}
  m : (Int32) => Int32 @ {Console}
  n : (Int32) => Int32 @ {Heap[h]}

module の中でエフェクト名を EffectRow エイリアスで隠すと、エイリアスの本体に書いた
同じ名前もエイリアス自身を指すので、使う箇所がなくても、宣言を再帰として拒否する。
型の位置で、module の中に type T = (T, Int32) と書いたときと同じである:

  $ printf 'module M { pub type Console: EffectRow = {Console, Print} }\n' > visrow8.kel
  $ diktor --type-check visrow8.kel
  ! visrow8.kel:1:42: 型エラー: 型エイリアス M.Console が再帰しています(エイリアスは非再帰)
  [1]
  $ printf 'type T = String\nmodule N { pub type T = (T, Int32) }\n' > visrow9.kel
  $ diktor --type-check visrow9.kel
  ! visrow9.kel:2:26: 型エラー: 型エイリアス N.T が再帰しています(エイリアスは非再帰)
  [1]

エフェクト位置で module の宣言が同名の名前を隠すのは、その宣言が EffectRow エイリアスのときだけ
である。module の newtype や Type エイリアスがエフェクトと同名でも、module の中で
@ の後ろや行の要素に書いたその名前は、引数の有無によらず、エフェクトを指す:

  $ cat > visrow10.kel <<'KEL'
  > module M {
  >   pub newtype Console = MkC(Int32)
  >   type Print = Int32
  >   type Heap[A] = A
  >   let f(x: Int32): Int32 @ Console = x
  >   let g(x: Int32): Int32 @ {Print, Console} = x
  >   let h[H](x: Int32): Int32 @ Heap[H] = x
  >   let k[H](x: Int32): Int32 @ {Heap[H]} = x
  > }
  > KEL
  $ diktor --type-check visrow10.kel
  M.f : (Int32) => Int32 @ {Console}
  M.g : (Int32) => Int32 @ {Print, Console}
  M.h : (Int32) => Int32 @ {Heap[h]}
  M.k : (Int32) => Int32 @ {Heap[h]}
  $ cat > visrow10b.kel <<'KEL'
  > module N {
  >   pub newtype Heap[A] = MkH(A)
  >   type Console = Int32
  >   let f(x: Int32): Int32 @ Console = x
  >   let g(x: Int32): Int32 @ {Console, Print} = x
  >   let h[H](x: Int32): Int32 @ Heap[H] = x
  >   let k[H](x: Int32): Int32 @ {Heap[H]} = x
  > }
  > KEL
  $ diktor --type-check visrow10b.kel
  N.f : (Int32) => Int32 @ {Console}
  N.g : (Int32) => Int32 @ {Console, Print}
  N.h : (Int32) => Int32 @ {Heap[h]}
  N.k : (Int32) => Int32 @ {Heap[h]}

同じように、module の newtype や Type エイリアスは、同名のトップレベルの EffectRow
エイリアスも隠さない。module の中でエフェクト位置に書いたその名前は、引数の有無に
よらず、トップレベルのエイリアスを指す:

  $ cat > visrow11.kel <<'KEL'
  > type W: EffectRow = {Console}
  > type V[E: EffectRow]: EffectRow = {Print extends E}
  > module M {
  >   pub newtype W = MkW(Int32)
  >   type V[A] = A
  >   let f(x: Int32): Int32 @ W = x
  >   let g(x: Int32): Int32 @ {W, Print} = x
  >   let h[E](x: Int32): Int32 @ V[E] = x
  >   let k[E](x: Int32): Int32 @ {V[E], Console} = x
  > }
  > KEL
  $ diktor --type-check visrow11.kel
  M.f : (Int32) => Int32 @ {Console}
  M.g : (Int32) => Int32 @ {Console, Print}
  M.h : (Int32) => Int32 @ {Print extends R1}
  M.k : (Int32) => Int32 @ {Print, Console extends R1}
  $ cat > visrow11b.kel <<'KEL'
  > type W: EffectRow = {Console}
  > type V[E: EffectRow]: EffectRow = {Print extends E}
  > module N {
  >   pub newtype V[A] = MkV(A)
  >   type W = Int32
  >   let f(x: Int32): Int32 @ W = x
  >   let g(x: Int32): Int32 @ {W, Print} = x
  >   let h[E](x: Int32): Int32 @ V[E] = x
  >   let k[E](x: Int32): Int32 @ {V[E], Console} = x
  > }
  > KEL
  $ diktor --type-check visrow11b.kel
  N.f : (Int32) => Int32 @ {Console}
  N.g : (Int32) => Int32 @ {Console, Print}
  N.h : (Int32) => Int32 @ {Print extends R1}
  N.k : (Int32) => Int32 @ {Print, Console extends R1}

module の Type エイリアスと同名のエフェクトもトップレベルのエイリアスもなければ、
module の中で @ の後ろや行の要素に書いたその名前は、未知のエフェクトではなく、
Type エイリアスとして解決したうえで拒否する:

  $ printf 'module M {\n  type T = Int32\n  let f(x: Int32): Int32 @ T = x\n}\n' > visrow12.kel
  $ diktor --type-check visrow12.kel
  ! visrow12.kel:3:28: 型エラー: エフェクト位置に Type エイリアス T は使えません(: EffectRow を付けてください)
  [1]
  $ printf 'module M {\n  type T = Int32\n  let f(x: Int32): Int32 @ {T} = x\n}\n' > visrow13.kel
  $ diktor --type-check visrow13.kel
  ! visrow13.kel:3:28: 型エラー: エフェクト行に Type エイリアス T は置けません(: EffectRow を付けてください)
  [1]

EffectRow エイリアスのコンパニオンは、module の外から module 名だけで書ける。
pub でなければ可視性の検査でエラーになる:

  $ printf 'module W { pub type W: EffectRow = {Print} }\nlet f(x: Int32): Int32 @ {W, Console} = x\n' > visrow14.kel
  $ diktor --type-check visrow14.kel
  f : (Int32) => Int32 @ {Print, Console}
  $ printf 'module W { type W: EffectRow = {Print} }\nlet f(x: Int32): Int32 @ W = x\n' > visrow15.kel
  $ diktor --type-check visrow15.kel
  ! visrow15.kel:2:26: 型エラー: 型 W.W は module W の外からは参照できません(pub を付けてください)
  [1]

同じファイルの module の外から、Type エイリアスのコンパニオンを module 名だけで
書いた次の 4 つは、可視性のエラーではなく、Type エイリアスとして拒否する。
pub を付けてもエフェクト位置では使えないからである。
visrow16 は pub でない P を @ P と書き、visrow17 は @ {P} と書く。
visrow18 は pub でない P[A] を行の要素に {P[Int32], Console} と書き、
visrow19 は pub の P を @ P と書く。
EffectRow を付けたエイリアスが pub でなければ、visrow15 と同じ可視性のエラーになる:

  $ printf 'module P { type P = Int32 }\nlet f(x: Int32): Int32 @ P = x\n' > visrow16.kel
  $ diktor --type-check visrow16.kel
  ! visrow16.kel:2:26: 型エラー: エフェクト位置に Type エイリアス P は使えません(: EffectRow を付けてください)
  [1]
  $ printf 'module P { type P = Int32 }\nlet f(x: Int32): Int32 @ {P} = x\n' > visrow17.kel
  $ diktor --type-check visrow17.kel
  ! visrow17.kel:2:26: 型エラー: エフェクト行に Type エイリアス P は置けません(: EffectRow を付けてください)
  [1]
  $ printf 'module P { type P[A] = A }\nlet f(x: Int32): Int32 @ {P[Int32], Console} = x\n' > visrow18.kel
  $ diktor --type-check visrow18.kel
  ! visrow18.kel:2:26: 型エラー: エフェクト行に Type エイリアス P は置けません(: EffectRow を付けてください)
  [1]
  $ printf 'module P { pub type P = Int32 }\nlet f(x: Int32): Int32 @ P = x\n' > visrow19.kel
  $ diktor --type-check visrow19.kel
  ! visrow19.kel:2:26: 型エラー: エフェクト位置に Type エイリアス P は使えません(: EffectRow を付けてください)
  [1]

行の波括弧の中では、module で修飾した名前も、同じように Type エイリアスとして拒否する。
波括弧の外の修飾名 @ M.T は型の通常の検査を受けるので、pub でなければ可視性のエラーになる:

  $ printf 'module M { type T = Int32 }\nlet f(x: Int32): Int32 @ {M.T} = x\n' > visrow20.kel
  $ diktor --type-check visrow20.kel
  ! visrow20.kel:2:26: 型エラー: エフェクト行に Type エイリアス M.T は置けません(: EffectRow を付けてください)
  [1]
  $ printf 'module M { type T = Int32 }\nlet f(x: Int32): Int32 @ M.T = x\n' > visrow21.kel
  $ diktor --type-check visrow21.kel
  ! visrow21.kel:2:26: 型エラー: 型 M.T は module M の外からは参照できません(pub を付けてください)
  [1]

行の要素に引数なしで書いた名前が型パラメータを指すと、行変数の合成として拒否する。
visrow22〜25 では、名前 E は型パラメータ E を指し、同じ診断になる。
同名の Type エイリアスが visrow22 では同じ module にあり、visrow23 ではトップレベルにある。
同名の module の Type エイリアスのコンパニオンが visrow24 では pub で、visrow25 では pub でない:

  $ printf 'module M {\n  type E = Int32\n  let f[E](x: Int32): Int32 @ {E} = x\n}\n' > visrow22.kel
  $ diktor --type-check visrow22.kel
  ! visrow22.kel:3:31: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]
  $ printf 'type E = Int32\nlet f[E](x: Int32): Int32 @ {Print, E} = x\n' > visrow23.kel
  $ diktor --type-check visrow23.kel
  ! visrow23.kel:2:29: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]
  $ printf 'module E { pub type E = Int32 }\nlet f[E](x: Int32): Int32 @ {E} = x\n' > visrow24.kel
  $ diktor --type-check visrow24.kel
  ! visrow24.kel:2:29: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]
  $ printf 'module E { type E = Int32 }\nlet f[E](x: Int32): Int32 @ {E} = x\n' > visrow25.kel
  $ diktor --type-check visrow25.kel
  ! visrow25.kel:2:29: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]

型パラメータは、行の要素でも同名の EffectRow エイリアスを隠し、引数なしの要素は
行変数の合成として拒否する。visrow26 はエイリアスが同じ module にある形、visrow27 は
トップレベルにあって {Console, E} と書いた形、visrow28 は同名の module の pub でない
EffectRow エイリアスがコンパニオンになる形で、どれも同じ診断になる:

  $ printf 'module M {\n  type E: EffectRow = {Print}\n  let f[E](x: Int32): Int32 @ {E} = x\n}\n' > visrow26.kel
  $ diktor --type-check visrow26.kel
  ! visrow26.kel:3:31: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]
  $ printf 'type E: EffectRow = {Print}\nlet f[E](x: Int32): Int32 @ {Console, E} = x\n' > visrow27.kel
  $ diktor --type-check visrow27.kel
  ! visrow27.kel:2:29: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]
  $ printf 'module E { type E: EffectRow = {Print} }\nlet f[E](x: Int32): Int32 @ {E} = x\n' > visrow28.kel
  $ diktor --type-check visrow28.kel
  ! visrow28.kel:2:29: 型エラー: 行変数 E は extends の位置にのみ書けます
  [1]

@ E も型パラメータを指す。visrow26b は visrow26 の関数名を g にし、@ {E} を @ E にした形で、
返り値の型に行が付かない。visrow29 は同じ module の中で、型パラメータ E を持つ f の
@ E と、型パラメータを持たない g の @ {E} を並べた形で、g の @ {E} はエイリアスを指す:

  $ printf 'module M {\n  type E: EffectRow = {Print}\n  let g[E](x: Int32): Int32 @ E = x\n}\n' > visrow26b.kel
  $ diktor --type-check visrow26b.kel
  M.g : (Int32) => Int32
  $ printf 'module M {\n  type E: EffectRow = {Print}\n  let f[E](x: Int32): Int32 @ E = x\n  let g(x: Int32): Int32 @ {E} = x\n}\n' > visrow29.kel
  $ diktor --type-check visrow29.kel
  M.f : (Int32) => Int32
  M.g : (Int32) => Int32 @ {Print}

引数付きの要素でも、型パラメータは同名のエイリアスを隠す。visrow30 の {E[R]} は
エイリアス E[R] として解決されず、E という effect も宣言されていないので、未知のエフェクトになる:

  $ printf 'type E[R: EffectRow]: EffectRow = {Print extends R}\nlet f[E, R](x: Int32): Int32 @ {E[R]} = x\n' > visrow30.kel
  $ diktor --type-check visrow30.kel
  ! visrow30.kel:2:32: 型エラー: 未知のエフェクト: E
  [1]

module と同名のクラスを使って可視性の検査を回避する形は、宣言の時点で拒否する。修飾名 M.f が
クラス M のメソッド f と値環境で区別できないからである:

  $ cat > visc.kel <<'KEL'
  > module Vault {
  >   newtype Priv = P(Int32)
  >   pub let mk(n: Int32): Priv = P(n)
  >   let peek(p: Priv): Int32 = p match { case P(v) => v }
  > }
  > type class Vault[A] { val peek: (A) => A }
  > echoln(show(Vault.peek(Vault.mk(9))))
  > KEL
  $ diktor visc.kel
  ! visc.kel:4:3: 型エラー: module Vault の peek は型クラス Vault のメソッド peek と修飾名が衝突します(module か メソッドを改名してください)
  [1]

instance の対象の型にも可視性の検査を適用し、修飾名 M.T も書ける。検査しないと、
pub でない型に module の外からインスタンスを宣言でき、module 自身が宣言するはずの
インスタンスを外から先に宣言できてしまう:

  $ cat > visi.kel <<'KEL'
  > type class C[A] { val m: (A) => Int32 }
  > module M { newtype M = Mk(Int32) }
  > type instance C[M] { let m(x) = 777 }
  > KEL
  $ diktor --type-check visi.kel
  ! visi.kel:3:1: 型エラー: 型 M.M は module M の外からは参照できません(pub を付けてください)
  [1]

  $ cat > visq.kel <<'KEL'
  > type class C[A] { val m: (A) => Int32 }
  > module M {
  >   pub newtype T = Mk(Int32)
  >   pub let mk(n: Int32): T = Mk(n)
  > }
  > type instance C[M.T] { let m(x) = 42 }
  > echoln(show(C.m(M.mk(1))))
  > KEL
  $ diktor visq.kel
  42

コンパニオン型は既存の型と同名にできない。同名を許すと、module Foo を 1 行
追加するだけで、型名 Foo が newtype Foo の名目的な型を指さなくなる:

  $ cat > visk.kel <<'KEL'
  > newtype Foo = Wrap(Int32)
  > module Foo { pub type Foo = Int32 }
  > let use(x: Foo): Foo = x
  > KEL
  $ diktor --type-check visk.kel
  ! visk.kel:2:14: 型エラー: module Foo のコンパニオン型 Foo は既存の型 Foo と同名です(module 内の型とトップレベルの型は同名にできません)
  [1]
  $ printf 'module List { pub newtype List = L(Int32) }\necholn("x")\n' > visl.kel
  $ diktor --type-check visl.kel
  ! visl.kel:1:15: 型エラー: module List のコンパニオン型 List は既存の型 List と同名です(module 内の型とトップレベルの型は同名にできません)
  [1]

コンパニオン型は、プレリュードのエフェクト名(Console、Print)とも組み込みの
エフェクト名(Heap)とも同名にできない。型エイリアスでも newtype でも拒否する:

  $ printf 'module Console { pub type Console: EffectRow = {Print} }\n' > viske1.kel
  $ diktor --type-check viske1.kel
  ! viske1.kel:1:18: 型エラー: module Console のコンパニオン型 Console は既存のエフェクト Console と同名です(型とエフェクトは同名にできません)
  [1]
  $ printf 'module Print { pub newtype Print = P(Int32) }\n' > viske2.kel
  $ diktor --type-check viske2.kel
  ! viske2.kel:1:16: 型エラー: module Print のコンパニオン型 Print は既存のエフェクト Print と同名です(型とエフェクトは同名にできません)
  [1]
  $ printf 'module Heap { pub type Heap: EffectRow = {Print} }\n' > viske3.kel
  $ diktor --type-check viske3.kel
  ! viske3.kel:1:15: 型エラー: module Heap のコンパニオン型 Heap は既存のエフェクト Heap と同名です(型とエフェクトは同名にできません)
  [1]

module の中の値は、トップレベルのパターン束縛の束縛子と同じ名前でもよい。
module の中の a() は、その module が前に宣言した a を指し、型検査と実行は同じ宣言を選ぶ:

  $ cat > visp.kel <<'KEL'
  > module M {
  >   let a(): Int32 = 1
  >   pub let go(): Int32 = a()
  > }
  > let (a, b) = (fn() => 99, "x")
  > echoln(show(M.go()))
  > KEL
  $ diktor visp.kel
  1
  $ diktor --type-check visp.kel
  M.a : () => Int32
  M.go : () => Int32 @ {}
  _ : {}

newtype の型名とコンストラクタは可視性を共有する(§13)。pub なら両方を公開する。
型名だけを公開する構文はない。pub のエイリアスを使う例は visibility_alias.t にある:

  $ cat > vispub.kel <<'KEL'
  > module M {
  >   pub newtype Pub = Q(Int32)
  > }
  > let x = M.Q(1)
  > let y(v: M.Pub): Int32 = v match { case M.Q(n) => n }
  > KEL
  $ diktor --type-check vispub.kel
  x : M.Pub
  y : (M.Pub) => Int32

  $ printf 'module M { newtype Priv = P(Int32) }\nlet f(v: M.Priv): Int32 = 1\n' > vispriv.kel
  $ diktor --type-check vispriv.kel
  ! vispriv.kel:2:10: 型エラー: 型 M.Priv は module M の外からは参照できません(pub を付けてください)
  [1]

組み込みの修飾名と同じ名前は、module の宣言で作れない。診断は宣言の位置を
指す:

  $ cat > visbi.kel <<'KEL'
  > module MutableArray {
  >   pub let set[A](a: A, i: Int32, x: A): Unit = {}
  > }
  > KEL
  $ diktor --type-check visbi.kel
  ! visbi.kel:2:3: 型エラー: module MutableArray の set は組み込みの MutableArray.set と同名です(組み込みの名前は宣言できません)
  [1]
  $ printf 'module Ref { pub let new[A](x: A): Int32 = 0 }\n' > visbi2.kel
  $ diktor --type-check visbi2.kel
  ! visbi2.kel:1:14: 型エラー: module Ref の new は組み込みの Ref.new と同名です(組み込みの名前は宣言できません)
  [1]

module 名そのものは予約しない。組み込みにない名前を、同じ module 名の下に
追加する宣言は型検査に通る:

  $ printf 'module Array { pub let sum(a: Array[Int32]): Int32 = 0 }\n' > visbi3.kel
  $ diktor --type-check visbi3.kel
  Array.sum : (Array[Int32]) => Int32 @ {}
  $ printf 'module Ref { pub let swap[A](a: Ref[A, Int32]): Int32 = 0 }\n' > visbi4.kel
  $ diktor --type-check visbi4.kel
  Ref.swap : (Ref[h, Int32]) => Int32 @ {}

--prelude で差し替えたプレリュードの宣言も、ユーザのプログラムと同じように拒否する。
平坦化は in_prelude のフラグを立てる前に実行するので、プレリュードも検査を
免除されないからである(§11.42)。診断はプレリュードのファイルと位置を指す:

  $ printf 'module Ref { pub let new[A](x: A): Int32 = 0 }\n' > visbipre.kel
  $ printf 'let f(): Int32 = 0\n' > visbiuse.kel
  $ diktor --prelude visbipre.kel --type-check visbiuse.kel
  ! visbipre.kel:1:14: 型エラー: module Ref の new は組み込みの Ref.new と同名です(組み込みの名前は宣言できません)
  [1]

可視性は名前ごとでなく宣言ごとに決まる。
参照が指す宣言に pub があれば、後ろに同じ名前の pub のない宣言があっても参照できる:

  $ cat > visdecl1.kel <<'KEL'
  > module M { pub let a: Int32 = 1 }
  > echoln(show(M.a))
  > module M { let a: Int32 = 2; pub let b(): Int32 = a }
  > echoln(show(M.b()))
  > KEL
  $ diktor visdecl1.kel; echo "exit: $?"
  1
  2
  exit: 0
  $ diktor --via-ir visdecl1.kel; echo "exit: $?"
  1
  2
  exit: 0

pub のない宣言の後ろから参照すると、その宣言を指すので、型エラーになる:

  $ cat > visdecl2.kel <<'KEL'
  > module M { pub let a: Int32 = 1 }
  > module M { let a: Int32 = 2 }
  > echoln(show(M.a))
  > KEL
  $ diktor visdecl2.kel; echo "exit: $?"
  ! visdecl2.kel:3:13: 型エラー: M.a は module M の外からは参照できません(pub を付けてください)
  exit: 1

参照が指す宣言に pub がなければ、後ろに同じ名前の pub の宣言があっても参照できない。
どの宣言より前からの参照も、宣言の可視性によらず型エラーになる(§6.4):

  $ cat > visdecl3.kel <<'KEL'
  > module M { let a: Int32 = 1 }
  > echoln(show(M.a))
  > module M { pub let a: Int32 = 2 }
  > KEL
  $ diktor visdecl3.kel; echo "exit: $?"
  ! visdecl3.kel:2:13: 型エラー: M.a は module M の外からは参照できません(pub を付けてください)
  exit: 1
  $ cat > visdecl4.kel <<'KEL'
  > let f(): Int32 @ {} = M.h()
  > module M { let h(): Int32 @ {} = 5; pub let h(): Int32 = 6 }
  > echoln(show(f()))
  > KEL
  $ diktor visdecl4.kel; echo "exit: $?"
  ! visdecl4.kel:1:23: 型エラー: 未束縛の変数: M.h(後ろで宣言しています。宣言をここより前に移してください)
  exit: 1

let rec の群と extern の宣言も、それぞれの pub の有無で決まる:

  $ cat > visdecl5.kel <<'KEL'
  > module M {
  >   pub let rec even(n: Int32): Boolean = if n == 0 then true else odd(n - 1)
  >   and odd(n: Int32): Boolean = if n == 0 then false else even(n - 1)
  >   extern "C" let sqrt(x: Float64): Float64
  > }
  > echoln(show(M.even(4)))
  > module M { let even: Int32 = 0; pub let odd: Int32 = 1; pub let sqrt: Int32 = 2 }
  > echoln(show(M.odd) + " " + show(M.sqrt))
  > KEL
  $ diktor visdecl5.kel; echo "exit: $?"
  true
  1 2
  exit: 0
  $ sed '2s/pub let rec/let rec/; 6s/.*/let r = M.odd(1)/' visdecl5.kel > visdecl6.kel
  $ diktor visdecl6.kel; echo "exit: $?"
  ! visdecl6.kel:6:9: 型エラー: M.odd は module M の外からは参照できません(pub を付けてください)
  exit: 1
  $ sed '6s/.*/let r = M.sqrt(1.0)/' visdecl5.kel > visdecl7.kel
  $ diktor visdecl7.kel; echo "exit: $?"
  ! visdecl7.kel:6:9: 型エラー: M.sqrt は module M の外からは参照できません(pub を付けてください)
  exit: 1

修飾を案内する診断も、その位置で修飾名が指す宣言に pub があるときに候補を挙げる。なければ、後ろの pub の宣言を挙げる:

  $ cat > visdecl8.kel <<'KEL'
  > module M { pub let a: Int32 = 1 }
  > let y = a
  > module M { let a: Int32 = 2 }
  > KEL
  $ diktor visdecl8.kel; echo "exit: $?"
  ! visdecl8.kel:2:9: 型エラー: 未束縛の変数: a(M.a と修飾してください)
  exit: 1
  $ cat > visdecl9.kel <<'KEL'
  > module M { let a: Int32 = 1 }
  > let y = a
  > module M { pub let a: Int32 = 2 }
  > KEL
  $ diktor visdecl9.kel; echo "exit: $?"
  ! visdecl9.kel:2:9: 型エラー: 未束縛の変数: a(M.a は後ろで宣言しています。宣言をここより前に移し、M.a と修飾してください)
  exit: 1

対話的な実行で、失敗した入力の宣言は、前の宣言の可視性に影響しない:

  $ diktor --repl <<'EOF2'
  > module M { pub let a: Int32 = 1 }
  > module M { let a: Int32 = 2; pub let z(): Int32 = nothere }
  > M.a
  > module M { let a: Int32 = 2 }
  > M.a
  > EOF2
  M.a : Int32 = 1
  ! <stdin>:2:51: 型エラー: 未束縛の変数: nothere
  _ : Int32 = 1
  M.a : Int32 = 2
  ! <stdin>:5:1: 型エラー: M.a は module M の外からは参照できません(pub を付けてください)

型クラスのメソッドでも、組み込みの操作と同じ修飾名は作れない。
受理すると、組み込みの Ref.get が診断なしに使えなくなる。
import されるファイルに書いても、その宣言の位置で拒否する:

  $ cat > viscls1.kel <<'KEL'
  > type class Ref[A] { val get: (A) => String }
  > KEL
  $ diktor viscls1.kel; echo "exit: $?"
  ! viscls1.kel:1:1: 型エラー: 型クラス Ref の get は組み込みの Ref.get と同名です(組み込みの名前は宣言できません)
  exit: 1
  $ printf 'pub type class Ref[A] { val get: (A) => String }\n' > viscls2lib.kel
  $ printf 'from "./viscls2lib" import Ref\necholn("x")\n' > viscls2.kel
  $ diktor viscls2.kel; echo "exit: $?"
  ! viscls2lib.kel:1:1: 型エラー: 型クラス Ref の get は組み込みの Ref.get と同名です(組み込みの名前は宣言できません)
  exit: 1

--prelude で差し替えたプレリュードがモジュール PM を宣言しているときは、
その値と同じ修飾名のメソッドを持つ型クラスも、起点(vispm1)とライブラリ(vispmlib)のどちらに書いても拒否する。
メソッドの名前が違えば受理する(vispm3):

  $ printf 'extern "prim" let __show_int32(x: Int32): String\neffect Console = { write: (String) => {} }\nlet echoln(s: String): {} @ Console = perform write(s + "\\n")\nmodule PM { pub let x(n: Int32): String = "prelude"; let hid(n: Int32): String = "hid" }\n' > vispmpre.kel
  $ printf 'type class PM[A] { val x: (A) => String }\ntype instance PM[Int32] { let x(n) = "user" }\necholn(PM.x(1))\n' > vispm1.kel
  $ printf 'pub type class PM[A] { val x: (A) => String }\ntype instance PM[Int32] { let x(n) = "user" }\npub let go(): String = PM.x(1)\n' > vispmlib.kel
  $ printf 'from "./vispmlib" import { PM, go }\necholn(go() + PM.x(1))\n' > vispm2.kel
  $ printf 'type class PM[A] { val hid: (A) => String }\n' > vispm4.kel
  $ printf 'type class PM[A] { val y: (A) => String }\ntype instance PM[Int32] { let y(n) = "user" }\necholn(PM.x(1) + " " + PM.y(1))\n' > vispm3.kel
  $ for n in 1 2 4 3; do diktor --prelude vispmpre.kel vispm$n.kel; echo "exit: $?"; done
  ! vispm1.kel:1:1: 型エラー: module PM の x は型クラス PM のメソッド x と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! vispmlib.kel:1:1: 型エラー: module PM の x は型クラス PM のメソッド x と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! vispm4.kel:1:1: 型エラー: module PM の hid は型クラス PM のメソッド hid と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  prelude user
  exit: 0

差し替えたプレリュードのモジュールの値と、利用者の同じ名前のモジュールの値は検査せず、利用者の値を指す。
自分で宣言した形(vispm5)でも import した形(vispm6)でも同じである:

  $ printf 'module PM { pub let x(n: Int32): String = "user" }\necholn(PM.x(1))\n' > vispm5.kel
  $ printf 'pub module PM { pub let x(n: Int32): String = "user" \n pub let y: Int32 = 1 }\n' > vispmlib2.kel
  $ printf 'from "./vispmlib2" import PM\necholn(PM.x(1))\n' > vispm6.kel
  $ for n in 5 6; do diktor --prelude vispmpre.kel vispm$n.kel; echo "exit: $?"; done
  user
  exit: 0
  user
  exit: 0

起点のファイルを複数渡したときも、モジュールの値と型クラスのメソッドの衝突を見つける。
2 つのファイルの順序にはよらない:

  $ printf 'module VC { pub let test(x: Int32): String = "module" }\n' > viscat1.kel
  $ printf 'type class VC[A] { val test: (A) => String }\n' > viscat2.kel
  $ diktor viscat1.kel viscat2.kel; echo "exit: $?"
  ! viscat1.kel:1:13: 型エラー: module VC の test は型クラス VC のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  $ diktor viscat2.kel viscat1.kel; echo "exit: $?"
  ! viscat1.kel:1:13: 型エラー: module VC の test は型クラス VC のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1

モジュールと同じ名前の型(コンパニオン型)とトップレベルの型は、同じ名前にできない。
対話的な実行では、前の入力のコンパニオン型と同じ名前の型エイリアス、newtype、effect を拒否する。
拒否した後も、M はコンパニオン型を指す。
型クラスは別の名前空間なので受理する:

  $ diktor --repl <<'EOF2'
  > module M { pub type M = Int32 }
  > type M = String
  > type M: EffectRow = {Console}
  > newtype M = Mk2(String)
  > effect M = { op: () => Int32 }
  > let x: M = 1
  > type class M[A] { val mm: (A) => Int32 }
  > module M { pub let w: M = 2 }
  > EOF2
  ! <stdin>:2:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:3:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:4:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:5:1: 型エラー: エフェクト M は module M の既存のコンパニオン型 M と同名です(型とエフェクトは同名にできません)
  x : Int32 = 1
  M.w : Int32 = 2

コンパニオン型に pub がない形、newtype の形、EffectRow のエイリアスの形でも同じである:

  $ for c in 'type M = Int32' 'pub newtype M = MkM(Int32)' 'newtype M = MkM(Int32)' 'pub type M: EffectRow = {Print}'; do
  >   echo "-- $c"
  >   printf 'module M { %s }\ntype M = String\ntype M: EffectRow = {Console}\nnewtype M = Mk2(String)\neffect M = { op: () => Int32 }\n' "$c" | diktor --repl
  > done
  -- type M = Int32
  ! <stdin>:2:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:3:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:4:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:5:1: 型エラー: エフェクト M は module M の既存のコンパニオン型 M と同名です(型とエフェクトは同名にできません)
  -- pub newtype M = MkM(Int32)
  ! <stdin>:2:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:3:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:4:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:5:1: 型エラー: エフェクト M は module M の既存のコンパニオン型 M と同名です(型とエフェクトは同名にできません)
  -- newtype M = MkM(Int32)
  ! <stdin>:2:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:3:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:4:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:5:1: 型エラー: エフェクト M は module M の既存のコンパニオン型 M と同名です(型とエフェクトは同名にできません)
  -- pub type M: EffectRow = {Print}
  ! <stdin>:2:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:3:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:4:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:5:1: 型エラー: エフェクト M は module M の既存のコンパニオン型 M と同名です(型とエフェクトは同名にできません)

モジュールの入力とコンパニオン型の入力を分けても拒否する。
コンパニオン型のないモジュール N とは、同じ名前にできる:

  $ diktor --repl <<'EOF2'
  > module M { pub let z: Int32 = 1 }
  > module M { pub type M = Int32 }
  > type M = String
  > module N { pub let z: Int32 = 1; pub type T = Int32 }
  > type N = String
  > type T = String
  > let n: N = "n"
  > let t: T = "t"
  > EOF2
  M.z : Int32 = 1
  ! <stdin>:3:1: 型エラー: 型 M は module M の既存のコンパニオン型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  N.z : Int32 = 1
  n : String = "n"
  t : String = "t"

逆の順と、1 つの入力に両方を書いた形も拒否する。
拒否した後も、M、Q、R は先に宣言した型を指す:

  $ diktor --repl <<'EOF2'
  > type M = String
  > module M { pub type M = Int32 }
  > let x: M = "a"
  > effect E = { op: () => Int32 }
  > module E { pub type E = Int32 }
  > type class C[A] { val m: (A) => Int32 }
  > module C { pub type C = Int32 }
  > let c: C = 1
  > module P { pub type P = Int32 }; type P = String
  > type P = String; module P { pub type P = Int32 }
  > newtype Q = MkQ(String)
  > module Q { pub type Q = Int32 }
  > let q: Q = MkQ("q")
  > type R: EffectRow = {Console}
  > module R { pub type R = Int32 }
  > let r(): {} @ {R} = perform Console.write("r\n")
  > r()
  > EOF2
  ! <stdin>:2:12: 型エラー: module M のコンパニオン型 M は既存の型 M と同名です(module 内の型とトップレベルの型は同名にできません)
  x : String = "a"
  ! <stdin>:5:12: 型エラー: module E のコンパニオン型 E は既存のエフェクト E と同名です(型とエフェクトは同名にできません)
  c : Int32 = 1
  ! <stdin>:9:12: 型エラー: module P のコンパニオン型 P は既存の型 P と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:10:29: 型エラー: module P のコンパニオン型 P は既存の型 P と同名です(module 内の型とトップレベルの型は同名にできません)
  ! <stdin>:12:12: 型エラー: module Q のコンパニオン型 Q は既存の型 Q と同名です(module 内の型とトップレベルの型は同名にできません)
  q : Q = MkQ("q")
  ! <stdin>:15:12: 型エラー: module R のコンパニオン型 R は既存の型 R と同名です(module 内の型とトップレベルの型は同名にできません)
  r : () => {} @ {Console} = <fn>
  r

型検査か実行で受理しなかった入力のコンパニオン型は残らないので、同じ名前の型を宣言できる。
:reset の後も同じである:

  $ diktor --repl <<'EOF2'
  > module M { pub type M = Int32; pub let bad: String = 1 }
  > type M = String
  > let x: M = "a"
  > module R { pub newtype R = MkR(Int32); pub let bad: Int32 = 1 / 0 }
  > effect R = { op: () => Int32 }
  > let f(): Int32 @ {R} = perform R.op()
  > module S { pub type S = Int32 }
  > type S = String
  > :reset
  > type S = String
  > let s: S = "s"
  > EOF2
  ! <stdin>:1:40: 型エラー: 注釈された型を満たしません(String は Integral のインスタンスではありません)
  x : String = "a"
  実行時エラー: ゼロ除算です
  f : () => Int32 @ {R} = <fn>
  ! <stdin>:8:1: 型エラー: 型 S は module S の既存のコンパニオン型 S と同名です(module 内の型とトップレベルの型は同名にできません)
  s : String = "s"

--prelude で差し替えたプレリュードがコンパニオン型 Zed を持つときも、
同じ名前のトップレベルの型を、起点のファイル、import されるファイル、対話的な実行のどれでも拒否する。
型クラスと、モジュール Zed への値の追加は受理する:

  $ printf 'extern "prim" let __show_int32(x: Int32): String\neffect Console = { write: (String) => {} }\nlet echoln(s: String): {} @ Console = perform write(s + "\\n")\nmodule Zed { pub type Zed = Int32 }\n' > viscompre.kel
  $ for d in 'type Zed = String' 'type Zed: EffectRow = {Console}' 'newtype Zed = MkZ(String)' 'effect Zed = { zop: () => Int32 }' 'type class Zed[A] { val zm: (A) => Int32 }' 'module Zed { pub let q: Zed = 3 }'; do
  >   echo "-- $d"
  >   printf '%s\necholn("ok")\n' "$d" > viscom1.kel
  >   printf '%s\npub let u: String = "ok"\n' "$d" > viscomlib.kel
  >   printf 'from "./viscomlib" import u\necholn(u)\n' > viscom2.kel
  >   for n in 1 2; do diktor --prelude viscompre.kel viscom$n.kel; echo "exit: $?"; done
  >   printf '%s\n' "$d" | diktor --prelude viscompre.kel --repl
  > done
  -- type Zed = String
  ! viscom1.kel:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
  ! viscomlib.kel:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
  ! <stdin>:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  -- type Zed: EffectRow = {Console}
  ! viscom1.kel:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
  ! viscomlib.kel:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
  ! <stdin>:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  -- newtype Zed = MkZ(String)
  ! viscom1.kel:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
  ! viscomlib.kel:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
  ! <stdin>:1:1: 型エラー: 型 Zed は module Zed の既存のコンパニオン型 Zed と同名です(module 内の型とトップレベルの型は同名にできません)
  -- effect Zed = { zop: () => Int32 }
  ! viscom1.kel:1:1: 型エラー: エフェクト Zed は module Zed の既存のコンパニオン型 Zed と同名です(型とエフェクトは同名にできません)
  exit: 1
  ! viscomlib.kel:1:1: 型エラー: エフェクト Zed は module Zed の既存のコンパニオン型 Zed と同名です(型とエフェクトは同名にできません)
  exit: 1
  ! <stdin>:1:1: 型エラー: エフェクト Zed は module Zed の既存のコンパニオン型 Zed と同名です(型とエフェクトは同名にできません)
  -- type class Zed[A] { val zm: (A) => Int32 }
  ok
  exit: 0
  ok
  exit: 0
  -- module Zed { pub let q: Zed = 3 }
  ok
  exit: 0
  ok
  exit: 0
  Zed.q : Int32 = 3

import したエフェクトと同じ名前のコンパニオン型も拒否する:

  $ printf 'pub effect Eff = { op: () => Int32 }\n' > visefflib.kel
  $ printf 'from "./visefflib" import Eff\nmodule Eff { pub type Eff = Int32 }\n' > viseff.kel
  $ diktor viseff.kel; echo "exit: $?"
  ! viseff.kel:2:14: 型エラー: module Eff のコンパニオン型 Eff は既存の型 Eff と同名です(module 内の型とトップレベルの型は同名にできません)
  exit: 1
