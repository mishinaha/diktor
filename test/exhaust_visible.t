網羅漏れの警告の反例に、match の位置から名前で書けないコンストラクタを示さないことのテストである。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

## module の非公開の型

非公開の newtype の値は、公開の型エイリアスを通って module の外に出る。
module の外の match では、そのコンストラクタを節に書けないので、反例の位置を _ と示す。
タプルやレコードに入れても同じである:

  $ cat > vis1.kel <<'KEL'
  > module Meter {
  >   newtype Rep = Zero | One
  >   pub type T = Rep
  >   pub let zero: T = Zero
  > }
  > let f(x: Meter.T): Int32 = x match { }
  > let g(p: (Meter.T, Boolean)): Int32 = p match { case (_, true) => 1 }
  > let h(r: {a: Meter.T, b: Boolean}): Int32 = r match { case {a = _, b = true} => 1 }
  > let m(p: (Option[Meter.T], Boolean)): Int32 = p match { case (None, _) => 1 case (_, true) => 2 }
  > KEL
  $ diktor --type-check vis1.kel
  Meter.zero : Meter.Rep
  f : (Meter.Rep) => Int32
  ⚠ match が非網羅的です。たとえば _ が漏れています
  g : ((Meter.Rep, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
  h : ({a: Meter.Rep, b: Boolean}) => Int32
  ⚠ match が非網羅的です。たとえば {a = _, b = false} が漏れています
  m : ((Option[Meter.Rep], Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (Some(_), false) が漏れています

示された反例を節として足すと、警告は消える:

  $ cat > vis2.kel <<'KEL'
  > module Meter {
  >   newtype Rep = Zero | One
  >   pub type T = Rep
  >   pub let zero: T = Zero
  > }
  > let f(x: Meter.T): Int32 = x match { case _ => 0 }
  > let g(p: (Meter.T, Boolean)): Int32 = p match { case (_, true) => 1 case (_, false) => 0 }
  > let h(r: {a: Meter.T, b: Boolean}): Int32 = r match { case {a = _, b = true} => 1 case {a = _, b = false} => 0 }
  > let m(p: (Option[Meter.T], Boolean)): Int32 =
  >   p match { case (None, _) => 1 case (_, true) => 2 case (Some(_), false) => 0 }
  > KEL
  $ diktor --type-check vis2.kel
  Meter.zero : Meter.Rep
  f : (Meter.Rep) => Int32
  g : ((Meter.Rep, Boolean)) => Int32
  h : ({a: Meter.Rep, b: Boolean}) => Int32
  m : ((Option[Meter.Rep], Boolean)) => Int32

非公開の型のコンストラクタは、どれも module の外の節に書けない:

  $ cat > vis3.kel <<'KEL'
  > module Meter {
  >   newtype Rep = Zero | One
  >   pub type T = Rep
  >   pub let zero: T = Zero
  > }
  > let f(x: Meter.T): Int32 = x match { case One => 1 case _ => 0 }
  > KEL
  $ diktor --type-check vis3.kel
  Meter.zero : Meter.Rep
  ! vis3.kel:6:43: 型エラー: コンストラクタ One は module Meter の外からは参照できません(newtype Meter.Rep に pub を付けてください)
  [1]

同じ module の中の match と、公開の型の match では、コンストラクタを示す。
判定に使うのは match を書いた位置の module なので、ほかの module の中の match も、module の外と同じ扱いになる:

  $ cat > vis4.kel <<'KEL'
  > module Meter {
  >   newtype Rep = Zero | One
  >   pub type T = Rep
  >   pub let zero: T = Zero
  >   pub let inside(p: (T, Boolean)): Int32 = p match { case (_, true) => 1 }
  >   pub newtype Pub = PZero | POne
  > }
  > module Other {
  >   pub let o(p: (Meter.T, Boolean)): Int32 = p match { case (_, true) => 1 }
  > }
  > let k(p: (Meter.Pub, Boolean)): Int32 = p match { case (_, true) => 1 }
  > let l(p: (Meter.Pub, Boolean)): Int32 = p match { case (Meter.PZero, _) => 1 }
  > KEL
  $ diktor --type-check vis4.kel
  Meter.zero : Meter.Rep
  Meter.inside : ((Meter.Rep, Boolean)) => Int32 @ {}
  ⚠ match が非網羅的です。たとえば (Zero, false) が漏れています
  Other.o : ((Meter.Rep, Boolean)) => Int32 @ {}
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
  k : ((Meter.Pub, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (PZero, false) が漏れています
  l : ((Meter.Pub, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (POne, true) が漏れています

2 つの module が同じ名前の型を持つときも、型ごとに判定する:

  $ cat > vis5.kel <<'KEL'
  > module A {
  >   pub newtype T = MkA | NoA
  > }
  > module B {
  >   newtype T = MkB | NoB
  >   pub type U = T
  >   pub let inB(p: (T, A.T)): Int32 = p match { case (_, A.MkA) => 1 }
  > }
  > let f(p: (A.T, B.U)): Int32 = p match { case (A.MkA, _) => 1 }
  > let g(p: (B.U, A.T)): Int32 = p match { case (_, MkA) => 1 }
  > let h(x: B.U): Int32 = { let n: Int32 = x match { }; n }
  > KEL
  $ diktor --type-check vis5.kel
  B.inB : ((B.T, A.T)) => Int32 @ {}
  ⚠ match が非網羅的です。たとえば (MkB, NoA) が漏れています
  f : ((A.T, B.T)) => Int32
  ⚠ match が非網羅的です。たとえば (NoA, _) が漏れています
  g : ((B.T, A.T)) => Int32
  ⚠ match が非網羅的です。たとえば (_, NoA) が漏れています
  h : (B.T) => Int32
  ⚠ match が非網羅的です。たとえば _ が漏れています

対話的な実行でも同じである:

  $ cat > vis6.txt <<'KEL'
  > module Meter { newtype Rep = Zero | One;; pub type T = Rep;; pub let zero: T = Zero }
  > let g(p: (Meter.T, Boolean)): Int32 = p match { case (_, true) => 1 }
  > KEL
  $ diktor --repl < vis6.txt
  Meter.zero : Meter.Rep = Zero
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
  g : ((Meter.Rep, Boolean)) => Int32 = <fn>

## import していない型

ほかの単位の newtype のコンストラクタは、その型を import していない単位の節に書けない。
型が pub でも、pub でなくても同じである。
import した先の単位の中の match では、コンストラクタを示す:

  $ mkdir -p imp
  $ printf 'newtype Rep = Zero | One\npub type T = Rep\npub let zero: T = Zero\npub newtype PRep = PZero | POne\npub let pzero: PRep = PZero\npub let inlib(p: (T, Boolean)): Int32 = p match { case (_, true) => 1 }\n' > imp/lib.kel
  $ cat > imp/m1.kel <<'KEL'
  > from "./lib" import { T, zero, pzero }
  > let f(x: T): Int32 = x match { }
  > let g(p: (T, Boolean)): Int32 = p match { case (_, true) => 1 }
  > let h = (pzero, true) match { case (_, true) => 1 }
  > KEL
  $ diktor --type-check imp/m1.kel
  ⚠ imp/lib.kel: match が非網羅的です。たとえば (Zero, false) が漏れています
  f : (Rep) => Int32
  ⚠ match が非網羅的です。たとえば _ が漏れています
  g : ((Rep, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
  h : Int32
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています

示された反例を節として足すと、警告は消える:

  $ cat > imp/m2.kel <<'KEL'
  > from "./lib" import { T, zero, pzero }
  > let f(x: T): Int32 = x match { case _ => 0 }
  > let g(p: (T, Boolean)): Int32 = p match { case (_, true) => 1 case (_, false) => 0 }
  > let h = (pzero, true) match { case (_, true) => 1 case (_, false) => 0 }
  > KEL
  $ diktor --type-check imp/m2.kel
  ⚠ imp/lib.kel: match が非網羅的です。たとえば (Zero, false) が漏れています
  f : (Rep) => Int32
  g : ((Rep, Boolean)) => Int32
  h : Int32

型を import すれば、コンストラクタを節に書けるので、反例にも示す:

  $ cat > imp/m3.kel <<'KEL'
  > from "./lib" import { PRep, pzero }
  > let h = (pzero, true) match { case (_, true) => 1 }
  > KEL
  $ diktor --type-check imp/m3.kel
  ⚠ imp/lib.kel: match が非網羅的です。たとえば (Zero, false) が漏れています
  h : Int32
  ⚠ match が非網羅的です。たとえば (PZero, false) が漏れています

import していない型と同じ名前のコンストラクタを、起点の単位が宣言しているときは、
名前がどちらのコンストラクタを指すかで判定する。
h の位置の PZero は Mine のコンストラクタを指すので、lib の PZero は示さない:

  $ cat > imp/m4.kel <<'KEL'
  > from "./lib" import { pzero }
  > newtype Mine = PZero | Zero
  > let h = (pzero, true) match { case (_, true) => 1 }
  > let i = (PZero, true) match { case (_, true) => 1 }
  > KEL
  $ diktor --type-check imp/m4.kel
  ⚠ imp/lib.kel: match が非網羅的です。たとえば (Zero, false) が漏れています
  h : Int32
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
  i : Int32
  ⚠ match が非網羅的です。たとえば (PZero, false) が漏れています

## ほかの形

非公開の型が、開いた行のレコード、ヴァリアントのペイロード、List の要素にあるときと、
公開の型と同じタプルに並ぶときである。
公開の型の位置には、コンストラクタを示す:

  $ cat > vis7.kel <<'KEL'
  > module M {
  >   pub newtype P = PA | PB
  >   newtype R = Zero | One
  >   pub type T = R
  >   pub let zero: T = Zero
  > }
  > let c[Q: RecordRow](p: {x: M.T extends Q}): Int32 = p match { }
  > let d[Q: RecordRow](p: {_item: M.T extends Q}): Int32 = p match { }
  > let e(p: (#K(M.T) | #L, Boolean)): Int32 = p match { case (#L, _) => 1 }
  > let w(l: List[M.T]): Int32 = l match { case Nil => 0 }
  > let n(l: (M.T, M.T, M.P)): Int32 = l match { case (_, _, M.PA) => 0 }
  > let b(p: (Option[M.T], M.P)): Int32 = p match { case (None, _) => 1 }
  > KEL
  $ diktor --type-check vis7.kel
  M.zero : M.R
  c : ({x: M.R extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {x = _} が漏れています
  d : ({_item: M.R extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {_item = _} が漏れています
  e : ((#K(M.R) | #L, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (#K(_), true) が漏れています
  w : (List[M.R]) => Int32
  ⚠ match が非網羅的です。たとえば Cons(_, _) が漏れています
  n : ((M.R, M.R, M.P)) => Int32
  ⚠ match が非網羅的です。たとえば (_, _, PB) が漏れています
  b : ((Option[M.R], M.P)) => Int32
  ⚠ match が非網羅的です。たとえば (Some(_), PA) が漏れています

節のない match がローカル束縛の中にあるときも、判定に使うのは match を書いた位置の module である:

  $ cat > vis8.kel <<'KEL'
  > module M {
  >   newtype R = Zero | One
  >   pub type T = R
  >   pub let zero: T = Zero
  >   pub let d(x: T): Int32 = { let n: Int32 = x match { }; let k = 1; n + k }
  > }
  > let d2(x: M.T): Int32 = { let n: Int32 = x match { }; let k = 1; n + k }
  > let d3(y: M.T): Int32 = { let q(z: M.T): Int32 = { let n: Int32 = z match { }; n }; q(y) }
  > KEL
  $ diktor --type-check vis8.kel
  M.zero : M.R
  M.d : (M.R) => Int32 @ {}
  ⚠ match が非網羅的です。たとえば Zero が漏れています
  d2 : (M.R) => Int32
  ⚠ match が非網羅的です。たとえば _ が漏れています
  d3 : (M.R) => Int32
  ⚠ match が非網羅的です。たとえば _ が漏れています

import した単位が、さらに別の単位から import した型も、起点の単位が import していなければ書けない。
起点の単位の module が同じ名前の非公開のコンストラクタを宣言しているときは、
その module の中では自分の型のコンストラクタを示し、module の外ではどちらも示さない:

  $ printf 'from "./lib" import { PRep, pzero, T, zero }\npub let mid(p: (PRep, T)): Int32 = p match { case (PZero, _) => 1 }\npub let pz: PRep = pzero\npub let z: T = zero\n' > imp/mid.kel
  $ cat > imp/m5.kel <<'KEL'
  > from "./mid" import { pz, z }
  > let h = (pz, z) match { case (_, _) if false => 1 }
  > module L { newtype PRep = PZero | Other; pub let lo: Int32 = (PZero, true) match { case (_, true) => 1 } }
  > let i = (pz, true) match { case (_, true) => 1 }
  > KEL
  $ diktor --type-check imp/m5.kel
  ⚠ imp/lib.kel: match が非網羅的です。たとえば (Zero, false) が漏れています
  ⚠ imp/mid.kel: match が非網羅的です。たとえば (POne, _) が漏れています
  h : Int32
  ⚠ match が非網羅的です。たとえば (_, _) が漏れています
  L.lo : Int32
  ⚠ match が非網羅的です。たとえば (PZero, false) が漏れています
  i : Int32
  ⚠ match が非網羅的です。たとえば (_, false) が漏れています
