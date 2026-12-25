import 文と、ファイルの名前空間。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

## 字句と構文

import の直後の { は、中の改行を区切りにしない括弧であり、--dump-tokens では {rec と出力される。
波括弧の中の改行は区切り(<NL>)にならない:

  $ cat > nl2.kel <<'KEL'
  > from "./a" import {
  >   A,
  >   b,
  > }
  > KEL
  $ diktor --dump-tokens nl2.kel
     1  from
     1  "./a"
     1  import
     1  {rec
     2  A
     2  ,
     3  b
     3  ,
     4  }
     5  <EOF>

--dump-ast は import 文を宣言より前に出力する。import の後の ;; と、from と import の間の改行は受理する:

  $ printf 'from "./a" import base;; from "./b" import { C, d }\nlet y = 1\n' > semi.kel
  $ diktor --dump-ast semi.kel
  (import "./a" (base))
  (import "./b" (C) (d))
  (dlet (binding y = 1))
  $ printf 'from "p"\nimport M.f\n' > split.kel
  $ diktor --dump-ast split.kel
  (import "p" (M f))
  $ diktor --dump-ast nl2.kel
  (import "./a" (A) (b))

import する名前に書ける . は 1 個までで、D.E.f のように 2 個以上書くと構文エラーになる。
ファイルの途中の import、トップレベルの with の後ろの import、空の {}、波括弧の中でカンマを省いた並びも構文エラーになる:

  $ printf 'from "./lib/leaf" import D.E.f\n' > deep.kel
  $ diktor deep.kel
  deep.kel:1:29: 構文エラー: 付近のトークンを確認してください
  [2]
  $ printf 'let x = 1\nfrom "./a" import b\n' > late.kel
  $ diktor late.kel
  late.kel:2:1: 構文エラー: 付近のトークンを確認してください
  [2]
  $ printf 'with x = f()\nfrom "./a" import b\n' > wth.kel
  $ diktor wth.kel
  wth.kel:2:1: 構文エラー: 付近のトークンを確認してください
  [2]
  $ printf 'from "./a" import {}\n' > empty.kel
  $ diktor empty.kel
  empty.kel:1:20: 構文エラー: 付近のトークンを確認してください
  [2]
  $ printf 'from "./a" import {\n  A\n  b\n}\n' > nl.kel
  $ diktor nl.kel
  nl.kel:2:4: 構文エラー: この位置の後ろ、3:3 のトークンが文法に合いません
  [2]

from と import は予約語である:

  $ printf 'let from = 1\n' > letfrom.kel
  $ diktor letfrom.kel
  letfrom.kel:1:5: 構文エラー: 予約語 from はここには書けません(予約語は識別子に使えません)
  [2]

差し替えたプレリュードと対話的な実行には import を書けない:

  $ printf 'from "./a" import b\n' > pre.kel
  $ printf 'let y = 1\n' > use.kel
  $ diktor --prelude pre.kel use.kel
  pre.kel:1:1: 構文エラー: import はコマンド行で渡したファイルにだけ書けます
  [2]
  $ printf 'from "./a" import b\n' | diktor --repl
  <stdin>:1:1: 構文エラー: import は対話的な実行では書けません

## ブロックの中の pub

ブロックの中の let と let rec に pub を付けると構文エラーになる。
トップレベルの with より後ろの文もブロックなので、同じく拒否する。診断の位置は、拒否した宣言の先頭(pub の位置)である:

  $ printf 'let z = { pub let x: Int32 = 1; x }\n' > pb1.kel
  $ diktor pb1.kel
  pb1.kel:1:11: 構文エラー: ブロックの中の let には pub を付けられません(with より後ろの宣言は公開できません)
  [2]
  $ printf 'with x = 1\npub let rec f(n: Int32): Int32 = n\n' > pb2.kel
  $ diktor pb2.kel
  pb2.kel:2:1: 構文エラー: ブロックの中の let rec には pub を付けられません(with より後ろの宣言は公開できません)
  [2]

## インスタンスの本体の pub

type instance の本体の let と let rec に pub を付けると構文エラーになる。
診断の位置は type instance の type の位置で、メッセージには pub を付けたメソッドの名前が入る。
pi1 は、注釈がすべてそろい、本体がエフェクトを起こさない pub let であり、これも拒否する:

  $ cat > pi1.kel <<'KEL'
  > type class Describe[A] {
  >   val describe: (A) => String
  > }
  > type instance Describe[Int32] {
  >   pub let describe(n: Int32): String = "int"
  > }
  > echoln(describe(1i32))
  > KEL
  $ diktor pi1.kel
  pi1.kel:4:1: 構文エラー: type instance の本体の let には pub を付けられません(メソッドはクラスを import して使います): describe
  [2]

pi2 は module の中のインスタンスに pub let rec を書いた形で、診断の位置は module の中の type(3:3)である。
pi3 は 2 つのメソッドのうち 2 つ目にだけ pub を付けた形で、診断は名前 second を挙げる。
pi5 は 2 つのメソッドの両方に pub を付けた形で、診断は最初に pub を付けたメソッドの名前 first を挙げる。
pi6 は本体に pub のない pub type instance で、インスタンスに付けた pub の診断が出る。
pi4 は pub type instance の本体にも pub を付けた形で、pi6 の診断ではなく、本体の pub の診断が出る。
pi4 の診断の位置は type の位置(2:5)である:

  $ cat > pi2.kel <<'KEL'
  > pub newtype Box(Int32)
  > module M {
  >   type instance Show[Box] {
  >     pub let rec show(b: Box): String = "box"
  >   }
  > }
  > KEL
  $ diktor pi2.kel
  pi2.kel:3:3: 構文エラー: type instance の本体の let には pub を付けられません(メソッドはクラスを import して使います): show
  [2]
  $ cat > pi3.kel <<'KEL'
  > type class Pair[A] {
  >   val first: (A) => Int32
  >   val second: (A) => Int32
  > }
  > type instance Pair[Int32] {
  >   let first(n: Int32): Int32 = n
  >   pub let second(n: Int32): Int32 = n
  > }
  > KEL
  $ diktor pi3.kel
  pi3.kel:5:1: 構文エラー: type instance の本体の let には pub を付けられません(メソッドはクラスを import して使います): second
  [2]
  $ cat > pi4.kel <<'KEL'
  > type class D[A] { val d: (A) => Int32 }
  > pub type instance D[Boolean] { pub let d(b: Boolean): Int32 = 0i32 }
  > KEL
  $ diktor pi4.kel
  pi4.kel:2:5: 構文エラー: type instance の本体の let には pub を付けられません(メソッドはクラスを import して使います): d
  [2]
  $ cat > pi5.kel <<'KEL'
  > type class Pair[A] {
  >   val first: (A) => Int32
  >   val second: (A) => Int32
  > }
  > type instance Pair[Int32] {
  >   pub let first(n: Int32): Int32 = n
  >   pub let second(n: Int32): Int32 = n
  > }
  > KEL
  $ diktor pi5.kel
  pi5.kel:5:1: 構文エラー: type instance の本体の let には pub を付けられません(メソッドはクラスを import して使います): first
  [2]
  $ cat > pi6.kel <<'KEL'
  > type class D[A] { val d: (A) => Int32 }
  > pub type instance D[Boolean] { let d(b: Boolean): Int32 = 0i32 }
  > KEL
  $ diktor pi6.kel
  pi6.kel:2:1: 構文エラー: type instance に pub は付けられません
  [2]

pi/lib.kel のインスタンスには pub を付けていない。
pi/main.kel はクラス Describe を import するだけで、メソッドを describe という名前で使える。
pi/main2.kel のように describe も import に並べると、その名前の公開の宣言がないというエラーになる:

  $ mkdir -p pi
  $ cat > pi/lib.kel <<'KEL'
  > pub type class Describe[A] {
  >   val describe: (A) => String
  > }
  > pub newtype Box(Int32)
  > type instance Describe[Box] {
  >   let describe(b: Box): String = "box"
  > }
  > KEL
  $ cat > pi/main.kel <<'KEL'
  > from "./lib" import { Describe, Box }
  > echoln(describe(Box(1i32)))
  > KEL
  $ diktor pi/main.kel
  box
  $ cat > pi/main2.kel <<'KEL'
  > from "./lib" import { Describe, Box, describe }
  > echoln(describe(Box(1i32)))
  > KEL
  $ diktor pi/main2.kel
  ! pi/main2.kel:1:38: import エラー: ./lib に describe という公開の宣言はありません
  [1]

## 読み込み

import の循環は、循環を閉じた import 文の位置で報告し、循環に含まれるファイルだけを並べる。
自分自身の import も循環である:

  $ cat > cyc_a.kel <<'KEL'
  > from "./cyc_b" import b
  > pub let a: Int32 = 1
  > KEL
  $ cat > cyc_b.kel <<'KEL'
  > from "./cyc_c" import c
  > pub let b: Int32 = 1
  > KEL
  $ cat > cyc_c.kel <<'KEL'
  > from "./cyc_a" import a
  > pub let c: Int32 = 1
  > KEL
  $ diktor cyc_a.kel
  ! cyc_c.kel:1:1: import エラー: import が循環しています: cyc_a.kel → cyc_b.kel → cyc_c.kel → cyc_a.kel
  [1]
  $ printf 'from "./cyc_b" import b\n' > outer.kel
  $ diktor outer.kel
  ! cyc_a.kel:1:1: import エラー: import が循環しています: cyc_b.kel → cyc_c.kel → cyc_a.kel → cyc_b.kel
  [1]
  $ printf 'from "./self" import x\npub let x: Int32 = 1\n' > self.kel
  $ diktor self.kel
  ! self.kel:1:1: import エラー: import が循環しています: self.kel → self.kel
  [1]

パスの書き方のエラーと、import 先が見つからない場合。見つからないときは、探したファイルを括弧の中に示す。
表示するパスは、import を書いたファイルの位置を基準にして、. と .. を取り除いたものである:

  $ printf 'from "./nothere" import x\n' > nf.kel
  $ diktor nf.kel
  ! nf.kel:1:1: import エラー: import 先が見つかりません: ./nothere(nothere.kel)
  [1]
  $ mkdir -p up/lib
  $ printf 'from "../none" import x\n' > up/lib/m.kel
  $ printf 'from "./lib/m" import x\n' > up/main.kel
  $ diktor up/main.kel
  ! up/lib/m.kel:1:1: import エラー: import 先が見つかりません: ../none(up/none.kel)
  [1]
  $ printf 'from "C:/x" import x\n' > col.kel
  $ diktor col.kel
  ! col.kel:1:1: import エラー: import のパスにコロンは書けません("kel:" などの接頭辞は予約されています): C:/x
  [1]
  $ printf 'from "/etc/x" import x\n' > abs.kel
  $ diktor abs.kel
  ! abs.kel:1:1: import エラー: import のパスに絶対パスは書けません: /etc/x
  [1]
  $ printf 'from "./lib/leaf.kel" import base\n' > ext.kel
  $ diktor ext.kel
  ! ext.kel:1:1: import エラー: import のパスに拡張子 .kel は書きません: ./lib/leaf.kel
  [1]
  $ cat > bs.kel <<'KEL'
  > from "lib\\a" import x
  > KEL
  $ diktor bs.kel
  ! bs.kel:1:1: import エラー: import のパスの区切りは / です: lib\a
  [1]
  $ printf 'from "./a/../b" import x\n' > comp.kel
  $ diktor comp.kel
  ! comp.kel:1:1: import エラー: import のパスの要素が不正です: ./a/../b
  [1]
  $ printf 'from "./../b" import x\n' > mix.kel
  $ diktor mix.kel
  ! mix.kel:1:1: import エラー: import のパスの ./ と ../ は混ぜられません: ./../b
  [1]

./ でも ../ でも始まらないパスは、検索パス(--import-path)の中を探す。検索パスの既定は空である。
複数のディレクトリで見つかればエラーにし、候補を --import-path を書いた順に並べる。
同じファイルを、表記の違う複数の検索パスで見つけたときは、1 つと数える:

  $ mkdir -p sp/std alt/std
  $ printf 'pub let x: Int32 = 1\n' > sp/std/list.kel
  $ cp sp/std/list.kel alt/std/list.kel
  $ printf 'from "std/list" import x\nlet y: Int32 = x\n' > usesp.kel
  $ diktor usesp.kel
  ! usesp.kel:1:1: import エラー: import 先が検索パスに見つかりません: std/list
  [1]
  $ diktor --import-path sp --import-path alt usesp.kel
  ! usesp.kel:1:1: import エラー: import 先が検索パスに複数あります: std/list(sp/std/list.kel、alt/std/list.kel)
  [1]
  $ diktor --import-path alt --import-path sp usesp.kel
  ! usesp.kel:1:1: import エラー: import 先が検索パスに複数あります: std/list(alt/std/list.kel、sp/std/list.kel)
  [1]

コマンド行で連結したファイルは import できない。import 先を開けないときは終了コード 64 で終了する:

  $ printf 'pub let x: Int32 = 1\n' > ca.kel
  $ printf 'from "./ca" import x\n' > cb.kel
  $ diktor ca.kel cb.kel
  ! cb.kel:1:1: import エラー: コマンド行で連結したファイルは import できません: ./ca
  [1]
  $ mkdir -p dir.kel
  $ printf 'from "./dir" import x\n' > dd.kel
  $ diktor dd.kel
  diktor: ファイルを開けません: dir.kel: Is a directory
  [64]

## ファイルの名前空間

型を import すると、そのコンストラクタも使えるようになる。
import 先の非公開の補助関数は、import した側の同名の関数と衝突せず、それぞれが自分のファイルの helper を使う(出力は 4.0 と ok!)。
非公開の補助関数は、import した側からは見えない:

  $ mkdir -p ok/lib
  $ cat > ok/lib/shape.kel <<'KEL'
  > pub newtype Shape = Circle(Float64) | Square(Float64)
  > let helper(x: Float64): Float64 = x * x
  > pub let area(s: Shape): Float64 = s match {
  >   case Circle(r) => 3.0 * helper(r)
  >   case Square(a) => helper(a)
  > }
  > KEL
  $ cat > ok/main.kel <<'KEL'
  > from "./lib/shape" import { Shape, area, }
  > let helper(x: String): String = x + "!"
  > echoln(show(area(Square(2.0))))
  > echoln(helper("ok"))
  > KEL
  $ (cd ok && diktor main.kel)
  4.0
  ok!
  $ printf 'from "./lib/shape" import area\nlet h: Float64 = helper(2.0)\n' > ok/priv.kel
  $ (cd ok && diktor priv.kel)
  ! priv.kel:2:18: 型エラー: 未束縛の変数: helper
  [1]

ダイヤモンド形の import では、共有されるファイルを 1 回だけ初期化し、依存される側のファイルから順に初期化する。
from と import の間で改行してもよい:

  $ mkdir -p dia/lib
  $ cat > dia/lib/leaf.kel <<'KEL'
  > echoln("init leaf")
  > pub let base: Int32 = 10
  > KEL
  $ cat > dia/lib/left.kel <<'KEL'
  > from "./leaf" import base
  > echoln("init left")
  > pub let l: Int32 = base + 1
  > KEL
  $ cat > dia/lib/right.kel <<'KEL'
  > from "./leaf" import base
  > echoln("init right")
  > pub let r: Int32 = base + 2
  > KEL
  $ cat > dia/main.kel <<'KEL'
  > from "./lib/left" import l
  > from "./lib/right"
  >   import { r, }
  > echoln("init main")
  > echoln(show(l + r))
  > KEL
  $ (cd dia && diktor main.kel)
  init leaf
  init left
  init right
  init main
  23

初期化の順序は、import を書いた順で決まる:

  $ cat > dia/main2.kel <<'KEL'
  > from "./lib/right" import r
  > from "./lib/left" import l
  > echoln("init main")
  > echoln(show(l + r))
  > KEL
  $ (cd dia && diktor main2.kel)
  init leaf
  init right
  init left
  init main
  23

公開されていない名前と、存在しない名前の import。pub のない module は import できない:

  $ mkdir -p pv/lib
  $ cat > pv/lib/a.kel <<'KEL'
  > let hidden: Int32 = 1
  > pub let shown: Int32 = 2
  > module Inner { pub let f(x: Int32): Int32 = x }
  > KEL
  $ printf 'from "./lib/a" import hidden\n' > pv/m1.kel
  $ (cd pv && diktor m1.kel)
  ! m1.kel:1:23: import エラー: ./lib/a の hidden は公開されていません
  [1]
  $ printf 'from "./lib/a" import Nope\n' > pv/m2.kel
  $ (cd pv && diktor m2.kel)
  ! m2.kel:1:23: import エラー: ./lib/a に Nope という公開の宣言はありません
  [1]
  $ printf 'from "./lib/a" import Inner.f\n' > pv/m3.kel
  $ (cd pv && diktor m3.kel)
  ! m3.kel:1:23: import エラー: ./lib/a の Inner は公開されていません
  [1]

import M.n の M が module でない宣言の名前のときは、公開されていてもいなくても、module でないと診断する。
同じ名前の型があっても、公開されていない module があれば、公開されていないと診断する:

  $ cat > pv/lib/b.kel <<'KEL'
  > pub type class K[A] { val km: (A) => String }
  > pub newtype N = MkN(Int32)
  > pub effect E = { op: () => Unit }
  > pub type T = Int32
  > type class H[A] { val hm: (A) => String }
  > pub newtype Q = MkQ(Int32)
  > module Q { pub let f: Int32 = 1 }
  > KEL
  $ for n in K.km N.f E.op T.x H.hm Q.f; do printf 'from "./lib/b" import %s\n' $n > pv/m4.kel; (cd pv && diktor m4.kel); done
  ! m4.kel:1:23: import エラー: ./lib/b の K は module ではありません
  ! m4.kel:1:23: import エラー: ./lib/b の N は module ではありません
  ! m4.kel:1:23: import エラー: ./lib/b の E は module ではありません
  ! m4.kel:1:23: import エラー: ./lib/b の T は module ではありません
  ! m4.kel:1:23: import エラー: ./lib/b の H は module ではありません
  ! m4.kel:1:23: import エラー: ./lib/b の Q は公開されていません
  [1]

名前の衝突。2 つの import が別々の宣言を同じ名前で束縛するとエラーになる。
シンボリックリンクを通した別のパスで、同じ宣言を重ねて束縛するのはエラーにならない。
import した名前と同じ名前をトップレベルで宣言することと、import した型のコンストラクタと同じ名前のコンストラクタを宣言することもエラーになる:

  $ mkdir -p cl/lib
  $ printf 'pub let f(x: Int32): Int32 = x\npub newtype T = Leaf\n' > cl/lib/a.kel
  $ printf 'pub let f(x: Int32): Int32 = x + 1\nnewtype V = Leaf\n' > cl/lib/b.kel
  $ printf 'from "./lib/a" import f\nfrom "./lib/b" import f\n' > cl/m1.kel
  $ (cd cl && diktor m1.kel)
  ! m1.kel:2:23: import エラー: f は ./lib/a からも import しています(別の宣言です)
  [1]
  $ ln -s lib cl/lib2
  $ printf 'from "./lib/a" import f\nfrom "./lib2/a" import f\nlet y: Int32 = f(1)\n' > cl/m2.kel
  $ (cd cl && diktor --type-check m2.kel)
  y : Int32
  $ printf 'from "./lib/a" import f\nlet f(x: Int32): Int32 = x\n' > cl/m3.kel
  $ (cd cl && diktor m3.kel)
  ! m3.kel:2:1: 型エラー: f は import した名前と同じです
  [1]
  $ printf 'from "./lib/a" import T\nnewtype W = Leaf\n' > cl/m5.kel
  $ (cd cl && diktor m5.kel)
  ! m5.kel:2:1: 型エラー: コンストラクタ Leaf は import した型 T のコンストラクタと同じ名前です
  [1]

コンストラクタの名前は、ファイルごとに一意であればよい。lib/a.kel と lib/b.kel はどちらも Leaf を持つが、b の型を import しなければ衝突しない。
2 つのファイルをコマンド行で連結すると 1 個のファイルとして扱うので、衝突する:

  $ printf 'from "./lib/a" import T\nfrom "./lib/b" import f\nlet t: T = Leaf\n' > cl/m4.kel
  $ (cd cl && diktor --type-check m4.kel)
  t : T
  $ (cd cl && diktor --type-check lib/a.kel lib/b.kel)
  ! lib/b.kel:2:1: 型エラー: コンストラクタ Leaf が二重に宣言されています(コンストラクタ名はファイルの中で一意)
  [1]

別々のファイルで宣言した同じ名前の型は、別の型である。1 つの診断に両方が現れるときは、ファイル名を添えて区別する:

  $ printf 'pub newtype T = T1\npub let v: T = T1\n' > cl/lib/t.kel
  $ printf 'from "./lib/t" import v\nnewtype T = T2\nlet w: T = v\n' > cl/m6.kel
  $ (cd cl && diktor m6.kel)
  ! m6.kel:3:5: 型エラー: 注釈された型を満たしません(型が一致しません: T(m6.kel) と T(lib/t.kel))
  [1]

## インスタンスと孤児規則

インスタンスは、import で指定しなくても見える。
インスタンスは、クラスか型を宣言したファイルにだけ書ける。クラスも型も標準環境のものであるインスタンスは、標準環境だけが持てる。
標準環境は Eq[List[_]] と Eq[Option[_]] を持つ:

  $ mkdir -p or/lib
  $ cat > or/lib/p.kel <<'KEL'
  > pub newtype P = P(Int32)
  > type instance Show[P] { let show(p) = p match { case P(n) => "P" + show(n) } }
  > KEL
  $ printf 'pub newtype Q = Q(Int32)\n' > or/lib/q.kel
  $ printf 'from "./lib/p" import P\necholn(show(P(1)))\n' > or/m1.kel
  $ (cd or && diktor m1.kel)
  P1
  $ printf 'from "./lib/q" import Q\ntype instance Show[Q] { let show(q) = "Q" }\n' > or/m2.kel
  $ (cd or && diktor m2.kel)
  ! m2.kel:2:1: 型エラー: Show[Q] のインスタンスは、Show か Q を宣言したファイルにだけ書けます
  [1]
  $ printf 'type instance[A: Ord] Ord[List[_]] { let lt(a, b) = true\nlet le(a, b) = true\nlet gt(a, b) = true\nlet ge(a, b) = true }\n' > or/m3.kel
  $ (cd or && diktor m3.kel)
  ! m3.kel:1:1: 型エラー: Ord[List] のインスタンスは、Ord か List を宣言したファイルにだけ書けます
  [1]
  $ printf 'echoln(show(Cons(1, Nil) == Cons(1, Nil)))\necholn(show(Some(1) == None))\n' > or/m4.kel
  $ (cd or && diktor m4.kel)
  true
  false

## ロード時のエフェクト

import したファイルのトップレベルも、起点と同じ閉じた行で検査する。
診断の位置は、import したファイルの中を指す:

  $ mkdir -p fx/lib
  $ printf 'perform print("x")\npub let v: Int32 = 1\n' > fx/lib/bad.kel
  $ printf 'from "./lib/bad" import v\n' > fx/m1.kel
  $ (cd fx && diktor m1.kel)
  ! lib/bad.kel:1:1: 型エラー: エフェクト Print をここでは実行できません(ラベル Print がありません(行は閉じています))
  [1]

## 宣言の種類

型エイリアス、エフェクト、クラス、pub module を import できる。
クラスのメソッドは修飾名でも非修飾名でも呼び出せ、import した側で宣言した型にインスタンスを書ける。
module の値と型は修飾名で参照し、module と同名の型(コンパニオン型)は module 名だけで参照できる。module の中の非公開の値は見えない。
import した側の --type-check は起点の束縛だけを表示する。
import したファイルの警告には、先頭にファイル名を付ける:

  $ mkdir -p kind/lib
  $ cat > kind/lib/k.kel <<'KEL'
  > pub newtype Box[A] = Box(A)
  > pub type Pair[A] = (A, A)
  > pub effect Log = { log: (String) => {} }
  > pub type class Named[A] { val name: (A) => String }
  > type instance[A] Named[Box[_]] { let name(b) = "box" }
  > pub module M {
  >   pub newtype M = Mk(Int32)
  >   pub let get(m: M): Int32 = m match { case Mk(n) => n }
  >   let secret: Int32 = 7
  > }
  > pub let swap(p: Pair[Int32]): Pair[Int32] = p match { case (a, b) => (b, a) }
  > pub let run_log[A](f: () => A @ {Log, Print}): A @ Print = f() handle { case log(s) => { println(s); resume() } }
  > let first(x: Option[Int32]): Int32 = x match { case Some(n) => n }
  > KEL
  $ cat > kind/main.kel <<'KEL'
  > from "./lib/k" import { Box, Pair, Log, Named, M, swap, run_log }
  > newtype Mine = Mine(Int32)
  > type instance Named[Mine] { let name(m) = "mine" }
  > let p: Pair[Int32] = swap((1, 2))
  > echoln(p match { case (a, b) => show(a) + show(b) })
  > echoln(name(Box(1)) + " " + Named.name(Mine(3)))
  > let mm: M = M.Mk(4)
  > echoln(show(M.get(mm)))
  > with_stdout { run_log { perform log("logged"); 0 } }
  > KEL
  $ (cd kind && diktor main.kel)
  ⚠ lib/k.kel: match が非網羅的です。たとえば None が漏れています
  21
  box mine
  4
  logged
  $ (cd kind && diktor --type-check main.kel)
  ⚠ lib/k.kel: match が非網羅的です。たとえば None が漏れています
  p : (Int32, Int32)
  _ : {}
  _ : {}
  mm : M.M
  _ : {}
  _ : Int32
  $ printf 'from "./lib/k" import M\nlet s: Int32 = M.secret\n' > kind/sec.kel
  $ (cd kind && diktor sec.kel 2>&1 | tail -1)
  ! sec.kel:2:16: 型エラー: 未束縛の変数: M.secret

import M.n は module M の公開の宣言 n だけを束縛し、M 自体は束縛しない:

  $ printf 'from "./lib/k" import M.get\nlet g = get\nlet h = M.get\n' > kind/mem.kel
  $ (cd kind && diktor mem.kel 2>&1 | tail -1)
  ! mem.kel:3:9: 型エラー: 未束縛の変数: M.get
  $ printf 'from "./lib/k" import { M, M.get }\nlet g: Int32 = get(M.Mk(1))\n' > kind/mem2.kel
  $ (cd kind && diktor --type-check mem2.kel 2>&1 | tail -1)
  g : Int32

module を複数のブロックに分けて書いても、import M.n はどのブロックの公開の宣言も束縛できる。
値も、型とコンストラクタも同じである:

  $ mkdir blk blk/lib
  $ cat > blk/lib/m.kel <<'KEL'
  > pub module M { pub let a: Int32 = 1; pub newtype T = T1(Int32) }
  > pub let a: Int32 = 100
  > pub module M { pub let b: Int32 = M.a + 10; pub newtype U = U1(Int32); let c: Int32 = 3 }
  > KEL
  $ printf 'from "./lib/m" import { M.a, M.b, M.T, M.U }\nlet f(t: T, u: U): Int32 = (t, u) match { case (T1(x), U1(y)) => x + y }\necholn(show(a) + " " + show(b) + " " + show(f(T1(3), U1(4))))\n' > blk/v1.kel
  $ (cd blk && diktor v1.kel); echo "exit: $?"
  1 11 7
  exit: 0
  $ (cd blk && diktor --via-ir v1.kel); echo "exit: $?"
  1 11 7
  exit: 0

2 つ目以降のブロックの公開されていない宣言と、どのブロックにもない名前は、診断で区別する:

  $ printf 'from "./lib/m" import M.c\n' > blk/v2.kel
  $ (cd blk && diktor v2.kel); echo "exit: $?"
  ! v2.kel:1:23: import エラー: ./lib/m の M.c は公開されていません
  exit: 1
  $ printf 'from "./lib/m" import M.d\n' > blk/v3.kel
  $ (cd blk && diktor v3.kel); echo "exit: $?"
  ! v3.kel:1:23: import エラー: ./lib/m に M.d という公開の宣言はありません
  exit: 1

module の中に同じ名前の公開の値が 2 個以上あるときは、最後の宣言を束縛する。
別々のブロックにあっても、1 個のブロックの中にあっても、M.n と書いて参照したときと同じ宣言になる。
前の宣言を参照していた関数は、前の値のままである:

  $ cat > blk/lib/s.kel <<'KEL'
  > pub module M { pub let a: Int32 = 1; pub let g(): Int32 = a }
  > pub module M { pub let a: String = "two" }
  > pub module N { pub let a: Int32 = 1; pub let a: Int32 = 2 }
  > KEL
  $ printf 'from "./lib/s" import { M, M.a, M.g }\necholn(a + " " + M.a + " " + show(g()) + " " + show(M.g()))\n' > blk/v4.kel
  $ (cd blk && diktor v4.kel); echo "exit: $?"
  two two 1 1
  exit: 0
  $ (cd blk && diktor --via-ir v4.kel); echo "exit: $?"
  two two 1 1
  exit: 0
  $ printf 'from "./lib/s" import { N, N.a }\necholn(show(a) + " " + show(N.a))\n' > blk/v5.kel
  $ (cd blk && diktor v5.kel); echo "exit: $?"
  2 2
  exit: 0

公開の値の後ろに、同じ名前の公開されていない値があっても、import M.n が束縛するのは公開の値である:

  $ printf 'pub module M { pub let a: Int32 = 1 }\npub module M { let a: Int32 = 2 }\n' > blk/lib/p.kel
  $ printf 'from "./lib/p" import M.a\necholn(show(a))\n' > blk/v6.kel
  $ (cd blk && diktor v6.kel); echo "exit: $?"
  1
  exit: 0

import M で修飾して参照したときも、同じ公開の値を指す。
module の中の参照は、それぞれの位置で見える宣言を指す:

  $ cat > blk/lib/q.kel <<'KEL'
  > pub module P { let a: Int32 = 1; pub let g(): Int32 = a }
  > pub module P { pub let a: Int32 = 2 }
  > module P { let a: Int32 = 3; let b: Int32 = 4 }
  > pub module P { pub let h(): Int32 = a }
  > KEL
  $ printf 'from "./lib/q" import { P, P.a }\necholn(show(P.a) + " " + show(a) + " " + show(P.g()) + " " + show(P.h()))\n' > blk/v7.kel
  $ (cd blk && diktor v7.kel); echo "exit: $?"
  2 2 1 3
  exit: 0
  $ (cd blk && diktor --via-ir v7.kel); echo "exit: $?"
  2 2 1 3
  exit: 0
  $ printf 'from "./lib/q" import P\necholn(show(P.b))\n' > blk/v8.kel
  $ (cd blk && diktor v8.kel); echo "exit: $?"
  ! v8.kel:2:13: 型エラー: 未束縛の変数: P.b
  exit: 1

コマンド行で連結したファイルは全体で 1 個の起点になり、どのファイルの先頭に書いた import も全体から見える:

  $ printf 'pub let y: Int32 = 2\n' > cy.kel
  $ printf 'pub let w: Int32 = 3\n' > cw.kel
  $ printf 'from "./cw" import w\nlet x0: Int32 = w\n' > c1.kel
  $ printf 'from "./cy" import y\nlet z: Int32 = y + x0 + w\n' > c2.kel
  $ diktor --type-check c1.kel c2.kel
  x0 : Int32
  z : Int32

module と同じ名前の型(コンパニオン型)には、import した型と同じ名前を付けられない。
同じ名前の extern は、別々のファイルでそれぞれ宣言できる。import した extern と同じ名前の extern を、module の中でも宣言できる:

  $ mkdir -p co/lib
  $ printf 'pub newtype C = C1\n' > co/lib/c.kel
  $ printf 'from "./lib/c" import C\nmodule C { pub newtype C = C2 }\n' > co/m1.kel
  $ (cd co && diktor m1.kel)
  ! m1.kel:2:12: 型エラー: module C のコンパニオン型 C は既存の型 C と同名です(module 内の型とトップレベルの型は同名にできません)
  [1]
  $ printf 'pub extern "C" let sqrt(x: Float64): Float64 @ Blocking\npub let one: Int32 = 1\n' > co/lib/e.kel
  $ printf 'from "./lib/e" import one\nextern "C" let sqrt(x: Float64): Float64 @ Blocking\nlet r: Int32 = one\n' > co/m2.kel
  $ (cd co && diktor --type-check m2.kel)
  sqrt : (Float64) => Float64 @ {Blocking}
  r : Int32
  $ printf 'from "./lib/e" import sqrt\nmodule N { pub extern "C" let sqrt(x: Float64): Float64 @ Blocking }\n' > co/m3.kel
  $ (cd co && diktor m3.kel)

公開されるのは pub を付けた宣言だけである。
pub の束縛の後ろに同名の非公開の束縛を置いても、import されるのは pub の束縛である:

  $ mkdir -p pubv/lib
  $ printf 'pub let x: Int32 = 1\nlet x: String = "private"\n' > pubv/lib/a.kel
  $ printf 'from "./lib/a" import x\nlet y = x\n' > pubv/m1.kel
  $ (cd pubv && diktor --type-check m1.kel)
  y : Int32

module を import すると、コンパニオン型の名前も型として束縛される。そのため、同じ名前の型は宣言できない:

  $ mkdir -p cmp/lib
  $ printf 'pub module M { pub newtype M = Ma(Int32) }\n' > cmp/lib/a.kel
  $ printf 'from "./lib/a" import M\nnewtype M = Mine(String)\n' > cmp/m1.kel
  $ (cd cmp && diktor m1.kel)
  ! m1.kel:2:1: 型エラー: M は import した名前と同じです
  [1]

import したクラスのメソッドの非修飾名は、値の名前として扱う。
同名のメソッドを持つ 2 つのクラスは、同じファイルで宣言できないのと同じく、両方を import することもできない:

  $ mkdir -p mth/lib
  $ printf 'pub type class P[A] { val pp: (A) => String }\n' > mth/lib/a.kel
  $ printf 'pub type class Q[A] { val pp: (A) => Int32 }\n' > mth/lib/b.kel
  $ printf 'from "./lib/a" import P\nfrom "./lib/b" import Q\n' > mth/m1.kel
  $ (cd mth && diktor m1.kel)
  ! m1.kel:2:23: import エラー: pp は ./lib/a からも import しています(別の宣言です)
  [1]

シンボリックリンクの下にある .. は、パスの表記の上で取り除くと別のファイルを指すことがある。
そのときは、.. を取り除かないパスで報告する:

  $ mkdir -p sym/real/deep/lib
  $ printf 'pub let v: Int32 = "s"\n' > sym/real/deep/b.kel
  $ printf 'from "../b" import v\npub let w: Int32 = v\n' > sym/real/deep/lib/a.kel
  $ printf 'pub let v: Int32 = 1\n' > sym/b.kel
  $ ln -s real/deep/lib sym/lib
  $ printf 'from "./lib/a" import w\n' > sym/main.kel
  $ (cd sym && diktor main.kel)
  ! lib/../b.kel:1:9: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と String)
  [1]

同じファイルに同じ名前の pub の値が 2 つあるときは、後の宣言が前の宣言を隠すので、後の宣言が import される:

  $ mkdir -p twice/lib
  $ printf 'pub let x: Int32 = 1\npub let x: String = "second"\n' > twice/lib/a.kel
  $ printf 'from "./lib/a" import x\nlet y = x\n' > twice/m1.kel
  $ (cd twice && diktor --type-check m1.kel)
  y : String

import した型クラスのメソッドの名前は値の名前として扱うので、同じ名前の値を別の import で束縛することはできない。
トップレベルで宣言した値は、メソッドの非修飾名を隠せる:

  $ printf 'pub let pp(x: Int32): String = "value"\n' > mth/lib/v.kel
  $ printf 'from "./lib/a" import P\nfrom "./lib/v" import pp\n' > mth/m2.kel
  $ (cd mth && diktor m2.kel)
  ! m2.kel:2:23: import エラー: pp は ./lib/a からも import しています(別の宣言です)
  [1]
  $ printf 'type instance P[Int32] { let pp(x: Int32): String = "method" }\n' >> mth/lib/a.kel
  $ printf 'from "./lib/a" import P\nlet pp(x: Int32): String = "own"\necholn(pp(1))\necholn(P.pp(1))\n' > mth/m3.kel
  $ (cd mth && diktor m3.kel)
  own
  method

== 同じ名前の型クラスとモジュールの修飾名(§15.4)

型クラス M とモジュール M は種類の違う名前なので、別々のファイルから import しても両方を参照できる。
M.test は型クラスのメソッドを、M.other はモジュールの値を指し、import の順序によらない。
型とコンストラクタの修飾名(M.T、M.Mk)は、モジュールだけを指す。
modo.kel の公開していない test は、メソッドの test と衝突しない:

  $ mkdir -p qn
  $ printf 'pub type class M[A] { val test: (A) => String }\ntype instance M[Int32] { let test(x) = "class" }\n' > qn/cls.kel
  $ printf 'pub module M {\n  pub let test(x: Int32): String = "module"\n  pub let other(x: Int32): String = "other"\n}\n' > qn/mod.kel
  $ printf 'pub module M {\n  pub let other(x: Int32): String = "other"\n  pub newtype T = Mk(Int32)\n  pub type Al = Int32\n  let test(x: Int32): String = "hidden"\n  newtype H = Hx(Int32)\n}\n' > qn/modo.kel
  $ printf 'pub type class M[A] { val test: (A) => String }\ntype instance M[Int32] { let test(x) = "class" }\npub module M { pub let other(x: Int32): String = "other" }\n' > qn/both.kel
  $ printf 'from "./cls" import M\nfrom "./modo" import M\necholn(M.test(1) + " " + M.other(1) + " " + test(1))\nlet t: M.T = M.Mk(3)\nlet n: M.Al = t match { case M.Mk(x) => x }\necholn(show(n))\n' > qn/a01.kel
  $ printf 'from "./modo" import M\nfrom "./cls" import M\necholn(M.test(1) + " " + M.other(1) + " " + test(1))\nlet t: M.T = M.Mk(3)\nlet n: M.Al = t match { case M.Mk(x) => x }\necholn(show(n))\n' > qn/a02.kel
  $ printf 'from "./both" import M\necholn(M.other(1) + " " + M.test(1))\n' > qn/a03.kel
  $ (cd qn && for f in a01 a02 a03; do echo "$f:"; diktor $f.kel; done)
  a01:
  class other class
  3
  a02:
  class other class
  3
  a03:
  other class

import した型クラスと自分のモジュール、import したモジュールと自分の型クラスでも同じである。
起点でないファイル(a05mid、a06mid)に書いても変わらない:

  $ printf 'from "./cls" import M\nmodule M {\n  let own(x: Int32): String = "own"\n  pub newtype T = Mk(Int32)\n  pub let z(): String = M.own(1) + M.test(1)\n}\nlet t: M.T = M.Mk(4)\necholn(M.z() + " " + M.test(1) + " " + (t match { case M.Mk(x) => show(x) }))\n' > qn/a04.kel
  $ printf 'from "./cls" import M\npub module M {\n  let own(x: Int32): String = "own"\n  pub newtype T = Mk(Int32)\n  pub let z(): String = M.own(1) + M.test(1)\n}\npub let t: M.T = M.Mk(4)\n' > qn/a05mid.kel
  $ printf 'from "./a05mid" import { M, t }\nfrom "./cls" import M\nlet u: M.T = t\necholn(M.z() + " " + M.test(1) + " " + (u match { case M.Mk(x) => show(x) }))\n' > qn/a05.kel
  $ printf 'from "./modo" import M\ntype class M[A] { val meth: (A) => String }\ntype instance M[Int32] { let meth(x) = "meth" }\nlet t: M.T = M.Mk(5)\necholn(M.meth(1) + " " + M.other(1) + " " + (t match { case M.Mk(x) => show(x) }))\n' > qn/a06.kel
  $ printf 'from "./modo" import M\npub type class M[A] { val meth: (A) => String }\ntype instance M[Int32] { let meth(x) = "meth" }\npub let s(): String = M.meth(1) + " " + M.other(1)\n' > qn/a06mid.kel
  $ printf 'from "./a06mid" import s\necholn(s())\n' > qn/a06x.kel
  $ (cd qn && for f in a04 a05 a06 a06x; do echo "$f:"; diktor $f.kel; done)
  a04:
  ownclass class 4
  a05:
  ownclass class 4
  a06:
  meth other 5
  a06x:
  meth other

コンパニオン型を持つモジュールと同じ名前の型クラス(a10、a11)、コンパニオン型のないモジュールと同じ名前の型クラスとエフェクト(a15、a16)を合わせて import する形と、
型クラスとモジュールの値 M.other を import する形(a14):

  $ printf 'pub module C {\n  pub newtype C = Cc(Int32)\n  pub let mk(): C = Cc(7)\n  pub let get(c: C): Int32 = c match { case Cc(x) => x }\n}\n' > qn/comp.kel
  $ printf 'pub type class C[A] { val tag: (A) => String }\ntype instance C[Int32] { let tag(x) = "tag" }\n' > qn/compc.kel
  $ printf 'from "./comp" import C\nfrom "./compc" import C\nlet a: C = C.mk()\nlet b: C.C = C.Cc(3)\nlet s[A: C](x: A): String = C.tag(x)\necholn(show(C.get(a) + C.get(b)) + " " + C.tag(1) + " " + s(1))\n' > qn/a10.kel
  $ printf 'from "./compc" import C\nfrom "./comp" import C\nlet a: C = C.mk()\nlet b: C.C = C.Cc(3)\nlet s[A: C](x: A): String = C.tag(x)\necholn(show(C.get(a) + C.get(b)) + " " + C.tag(1) + " " + s(1))\n' > qn/a11.kel
  $ printf 'pub effect M = { ask: () => Int32 }\n' > qn/eff.kel
  $ printf 'from "./eff" import M\nfrom "./modo" import M\nfrom "./cls" import M\nlet r: Int32 = perform M.ask() handle { case M.ask() => resume(5) }\necholn(show(r) + " " + M.other(1) + " " + M.test(1))\n' > qn/a15.kel
  $ printf 'from "./cls" import M\nfrom "./modo" import M\nfrom "./eff" import M\nlet r: Int32 = perform M.ask() handle { case M.ask() => resume(5) }\necholn(show(r) + " " + M.other(1) + " " + M.test(1))\n' > qn/a16.kel
  $ printf 'from "./cls" import M\nfrom "./modo" import M.other\necholn(M.test(1) + " " + other(1))\n' > qn/a14.kel
  $ (cd qn && for f in a10 a11 a15 a16 a14; do echo "$f:"; diktor $f.kel; done)
  a10:
  10 tag tag
  a11:
  10 tag tag
  a15:
  5 other class
  a16:
  5 other class
  a14:
  class other

モジュールの値と型クラスのメソッドが同じ名前を持つときは、その名前を使わなくてもエラーになる。
import どうしなら import エラー(r01、r02)、自分の宣言が関わるなら型エラーである。
自分のモジュールでは、pub のない値(r04)、let rec(r05)、extern(r06)も数える。
r08 では、import されるファイルの中で衝突する:

  $ printf 'from "./cls" import M\nfrom "./mod" import M\necholn(M.test(1))\n' > qn/r01.kel
  $ printf 'from "./mod" import M\nfrom "./cls" import M\necholn(M.test(1))\n' > qn/r02.kel
  $ printf 'from "./cls" import M\nmodule M { pub let test(x: Int32): String = "own" }\necholn(M.test(1))\n' > qn/r03.kel
  $ printf 'from "./cls" import M\nmodule M { let test(x: Int32): String = "own" }\necholn(M.test(1))\n' > qn/r04.kel
  $ printf 'from "./cls" import M\nmodule M { let rec test(x: Int32): String = test(x) }\n' > qn/r05.kel
  $ printf 'from "./cls" import M\nmodule M { extern "C" let test(x: Float64): Float64 @ Blocking }\n' > qn/r06.kel
  $ printf 'from "./mod" import M\ntype class M[A] { val test: (A) => String }\n' > qn/r07.kel
  $ printf 'from "./cls" import M\npub module M { let test(x: Int32): String = "own"\n  pub let z(): String = M.test(1) }\n' > qn/r08mid.kel
  $ printf 'from "./r08mid" import M\necholn(M.z())\n' > qn/r08.kel
  $ (cd qn && for f in r01 r02 r03 r04 r05 r06 r07 r08; do diktor $f.kel; echo "exit: $?"; done)
  ! r01.kel:2:21: import エラー: M.test は ./cls からも import しています(別の宣言です)
  exit: 1
  ! r02.kel:2:21: import エラー: M.test は ./mod からも import しています(別の宣言です)
  exit: 1
  ! r03.kel:2:12: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! r04.kel:2:12: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! r05.kel:2:12: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! r06.kel:2:12: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! r07.kel:2:1: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1
  ! r08mid.kel:2:16: 型エラー: module M の test は型クラス M のメソッド test と修飾名が衝突します(module か メソッドを改名してください)
  exit: 1

1 個のモジュールが同じ名前の値を 2 回以上宣言する形は、衝突に数えない:

  $ printf 'pub module M { pub let a: Int32 = 1; pub let a: Int32 = 2 }\npub module M { pub let a: Int32 = 3 }\n' > qn/two.kel
  $ printf 'from "./two" import M\nfrom "./two" import { M, M.a }\necholn(show(M.a) + " " + show(a))\n' > qn/a09.kel
  $ (cd qn && for f in a09; do echo "$f:"; diktor $f.kel; done)
  a09:
  3 3

== ファイルの外から見えない型(§15.4)

公開の型クラス M を import しても、同じファイルの pub のないモジュール M の型、エイリアス、行のエイリアスは、M.T の形で参照できない:

  $ printf 'pub type class M[A] { val test: (A) => String }\nmodule M {\n  pub newtype Secret = Mk(Int32)\n  pub type Al = Int32\n  pub type Row: EffectRow = {Console}\n  pub newtype M = MM(Int32)\n  pub let mk(): Secret = Mk(1)\n}\npub let get(): M.Secret = M.mk()\n' > qn/priv.kel
  $ printf 'from "./priv" import M\nlet f(x: M.Secret): Int32 = 1\n' > qn/r09a.kel
  $ printf 'from "./priv" import M\nlet f(x: M.Al): Int32 = 1\n' > qn/r09b.kel
  $ printf 'from "./priv" import M\nlet f(x: M.M): Int32 = 1\n' > qn/r09c.kel
  $ printf 'from "./priv" import M\nlet f(): Int32 @ {M.Row} = 1\n' > qn/r09d.kel
  $ printf 'from "./priv" import M\nlet f(): Int32 @ M.Row = 1\n' > qn/r09e.kel
  $ printf 'from "./priv" import M\ntype class Z[A] { val z: (A) => Int32 }\ntype instance Z[M.Secret] { let z(x) = 1 }\n' > qn/r09f.kel
  $ printf 'from "./priv" import M\npub type S = M.Secret\n' > qn/r09g.kel
  $ printf 'from "./priv" import M\necholn(show(M.mk()))\n' > qn/k3.kel
  $ (cd qn && for f in r09a r09b r09c r09d r09e r09f r09g k3; do diktor $f.kel; echo "exit: $?"; done)
  ! r09a.kel:2:10: 型エラー: 未知の型: M.Secret
  exit: 1
  ! r09b.kel:2:10: 型エラー: 未知の型: M.Al
  exit: 1
  ! r09c.kel:2:10: 型エラー: 未知の型: M.M
  exit: 1
  ! r09d.kel:2:18: 型エラー: 未知のエフェクト: M.Row
  exit: 1
  ! r09e.kel:2:18: 型エラー: 未知の型: M.Row
  exit: 1
  ! r09f.kel:3:1: 型エラー: 未知の型構成子: M.Secret
  exit: 1
  ! r09g.kel:2:14: 型エラー: 未知の型: M.Secret
  exit: 1
  ! k3.kel:2:13: 型エラー: 未束縛の変数: M.mk
  exit: 1

pub を付けないブロックの型も、公開していない型も、同じく未知の型になる(r10a、r10b、r11)。
公開のブロックに公開のエイリアスを置けば参照できる。
a13 の M.a は、import した側では pub を付けたブロックの値、ファイルの中では最後に書いた値を指す:

  $ printf 'module M { pub newtype T = Mk(Int32); pub type Al = Int32; pub let a: Int32 = 9 }\npub module M {\n  pub let a: Int32 = 1\n  pub let mk(): T = Mk(1)\n  pub let un(t: T): Int32 = t match { case Mk(x) => x }\n  pub type U = T\n  newtype H = Hx(Int32)\n}\nmodule M { pub let a: Int32 = 2 }\npub let r(): Int32 = M.a\n' > qn/blk.kel
  $ printf 'from "./blk" import M\nlet f(x: M.T): Int32 = 1\n' > qn/r10a.kel
  $ printf 'from "./blk" import M\nlet f(x: M.Al): Int32 = 1\n' > qn/r10b.kel
  $ printf 'from "./blk" import M\nlet f(x: M.H): Int32 = 1\n' > qn/r11.kel
  $ printf 'from "./blk" import M.T\n' > qn/k4.kel
  $ printf 'from "./blk" import { M, r }\nlet t: M.U = M.mk()\necholn(show(M.un(t)) + " " + show(M.a) + " " + show(r()))\n' > qn/a13.kel
  $ (cd qn && for f in r10a r10b r11 k4 a13; do diktor $f.kel; echo "exit: $?"; done)
  ! r10a.kel:2:10: 型エラー: 未知の型: M.T
  exit: 1
  ! r10b.kel:2:10: 型エラー: 未知の型: M.Al
  exit: 1
  ! r11.kel:2:10: 型エラー: 未知の型: M.H
  exit: 1
  ! k4.kel:1:21: import エラー: ./blk に M.T という公開の宣言はありません
  exit: 1
  1 1 2
  exit: 0

自分のモジュールが同じ名前の型を宣言していれば、M.T は自分の型を指す。
import 元の見えない型と取り違えないので、r12 は型が一致せず、v1 と use1 の演算は自分のエイリアスの幅になる:

  $ printf 'from "./priv" import { M, get }\nmodule M { pub newtype Secret = Own(Int32) }\nlet f(x: M.Secret): Int32 = 1\necholn(show(f(M.Own(1))))\n' > qn/a17.kel
  $ printf 'from "./priv" import { M, get }\nmodule M { pub newtype Secret = Own(Int32) }\nlet f(x: M.Secret): Int32 = 1\necholn(show(f(get())))\n' > qn/r12.kel
  $ printf 'pub type class M[A] { val test: (A) => String }\nmodule M { pub type Al = Int32 }\n' > qn/v1lib.kel
  $ printf 'from "./v1lib" import M\nmodule M { pub type Al = Int64 }\nlet x: M.Al = 2147483647\necholn(show(x + 1))\n' > qn/v1.kel
  $ printf 'pub type class M[A] { val m: (A) => String }\ntype instance M[Int32] { let m(x) = show(x) }\nmodule M { pub type Num = Int64 }\n' > qn/lib1.kel
  $ printf 'from "./lib1" import M\nmodule M { pub type Num = Int32 }\nlet a: M.Num = 2147483647\necholn(show(a + 1))\n' > qn/use1.kel
  $ (cd qn && for f in a17 r12 v1 use1; do diktor $f.kel; echo "exit: $?"; done)
  1
  exit: 0
  ! r12.kel:4:15: 型エラー: 型が一致しません: M.Secret(priv.kel) と M.Secret(r12.kel)
  exit: 1
  2147483648
  exit: 0
  -2147483648
  exit: 0

== 標準環境と同じ名前のモジュール(§15.3)

Array、Show、Ref という名前のモジュールに、標準環境にない名前を足して import すると、足した名前と標準環境の名前の両方を使える。
型クラスの名前が Array でも同じである:

  $ printf 'pub module Array { pub let second(a: Array[Int32]): Int32 = Array.get(a, 1) }\npub module Show { pub let extra(x: Int32): String = "extra" + Show.show(x) }\npub module Ref { pub let extra(x: Int32): String = "rextra" }\n' > qn/std1.kel
  $ printf 'from "./std1" import { Array, Show, Ref }\nlet arr: Array[Int32] = run h { MutableArray.freeze(MutableArray.new(3, 7)) }\necholn(show(Array.second(arr)) + " " + show(Array.length(arr)) + " " + show(Array.get(arr, 0)))\necholn(Show.extra(1) + " " + Show.show(2))\nlet f(): Int32 = run h { let r = Ref.new(1); Ref.get(r) }\necholn(Ref.extra(1) + " " + show(f()))\n' > qn/a07.kel
  $ printf 'pub type class Array[A] { val peek: (A) => String }\npub newtype P = P(Int32)\ntype instance Array[P] { let peek(x) = "peek" }\n' > qn/std2.kel
  $ printf 'from "./std2" import { Array, P }\nlet arr: Array[Int32] = run h { MutableArray.freeze(MutableArray.new(3, 7)) }\necholn(show(Array.length(arr)) + " " + Array.peek(P(1)))\n' > qn/a08.kel
  $ (cd qn && for f in a07 a08; do echo "$f:"; diktor $f.kel; done)
  a07:
  7 3 7
  extra1 2
  rextra 1
  a08:
  3 peek

== 修飾しない操作名と import(§13.3、§15.4)

import していないエフェクトは、修飾しない操作名の候補に数えない。
opx1 は lib3 の B を import していないので、perform ask は自分の A の操作を指す。
opx2 のように B を import すると、同じ名前の操作を持つエフェクトが 2 つ見えるので、修飾を求める:

  $ mkdir -p opn
  $ printf 'pub effect B = { ask: () => Int32 }\npub let g(): Int32 @ {B} = 0\npub let hb[T, E](k: () => T @ {B extends E}): T @ E = k() handle { case B.ask() => resume(2) }\n' > opn/lib3.kel
  $ printf 'pub effect Zed = { op: () => Int32 }\n' > opn/libz.kel
  $ printf 'pub effect Abc = { op: () => Int32 }\npub let hb(): Int32 @ Abc = perform op()\n' > opn/liba.kel
  $ printf 'from "./libz" import Zed\npub effect Xx = { op: () => Int32 }\n' > opn/libx.kel
  $ printf 'pub effect Abc = { op: () => Int32 }\nlet h0() = perform op()\npub let hc(): Int32 = h0() handle { case op() => resume(9) }\n' > opn/libp.kel
  $ printf 'from "./lib3" import { g, hb }\neffect A = { ask: () => Int32 }\nlet f() = { g(); let n = perform ask(); if false then perform A.ask() else 0; n }\nlet r = hb(fn() => f()) handle { case A.ask() => resume(1) }\necholn(show(r))\n' > opn/opx1.kel
  $ printf 'from "./lib3" import { g, hb, B }\neffect A = { ask: () => Int32 }\nlet f() = { g(); let n = perform ask(); if false then perform A.ask() else 0; n }\nlet r = hb(fn() => f()) handle { case A.ask() => resume(1) }\necholn(show(r))\n' > opn/opx2.kel
  $ (cd opn && for f in opx1 opx2; do diktor $f.kel; echo "exit: $?"; done)
  1
  exit: 0
  ! opx2.kel:3:26: 型エラー: 操作 ask は複数のエフェクト(B, A)に属します。B.ask、A.ask のどれかに修飾してください
  exit: 1

opx3 は、liba の中の perform op が指す Abc を import していない。見えるのは Zed だけなので、自分の perform op は Zed の操作を指す。
opx4 は、ライブラリの中の修飾しない perform op が、利用する側の同じ名前の操作 Mine.op の影響を受けないことを示す:

  $ printf 'from "./liba" import hb\nfrom "./libz" import Zed\nlet f(): Int32 @ Zed = perform op()\necholn(show(f() handle { case op() => resume(5) }))\n' > opn/opx3.kel
  $ printf 'from "./libp" import hc\nfrom "./libz" import Zed\neffect Mine = { op: () => Int32 }\necholn(show(hc()))\n' > opn/opx4.kel
  $ (cd opn && for f in opx3 opx4; do diktor $f.kel; echo "exit: $?"; done)
  5
  exit: 0
  9
  exit: 0

診断の候補は、宣言を処理した順に並ぶ。平らな import では import を書いた順になり、
import 先が別のファイルを import していれば(opx7 の libx は libz を import する)、依存される側が先になる:

  $ printf 'from "./libz" import Zed\nfrom "./liba" import Abc\nlet f() = perform op()\n' > opn/opx5.kel
  $ printf 'from "./liba" import Abc\nfrom "./libz" import Zed\nlet f() = perform op()\n' > opn/opx6.kel
  $ printf 'from "./libx" import Xx\nfrom "./libz" import Zed\nlet f() = perform op()\n' > opn/opx7.kel
  $ (cd opn && for f in opx5 opx6 opx7; do diktor $f.kel; echo "exit: $?"; done)
  ! opx5.kel:3:11: 型エラー: 操作 op は複数のエフェクト(Zed, Abc)に属します。Zed.op、Abc.op のどれかに修飾してください
  exit: 1
  ! opx6.kel:3:11: 型エラー: 操作 op は複数のエフェクト(Abc, Zed)に属します。Abc.op、Zed.op のどれかに修飾してください
  exit: 1
  ! opx7.kel:3:11: 型エラー: 操作 op は複数のエフェクト(Zed, Xx)に属します。Zed.op、Xx.op のどれかに修飾してください
  exit: 1

標準環境の型、型エイリアス、エフェクト、基本型と同じ名前の型は、import で束縛できない(LangSpec §15.4)。
モジュールの中ではその名前を宣言できるので、束縛を許すと、Int32 や Never の意味がファイルによって変わる。
名前を 1 つずつ import して確かめる。Eq と Show は型クラスの名前で、型の名前とは種類が違うので通る:

  $ mkdir -p std
  $ for n in Int32 Float64 String Boolean Never Unit Option List Ref Array MutableArray Eq Show Foo; do
  >   printf 'pub module M {\n  pub type %s = Int64\n}\n' $n > std/$n.kel
  > done
  $ printf 'pub module M {\n  pub type Int64 = Int32\n}\n' > std/Int64.kel
  $ for n in Console Print Finally Blocking Heap; do
  >   printf 'pub module M {\n  pub type %s: EffectRow = {}\n}\n' $n > std/$n.kel
  > done
  $ for n in Int32 Int64 Float64 String Boolean Never Unit Option List Ref Array MutableArray \
  >          Console Print Finally Blocking Heap Eq Show Foo; do
  >   printf 'from "./%s" import M.%s\necholn("ok %s")\n' $n $n $n > std/use.kel
  >   (cd std && diktor use.kel)
  > done
  ! use.kel:1:23: import エラー: 標準環境の型 Int32 と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:23: import エラー: 標準環境の型 Int64 と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:25: import エラー: 標準環境の型 Float64 と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:24: import エラー: 標準環境の型 String と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:25: import エラー: 標準環境の型 Boolean と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:23: import エラー: 標準環境の型 Never と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:22: import エラー: 標準環境の型 Unit と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:24: import エラー: 標準環境の型 Option と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:22: import エラー: 標準環境の型 List と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:21: import エラー: 標準環境の型 Ref と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:23: import エラー: 標準環境の型 Array と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:30: import エラー: 標準環境の型 MutableArray と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:25: import エラー: 標準環境の型 Console と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:23: import エラー: 標準環境の型 Print と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:25: import エラー: 標準環境の型 Finally と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:26: import エラー: 標準環境の型 Blocking と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ! use.kel:1:22: import エラー: 標準環境の型 Heap と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  ok Eq
  ok Show
  ok Foo

モジュールを import すれば、修飾名で使える。修飾しない名前は標準環境のものを指す。
標準環境と同じ名前の値は import でき、標準環境の値を隠す:

  $ cat > std/lib.kel <<'KEL'
  > pub module M {
  >   pub type Int32 = String
  >   pub type Console: EffectRow = {}
  >   pub let s: String = "s"
  >   pub let g(x: () => Int64 @ Console): Int64 = x()
  > }
  > pub let echoln(s: String): Int32 = 7
  > KEL
  $ cat > std/qual.kel <<'KEL'
  > from "./lib" import M
  > let f(x: M.Int32, n: Int32): M.Int32 = x + show(n + 1)
  > echoln(f(M.s, 1))
  > let pure(): Int64 @ M.Console = 2i64
  > echoln(show(M.g(pure)))
  > let out(): Unit @ Console = perform Console.write("w\n")
  > out()
  > KEL
  $ (cd std && diktor qual.kel)
  s2
  2
  w
  $ printf 'from "./lib" import echoln\nperform Console.write(show(echoln("x")))\n' > std/val.kel
  $ (cd std && diktor val.kel)
  7

波括弧の形と、import したファイルの中の import でも、同じ検査をする。位置は、その名前を書いた所である:

  $ printf 'from "./lib" import { M,\n  M.Console }\necholn("ok")\n' > std/brace.kel
  $ (cd std && diktor brace.kel)
  ! brace.kel:2:3: import エラー: 標準環境の型 Console と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  [1]
  $ printf 'from "./lib" import M.Int32\npub let h(x: Int32): Int32 = x\n' > std/mid.kel
  $ printf 'from "./mid" import h\necholn("ok")\n' > std/top.kel
  $ (cd std && diktor top.kel)
  ! mid.kel:1:21: import エラー: 標準環境の型 Int32 と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  [1]

標準環境の名前は、その時点の標準環境から求める。--no-prelude では、組み込みの型だけが残る。
--prelude で替えた標準環境では、それが宣言した名前を拒否する:

  $ printf 'pub module M {\n  pub type Widget = Int32\n  pub type Int32 = Int64\n}\n' > std/w.kel
  $ printf 'from "./w" import M.Widget\n' > std/usew.kel
  $ printf 'from "./w" import M.Int32\n' > std/usei.kel
  $ printf 'newtype Widget = Widget(Int32)\n' > std/pre.kel
  $ printf 'module Widget {\n  type Widget = Int32\n}\n' > std/pre2.kel
  $ (cd std && diktor --no-prelude usew.kel; echo "exit: $?"; diktor --no-prelude usei.kel; echo "exit: $?")
  exit: 0
  ! usei.kel:1:19: import エラー: 標準環境の型 Int32 と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  exit: 1
  $ (cd std && for p in pre pre2; do diktor --prelude $p.kel usew.kel; echo "exit: $?"; done)
  ! usew.kel:1:19: import エラー: 標準環境の型 Widget と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  exit: 1
  ! usew.kel:1:19: import エラー: 標準環境の型 Widget と同じ名前の型は import できません(module を import し、修飾名で書いてください)
  exit: 1

別々のファイルが宣言した同じ名前の型クラスは、1 個のファイルに両方とも import できない(LangSpec §15.4)。
推論された型の制約にそのような型クラスが現れる関数は、その型クラスを import する別のファイルで包めば、
注釈を付けて公開できる:

  $ mkdir -p sn
  $ printf '%s\n' 'pub type class Describe[A] { val desc: (A) => String }' 'type instance Describe[Int32] { let desc(n) = "L" }' 'pub let left[A: Describe](x: A): String = desc(x)' > sn/snl.kel
  $ printf '%s\n' 'pub type class Describe[A] { val desc: (A) => String }' 'type instance Describe[String] { let desc(s) = "R" }' 'pub let right[A: Describe](x: A): String = desc(x)' > sn/snr.kel
  $ printf '%s\n' 'from "./snl" import {left, Describe}' 'from "./snr" import {right, Describe}' > sn/snboth.kel
  $ (cd sn && diktor --type-check snboth.kel)
  ! snboth.kel:2:29: import エラー: Describe は ./snl からも import しています(別の宣言です)
  [1]

snr の Describe を import するファイルを 1 枚挟む:

  $ printf '%s\n' 'from "./snr" import {right, Describe}' 'pub let h[A: Describe](x: A): String = right(x)' > sn/snw.kel
  $ printf '%s\n' 'from "./snl" import {left, Describe}' 'from "./snw" import h' 'pub let l[A: Describe](x: A): String = left(x)' 'echoln(h("s"))' 'echoln(l(1))' > sn/snmain.kel
  $ (cd sn && diktor snmain.kel)
  R
  L

別々のファイルが宣言した同じ名前の型クラスは、別の型クラスである。1 回の型の表示の制約の一覧に両方が現れるときは、
型と同じく、ファイル名を添えて区別する。1 つしか現れないときと、同じ宣言が 2 つの型変数に付くときは、添えない。
型と型クラスは別々に数えるので、同じ名前の型が並んでも添えない。型クラスの名前だけを書く診断にも添えない:

  $ mkdir -p cc/lib
  $ printf '%s\n' 'pub type class Describe[A] { val desc: (A) => String }' 'type instance Describe[Int32] { let desc(n) = "L" }' 'pub let left[A: Describe](x: A): String = desc(x)' > cc/lib/dl.kel
  $ printf '%s\n' 'pub type class Describe[A] { val desc: (A) => String }' 'type instance Describe[String] { let desc(s) = "R" }' 'pub let right[A: Describe](x: A): String = desc(x)' > cc/lib/dr.kel
  $ printf '%s\n' 'pub type class Describe[A] { val desc: (A) => String }' 'pub let third[A: Describe](x: A): String = desc(x)' > cc/lib/dt.kel
  $ printf '%s\n' 'from "./lib/dl" import left' 'from "./lib/dr" import right' 'let one(x) = left(x)' 'let both(x) = left(x) + right(x)' 'let pair = (left, right)' 'let two(x, y) = left(x) + left(y)' 'newtype Describe = Describe(Int32)' 'let mix(x, d: Describe) = (left(x), d)' 'let bad = both(1)' > cc/m7.kel
  $ (cd cc && diktor --type-check m7.kel)
  one : [A: Describe] (A) => String
  both : [A: Describe(lib/dl.kel) + Describe(lib/dr.kel)] (A) => String
  pair : [A: Describe(lib/dl.kel), B: Describe(lib/dr.kel)] ((A) => String, (B) => String)
  two : [A: Describe, B: Describe] (A, B) => String
  mix : [A: Describe] (A, Describe) => (String, Describe)
  ! m7.kel:9:11: 型エラー: Int32 は Describe のインスタンスではありません
  [1]

数えるのは制約の一覧の全体で、別々の型変数に付いた型クラスも含める。名前の違う型クラスには添えない。
起点のファイルが宣言した型クラスにも添える。型を 1 つ示す診断の制約の一覧も、同じである:

  $ printf '%s\n' 'from "./lib/dl" import left' 'from "./lib/dr" import right' 'from "./lib/dt" import third' 'type class Describe[A] { val desc: (A) => String }' 'let three(x, y) = left(x) + right(x) + show(x) + third(y)' 'let own(x) = desc(x) + right(x)' 'let sum = own + 1' > cc/m8.kel
  $ (cd cc && diktor --type-check m8.kel)
  three : [A: Describe(lib/dl.kel) + Describe(lib/dr.kel) + Show, B: Describe(lib/dt.kel)] (A, B) => String
  own : [A: Describe(lib/dr.kel) + Describe(m8.kel)] (A) => String
  ! m8.kel:7:11: 型エラー: [_A: Describe(lib/dr.kel) + Describe(m8.kel)] (_A) => String は Add のインスタンスではありません
  [1]

コマンド行で連結したファイルが宣言した型クラスには、連結したファイルの名前をすべて添える:

  $ printf '%s\n' 'from "./lib/dr" import right' 'type class Describe[A] { val desc: (A) => String }' > cc/c1.kel
  $ printf '%s\n' 'let k(x) = desc(x) + right(x)' > cc/c2.kel
  $ (cd cc && diktor --type-check c1.kel c2.kel)
  k : [A: Describe(c1.kel、c2.kel) + Describe(lib/dr.kel)] (A) => String

ファイルへのシンボリックリンクを import すると、そのファイルの相対パスの import は、リンクのあるディレクトリから
解決する(LangSpec §15.4)。fl/B/impl.kel は fl/A/impl.kel へのリンクで、fl/A と fl/B のそれぞれに dep.kel がある。
リンクに 1 つのパスだけで到達するときは、リンクのあるディレクトリの dep.kel を読む:

  $ mkdir -p fl/A fl/B fl/C fl/E
  $ printf 'from "./dep" import name\npub let result: String = name\n' > fl/A/impl.kel
  $ printf 'pub let name: String = "A"\n' > fl/A/dep.kel
  $ printf 'pub let name: String = "B"\n' > fl/B/dep.kel
  $ ln -s ../A/impl.kel fl/B/impl.kel
  $ ln -s ../A/impl.kel fl/C/impl.kel
  $ ln -s A fl/D
  $ printf 'from "impl" import result\necholn(result)\n' > fl/search.kel
  $ (cd fl && diktor --import-path B search.kel)
  B
  $ (cd fl && diktor --import-path A search.kel)
  A
  $ printf 'from "./B/impl" import result\nfrom "./A/dep" import name\necholn(result)\necholn(name)\n' > fl/v3.kel
  $ (cd fl && diktor v3.kel)
  B
  A
  $ printf 'from "./B/impl" import result\nfrom "./B/dep" import name\necholn(result)\necholn(name)\n' > fl/v4.kel
  $ (cd fl && diktor v4.kel)
  B
  B

リンクのあるディレクトリに import 先がなければ、リンクの指す先のディレクトリにあっても、見つからない:

  $ (cd fl && diktor --import-path C search.kel)
  ! C/impl.kel:1:1: import エラー: import 先が見つかりません: ./dep(C/dep.kel)
  [1]

同じファイルに、ディレクトリの異なる 2 つのパスで到達すると、エラーになる。どちらを先に読むかで、
そのファイルの相対パスの import の行き先が変わるからである。import の順序を入れ替えても、エラーになる:

  $ printf 'from "./A/impl" import result\nfrom "./B/impl" import result\necholn(result)\n' > fl/v1ab.kel
  $ (cd fl && diktor v1ab.kel)
  ! v1ab.kel:2:1: import エラー: ./B/impl は、別のディレクトリのパスで読み込み済みのファイルです(A/impl.kel と B/impl.kel。相対パスの import の起点が 1 つに決まりません。LangSpec §15.4)
  [1]
  $ printf 'from "./B/impl" import result\nfrom "./A/impl" import result\necholn(result)\n' > fl/v1ba.kel
  $ (cd fl && diktor v1ba.kel)
  ! v1ba.kel:2:1: import エラー: ./A/impl は、別のディレクトリのパスで読み込み済みのファイルです(B/impl.kel と A/impl.kel。相対パスの import の起点が 1 つに決まりません。LangSpec §15.4)
  [1]
  $ (cd fl && diktor --type-check v1ab.kel)
  ! v1ab.kel:2:1: import エラー: ./B/impl は、別のディレクトリのパスで読み込み済みのファイルです(A/impl.kel と B/impl.kel。相対パスの import の起点が 1 つに決まりません。LangSpec §15.4)
  [1]

別々のディレクトリに置いた 2 つのリンクでも、別のファイルを経て到達しても、同じである。
位置は、2 回目に到達した import 文である:

  $ printf 'from "./B/impl" import result\nfrom "./C/impl" import result\n' > fl/v1bc.kel
  $ (cd fl && diktor v1bc.kel)
  ! v1bc.kel:2:1: import エラー: ./C/impl は、別のディレクトリのパスで読み込み済みのファイルです(B/impl.kel と C/impl.kel。相対パスの import の起点が 1 つに決まりません。LangSpec §15.4)
  [1]
  $ printf 'from "../A/impl" import result\npub let via: String = result\n' > fl/E/via.kel
  $ printf 'from "./B/impl" import result\nfrom "./E/via" import via\necholn(via)\n' > fl/v5.kel
  $ (cd fl && diktor v5.kel)
  ! E/via.kel:1:1: import エラー: ../A/impl は、別のディレクトリのパスで読み込み済みのファイルです(B/impl.kel と A/impl.kel。相対パスの import の起点が 1 つに決まりません。LangSpec §15.4)
  [1]

検索パスの 2 個以上のディレクトリで、リンクとその指す先を見つけたときは、検索パスに複数あるエラーになる。
検索パスの順序を入れ替えても、エラーになる:

  $ (cd fl && diktor --import-path A --import-path B search.kel)
  ! search.kel:1:1: import エラー: import 先が検索パスに複数あります: impl(A/impl.kel、B/impl.kel)
  [1]
  $ (cd fl && diktor --import-path B --import-path A search.kel)
  ! search.kel:1:1: import エラー: import 先が検索パスに複数あります: impl(B/impl.kel、A/impl.kel)
  [1]
  $ (cd fl && diktor --import-path C --import-path A search.kel)
  ! search.kel:1:1: import エラー: import 先が検索パスに複数あります: impl(C/impl.kel、A/impl.kel)
  [1]

同じディレクトリを別の表記で書いた検索パスと、ディレクトリへのリンクは、同じディレクトリの同じファイルを指すので、
1 個と数える。ディレクトリへのリンクを通る 2 つの表記で同じファイルを import してもよい。
同じディレクトリの中のファイルへのリンクも、ディレクトリが同じなので、指す先と両方 import できる:

  $ (cd fl && diktor --import-path A --import-path ./A search.kel)
  A
  $ (cd fl && diktor --import-path D --import-path A search.kel)
  A
  $ (cd fl && diktor --import-path A --import-path D search.kel)
  A
  $ printf 'from "./A/impl" import result\nfrom "./D/impl" import result\necholn(result)\n' > fl/v6.kel
  $ (cd fl && diktor v6.kel)
  A
  $ ln -s impl.kel fl/A/alias.kel
  $ printf 'from "./A/alias" import result\nfrom "./A/impl" import result\necholn(result)\n' > fl/v7.kel
  $ (cd fl && diktor v7.kel)
  A

循環の検査と、コマンド行で連結したファイルの検査は、この検査より先に行う:

  $ printf 'from "../B/loop" import x\npub let y: Int32 = 1\n' > fl/A/loop.kel
  $ ln -s ../A/loop.kel fl/B/loop.kel
  $ printf 'from "./A/loop" import y\n' > fl/v8.kel
  $ (cd fl && diktor v8.kel)
  ! A/loop.kel:1:1: import エラー: import が循環しています: A/loop.kel → B/loop.kel
  [1]
  $ ln -s ../v9.kel fl/B/v9.kel
  $ printf 'from "./B/v9" import y\n' > fl/v9.kel
  $ (cd fl && diktor v9.kel)
  ! v9.kel:1:1: import エラー: import が循環しています: v9.kel → B/v9.kel
  [1]
  $ printf 'pub let z: Int32 = 1\n' > fl/A/root.kel
  $ ln -s ../A/root.kel fl/B/root.kel
  $ printf 'from "./B/root" import z\n' > fl/v10.kel
  $ (cd fl && diktor A/root.kel v10.kel)
  ! v10.kel:1:1: import エラー: コマンド行で連結したファイルは import できません: ./B/root
  [1]
