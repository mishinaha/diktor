初期化していないグローバルの検査のテストである(IRSpec 10 節)。
値は宣言より後ろでだけ使えるので(LangSpec §6.4)、初期化の前に参照するプログラムはソースからは書けない。
KIR の読み手は、このような KIR も受理し、参照を評価したときに検査する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

次の 4 つの .kir は、値の前方参照を受理していた版の Diktor が書き出したものである。ソースから作り直すことはできない。
init_rev.kir の元のソースは、let p = {f = fn(x: Int32) => h(x)}、echoln("before")、echoln(show(p.f(1)))、let h(x: Int32): Int32 @ {} = x + 1 の 4 行である。
無名関数の本体が、初期化の前の h を参照する:

  $ diktor --run-ir init_rev.kir
  before
  実行時エラー: 未束縛の変数: h
  [3]

init_rev2.kir は、同じ宣言を p、h の順に並べ、その後で echoln(show(p.f(1))) を実行する。h の初期化の後の参照なので、検査に通る:

  $ diktor --run-ir init_rev2.kir
  2

init_fwd.kir の元のソースは、let f(): Int32 @ {} = g()、echoln("a")、let x = f()、let g(): Int32 @ {} = 1 の 4 行である:

  $ diktor --run-ir init_fwd.kir
  a
  実行時エラー: 未束縛の変数: g
  [3]

init_fwdm.kir の元のソースは、module M の本体に、pub let f(): Int32 @ {} = h()、pub let y: Int32 = f()、pub let h(): Int32 @ {} = 2 を並べたものである。
名前は、module の修飾を含めて表示する:

  $ diktor --run-ir init_fwdm.kir
  実行時エラー: 未束縛の変数: M.h
  [3]
