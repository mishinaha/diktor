再開した計算は、resume の式の位置で評価される(LangSpec §13.5)。
再開した計算の中で起きた操作のうち、そのハンドラが処理しないものは、resume の式を囲むハンドラが処理する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

get の後に起きた ask は、resume(1) を囲むハンドラが処理する。1 + 2 で 3 になる:

  $ cat > inner.kel <<'KEL'
  > effect G = { get: () => Int32 }
  > effect Ask = { ask: () => Int32 }
  > let a = ((perform get() + perform ask()) handle {
  >   case get() => (resume(1) handle { case ask() => resume(2) })
  > }) handle { case ask() => resume(3) }
  > echoln(show(a))
  > KEL
  $ diktor inner.kel
  3

resume を囲むハンドラがなければ、ハンドラ式の外側のハンドラが処理する。1 + 3 で 4 になる:

  $ cat > outer.kel <<'KEL'
  > effect G = { get: () => Int32 }
  > effect Ask = { ask: () => Int32 }
  > let b = ((perform get() + perform ask()) handle {
  >   case get() => resume(1)
  > }) handle { case ask() => resume(3) }
  > echoln(show(b))
  > KEL
  $ diktor outer.kel
  4

外側のハンドラを除くと、本体の行に残る Ask を処理するものがなく、型検査に通らない:

  $ cat > noouter.kel <<'KEL'
  > effect G = { get: () => Int32 }
  > effect Ask = { ask: () => Int32 }
  > let a = (perform get() + perform ask()) handle {
  >   case get() => (resume(1) handle { case ask() => resume(2) })
  > }
  > KEL
  $ diktor --type-check noouter.kel
  ! noouter.kel:3:26: 型エラー: エフェクト Ask をここでは実行できません(ラベル Ask がありません(行は閉じています))
  [1]

get より前に起きた ask は、まだ resume を囲むハンドラの中にないので、外側のハンドラが処理する。3 + 1 で 4 になる:

  $ cat > before.kel <<'KEL'
  > effect G = { get: () => Int32 }
  > effect Ask = { ask: () => Int32 }
  > let c = ((perform ask() + perform get()) handle {
  >   case get() => (resume(1) handle { case ask() => resume(2) })
  > }) handle { case ask() => resume(3) }
  > echoln(show(c))
  > KEL
  $ diktor before.kel
  4

resume を囲むハンドラは、再開した後も有効である。get、ask、get、ask の順に起こすと、2 回目の get の節も
1 回目の節が置いたハンドラの中で評価され、どちらの ask も内側のハンドラが処理する:

  $ cat > twice.kel <<'KEL'
  > effect G = { get: () => Int32 }
  > effect Ask = { ask: () => Int32 }
  > let d = ((perform get() + perform ask() + perform get() + perform ask()) handle {
  >   case get() => (resume(1) handle { case ask() => { echoln("inner"); resume(2) } })
  > }) handle { case ask() => { echoln("outer"); resume(3) } }
  > echoln(show(d))
  > KEL
  $ diktor twice.kel
  inner
  inner
  6

resume を囲むハンドラの節が再開しなければ、その節の値が resume の式の値になる:

  $ cat > stop.kel <<'KEL'
  > effect G = { get: () => Int32 }
  > effect Ask = { ask: () => Int32 }
  > let e = ((perform get() + perform ask()) handle {
  >   case get() => (resume(1) handle { case ask() => 100 }) + 1000
  > }) handle { case ask() => resume(3) }
  > echoln(show(e))
  > KEL
  $ diktor stop.kel
  1100
