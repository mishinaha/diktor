処理系が処理する Console の操作は write だけである。--prelude で差し替えた標準環境が Console にほかの操作を
宣言しても型エラーにはならないが、その操作を処理するものはなく、起こすと実行時エラーと同じ後始末で
終了コード 3 になる(LangSpec §13.7)。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > pre.kel <<'KEL'
  > pub effect Console = { write: (String) => {}, other: () => Int32 }
  > pub effect Tidy = { tidy: () => {} }
  > KEL

型検査は通る。呼ばなければ実行も終わる:

  $ printf '%s\n' 'let f() = perform Console.other()' 'let u: {} = perform write("ok\n")' > idle.kel
  $ diktor --prelude pre.kel --type-check idle.kel
  f : () => Int32 @ {Console extends R1}
  u : {}
  $ diktor --prelude pre.kel idle.kel
  ok

Console はユーザのハンドラで処理できないので、足した操作を処理する節も書けない:

  $ printf '%s\n' 'let r = perform Console.other() handle { case write(s) => resume(()) case other() => resume(1) }' > own.kel
  $ diktor --prelude pre.kel --type-check own.kel
  ! own.kel:1:9: 型エラー: エフェクト Console はランタイムが提供するため、ユーザはハンドルできません(仕様 sample.kel:466, :538)。出力先を変えたいときは Print をハンドルしてください(プレリュードの with_stdout が Print を Console へ置き換えます)
  [1]

足した操作を起こすと、それまでの出力を書き、有効なハンドラの cancel 節を実行してから、終了コード 3 で終わる。
後ろの文は評価しない:

  $ printf '%s\n' 'let u: {} = perform write("before\n")' 'let r = perform Console.other() handle { case tidy() => resume(()) case cancel() => perform write("cancel ran\n") }' 'let v: {} = perform write("after\n")' > run.kel
  $ diktor --prelude pre.kel --type-check run.kel
  u : {}
  r : Int32
  v : {}
  $ diktor --prelude pre.kel run.kel
  before
  cancel ran
  未処理のエフェクト操作: Console.other
  [3]
  $ diktor --prelude pre.kel run.kel 2> /dev/null
  before
  cancel ran
  [3]

対話的な実行は、その入力を受理せずに続く:

  $ printf '%s\n' 'let r = perform Console.other()' 'let s = 1' | diktor --prelude pre.kel --repl
  未処理のエフェクト操作: Console.other
  s : Int32 = 1

cancel 節の中で起こした操作も未処理になる。その脱出は抑制され、抑制の記録には、最上位に達したときと同じ文言が出る。
巻き戻しは続き、外側のハンドラの cancel 節も実行する:

  $ printf '%s\n' 'let r = perform Console.other() handle { case tidy() => resume(()) case cancel() => { let n = perform Console.other(); perform write("not reached\n") } }' > incancel.kel
  $ diktor --prelude pre.kel --type-check incancel.kel
  r : Int32
  $ diktor --prelude pre.kel incancel.kel
  cancel 節で例外が抑制されました: 未処理のエフェクト操作: Console.other
  未処理のエフェクト操作: Console.other
  [3]

  $ printf '%s\n' 'let r = (perform Console.other() handle { case tidy() => resume(()) case cancel() => { perform write("inner cancel\n"); let n = perform Console.other(); perform write("not reached\n") } }) handle { case tidy() => resume(()) case cancel() => perform write("outer cancel\n") }' > nested.kel
  $ diktor --prelude pre.kel nested.kel
  inner cancel
  cancel 節で例外が抑制されました: 未処理のエフェクト操作: Console.other
  outer cancel
  未処理のエフェクト操作: Console.other
  [3]
  $ diktor --prelude pre.kel nested.kel 2> /dev/null
  inner cancel
  outer cancel
  [3]

対話的な実行は、抑制の記録も標準出力に書く。cancel 節の中で起こした未処理の操作を抑制したときの記録は、
その入力が受理されるときも、最上位に達したときと同じ文言である:

  $ printf '%s\n' 'effect Ask = { ask: () => Int32 }' 'let r = perform Console.other() handle { case tidy() => resume(()) case cancel() => { let n = perform Console.other(); perform write("not reached\n") } }' 'let s = 1' 'let q = (({ perform ask(); 5 }) handle { case tidy() => resume(()) case cancel() => { let n = perform Console.other(); () } }) handle { case ask() => 7 }' 'let t = 2' > replcancel.in
  $ diktor --prelude pre.kel --repl < replcancel.in
  cancel 節で例外が抑制されました: 未処理のエフェクト操作: Console.other
  未処理のエフェクト操作: Console.other
  s : Int32 = 1
  cancel 節で例外が抑制されました: 未処理のエフェクト操作: Console.other
  q : Int32 = 7
  t : Int32 = 2
  $ diktor --prelude pre.kel --repl < replcancel.in 2> /dev/null
  cancel 節で例外が抑制されました: 未処理のエフェクト操作: Console.other
  未処理のエフェクト操作: Console.other
  s : Int32 = 1
  cancel 節で例外が抑制されました: 未処理のエフェクト操作: Console.other
  q : Int32 = 7
  t : Int32 = 2
