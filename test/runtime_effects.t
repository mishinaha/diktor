ランタイムが提供するエフェクトは、ユーザがハンドルできない(sample.kel:538 が、そのエフェクトとして
Console を挙げている)。ハンドルできると、出力を黙って捨てるハンドラが書けてしまうからである。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > quiet.kel <<'KEL'
  > let quiet[A, E](body: () => A @ {Console extends E}): A @ E =
  >   body() handle {
  >     case write(s) => resume({})
  >     case return(x) => x
  >   }
  > KEL
  $ diktor --type-check quiet.kel
  ! quiet.kel:2:3: 型エラー: エフェクト Console はランタイムが提供するため、ユーザはハンドルできません(仕様 sample.kel:466, :538)。出力先を変えたいときは Print をハンドルしてください(プレリュードの with_stdout が Print を Console へ置き換えます)
  [1]

操作名を修飾しても、同じエラーになる:

  $ cat > quietq.kel <<'KEL'
  > let quiet[A, E](body: () => A @ {Console extends E}): A @ E =
  >   body() handle {
  >     case Console.write(s) => resume({})
  >     case return(x) => x
  >   }
  > KEL
  $ diktor --type-check quietq.kel
  ! quietq.kel:2:3: 型エラー: エフェクト Console はランタイムが提供するため、ユーザはハンドルできません(仕様 sample.kel:466, :538)。出力先を変えたいときは Print をハンドルしてください(プレリュードの with_stdout が Print を Console へ置き換えます)
  [1]

Async は標準環境にない。ユーザが宣言した Async は通常のエフェクトで、ハンドルできる:

  $ cat > asyncuser.kel <<'KEL'
  > effect Async = { yield_: () => Unit, sleep: (Int64) => Unit }
  > let sched[A, E](body: () => A @ {Async extends E}): A @ E =
  >   body() handle {
  >     case yield_() => resume({})
  >     case sleep(ms) => resume({})
  >   }
  > echoln(show(sched(fn() => { perform yield_(); 1 })))
  > KEL
  $ diktor asyncuser.kel
  1

ユーザが宣言した Async も、トップレベルの行には残せない:

  $ printf 'effect Async = { yield_: () => Unit, sleep: (Int64) => Unit }\nperform yield_()\n' > asynctop.kel
  $ diktor --type-check asynctop.kel
  ! asynctop.kel:2:1: 型エラー: エフェクト Async をここでは実行できません(ラベル Async がありません(行は閉じています))
  [1]

--no-prelude を付けて、ユーザが effect Console を宣言した場合は、ハンドルを禁止しない。
禁止するのは、一覧 runtime_effects に名前があり、しかもプレリュードが宣言したエフェクトである:

  $ cat > ownconsole.kel <<'KEL'
  > effect Console = { write: (String) => {} }
  > let quiet[A, E](body: () => A @ {Console extends E}): A @ E =
  >   body() handle {
  >     case write(s) => resume({})
  >     case return(x) => x
  >   }
  > KEL
  $ diktor --type-check --no-prelude ownconsole.kel
  quiet : (() => A @ {Console extends R1}) => A @ R1

Console は、節を修飾しない handle が対象のエフェクトを決めるときの候補からも外れる。そのため、
File のつもりで case write(s) だけを書いた handle は Console に決まらず、File の read の節がないことを報告する型エラーになる:

  $ cat > filewrite.kel <<'KEL'
  > effect File = { read: (Int32) => String, write: (String) => Int32 }
  > let h[A, E](b: () => A @ {File extends E}): A @ E =
  >   b() handle {
  >     case write(s) => resume(0)
  >     case return(x) => x
  >   }
  > KEL
  $ diktor --type-check filewrite.kel
  ! filewrite.kel:3:3: 型エラー: ハンドラが操作を網羅していません: File の read が漏れています
  [1]

perform は禁止しない。sample.kel:662 がトップレベルに perform Console.write を書いていて、
プレリュードの echo と echoln も同じ操作を起こす:

  $ printf 'perform write("direct\\n")\n' > pw.kel
  $ diktor pw.kel
  direct

トップレベルの行に入るのは、一覧 toplevel_effects(Console と Blocking)のうち、プレリュードか
処理系の組み込みの登録が宣言したものだけである。Blocking は処理系が組み込みとして登録するので、--no-prelude でも
行に残る(test/blocking_top.t の bnp)。Console はプレリュードが宣言するので、--no-prelude や、Console を
宣言しないプレリュードに差し替えた環境では行に入らない。ユーザが宣言した effect Console の操作の型は、プレリュードの
write の型と違って、実装と照合しない(test/builtin_sig.t)。名前だけで行に入れると、型はユーザのシグネチャ、
実行はランタイムの実装になり、型検査に通ったプログラムが実行時にエラーになる。そこで、この perform は型エラーにする:

  $ cat > np3.kel <<'KEL'
  > effect Console = { write: (Int32) => Int32 }
  > let r = perform write(42)
  > KEL
  $ diktor --type-check --no-prelude np3.kel
  ! np3.kel:2:9: 型エラー: エフェクト Console をここでは実行できません(ラベル Console がありません(行は閉じています))
  [1]
  $ printf 'effect Nothing = { nope: () => {} }\n' > mypre.kel
  $ diktor --prelude mypre.kel --type-check np3.kel
  ! np3.kel:2:9: 型エラー: エフェクト Console をここでは実行できません(ラベル Console がありません(行は閉じています))
  [1]

ユーザが宣言した Console をユーザがハンドルする形は、型検査に通る:

  $ cat > npok.kel <<'KEL'
  > effect Console = { write: (String) => {} }
  > let quiet[A, E](body: () => A @ {Console extends E}): A @ E =
  >   body() handle {
  >     case write(s) => resume({})
  >     case return(x) => x
  >   }
  > let n = quiet(fn() => { perform write("x"); 7 })
  > KEL
  $ diktor --type-check --no-prelude npok.kel
  quiet : (() => A @ {Console extends R1}) => A @ R1
  n : Int32

Fs は処理系の一覧にない通常の名前なので、操作を持つエフェクトとして宣言し、ユーザが
ハンドルできる:

  $ cat > ownfs.kel <<'KEL'
  > effect Fs = { touch: (String) => Int32 }
  > let with_fs[A, E](body: () => A @ {Fs extends E}): A @ E =
  >   body() handle {
  >     case touch(p) => resume(0)
  >     case return(x) => x
  >   }
  > let n = with_fs(fn() => perform touch("x"))
  > KEL
  $ diktor --type-check ownfs.kel
  with_fs : (() => A @ {Fs extends R1}) => A @ R1
  n : Int32
