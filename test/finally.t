後始末の補助関数 finally_ のテストである(LangSpec §16.5)。
finally_(cleanup, body) は、body() がどの形で終わっても cleanup() を 1 回実行する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

body が値を返すと、cleanup の後にその値を返す:

  $ cat > fin1.kel <<'KEL'
  > let r = finally_(fn() => echoln("cleanup"), fn() => { echoln("body"); 1 })
  > echoln(show(r))
  > KEL
  $ diktor fin1.kel; echo "exit: $?"
  body
  cleanup
  1
  exit: 0

with の形で書ける。後ろの文が body になる:

  $ cat > fin2.kel <<'KEL'
  > let w(): Int32 @ Console = {
  >   with _ = finally_(fn() => echoln("cleanup"))
  >   echoln("body")
  >   2
  > }
  > echoln(show(w()))
  > KEL
  $ diktor fin2.kel; echo "exit: $?"
  body
  cleanup
  2
  exit: 0

body の中のハンドラが自分の節の値で抜けた場合も、値を返した場合にあたる:

  $ cat > fin3.kel <<'KEL'
  > effect Stop = { stop: (Int32) => Never }
  > let r = finally_(fn() => echoln("cleanup"), fn() => {
  >   (fn() => { echoln("body"); perform stop(7); 0 })() handle { case stop(n) => n + 1 }
  > })
  > echoln(show(r))
  > KEL
  $ diktor fin3.kel; echo "exit: $?"
  body
  cleanup
  8
  exit: 0

実行時エラーで巻き戻されるときは、cleanup を cancel 節として実行する:

  $ cat > fin4.kel <<'KEL'
  > let r: Int32 = finally_(fn() => echoln("cleanup"), fn() => { echoln("body"); 1 / 0 })
  > echoln("not reached")
  > KEL
  $ diktor fin4.kel; echo "exit: $?"
  body
  cleanup
  実行時エラー: ゼロ除算です
  exit: 3

外側のハンドラが再開せずに抜けて破棄するとき:

  $ cat > fin5.kel <<'KEL'
  > effect Ask = { ask: () => Int32 }
  > let inner(): Int32 @ {Ask, Console} = finally_(fn() => echoln("cleanup"), fn() => { echoln("body"); perform ask() + 1 })
  > let r = inner() handle { case ask() => 10 }
  > echoln(show(r))
  > KEL
  $ diktor fin5.kel; echo "exit: $?"
  body
  cleanup
  10
  exit: 0

外側のハンドラが再開すれば、body は続き、cleanup は終わりに 1 回だけ実行する:

  $ cat > fin6.kel <<'KEL'
  > effect Ask = { ask: () => Int32 }
  > let inner(): Int32 @ {Ask, Console} = finally_(fn() => echoln("cleanup"), fn() => { echoln("body1"); let x = perform ask(); echoln("body2"); x + 1 })
  > let r = inner() handle { case ask() => { echoln("h1"); let v = resume(10); echoln("h2"); v } }
  > echoln(show(r))
  > KEL
  $ diktor fin6.kel; echo "exit: $?"
  body1
  h1
  body2
  cleanup
  h2
  11
  exit: 0

再開しない操作(返り値が Never の操作)で巻き戻されるとき:

  $ cat > fin7.kel <<'KEL'
  > effect Fail = { fail: (String) => Never }
  > let inner(): Int32 @ {Fail, Console} = finally_(fn() => echoln("cleanup"), fn() => { echoln("body"); perform fail("x") })
  > let r = inner() handle { case fail(m) => { echoln("handler " + m); 0 } }
  > echoln(show(r))
  > KEL
  $ diktor fin7.kel; echo "exit: $?"
  body
  cleanup
  handler x
  0
  exit: 0

入れ子にすると、内側の cleanup が先に実行される。値を返す場合と、実行時エラーの場合:

  $ cat > fin8.kel <<'KEL'
  > let a(): Int32 @ Console = finally_(fn() => echoln("outer"), fn() => finally_(fn() => echoln("inner"), fn() => { echoln("body"); 1 }))
  > echoln(show(a()))
  > let b(): Int32 @ Console = finally_(fn() => echoln("outer"), fn() => finally_(fn() => echoln("inner"), fn() => { echoln("body"); 1 / 0 }))
  > b()
  > KEL
  $ diktor fin8.kel; echo "exit: $?"
  body
  inner
  outer
  1
  body
  inner
  outer
  実行時エラー: ゼロ除算です
  exit: 3

body が値を返した後の cleanup のエラーは、外へ伝わる:

  $ cat > fin9.kel <<'KEL'
  > let r: Int32 = finally_(fn() => { echoln("cleanup"); 1 / 0; () }, fn() => { echoln("body"); 1 })
  > echoln("not reached")
  > KEL
  $ diktor fin9.kel; echo "exit: $?"
  body
  cleanup
  実行時エラー: ゼロ除算です
  exit: 3

巻き戻しの途中の cleanup のエラーは、cancel 節の脱出として抑制され、標準エラーに記録される。
終了コードは、もとの実行時エラーのものである:

  $ cat > fin10.kel <<'KEL'
  > let r: Int32 = finally_(fn() => { echoln("cleanup"); __panic("C") }, fn() => { echoln("body"); 1 / 0 })
  > echoln("not reached")
  > KEL
  $ diktor fin10.kel; echo "exit: $?"
  body
  cleanup
  cancel 節で例外が抑制されました: panic: C
  実行時エラー: ゼロ除算です
  exit: 3

finally_mark を body の中で起こしても、何も起きずに再開する:

  $ cat > fin11.kel <<'KEL'
  > let r = finally_(fn() => echoln("cleanup"), fn() => { perform finally_mark(); echoln("body"); 3 })
  > echoln(show(r))
  > KEL
  $ diktor fin11.kel; echo "exit: $?"
  body
  cleanup
  3
  exit: 0

Finally は、finally_ を呼んだ式の行に残らない。finally_ の型と、finally_ を包む関数の推論した型の表示:

  $ cat > fin12.kel <<'KEL'
  > let wrap(c, b) = finally_(c, b)
  > let use(): Int32 @ Console = wrap(fn() => echoln("c"), fn() => 1)
  > let direct(): Int32 @ {} = finally_(fn() => (), fn() => 1)
  > KEL
  $ diktor --type-check fin12.kel; echo "exit: $?"
  wrap : (() => {} @ R1, () => A @ {Finally extends R1}) => A @ R1
  use : () => Int32 @ {Console}
  direct : () => Int32 @ {}
  exit: 0
  $ printf 'finally_\n' | diktor --repl
  _ : (() => {} @ _R1, () => _A @ {Finally extends _R1}) => _A @ _R1 = <fn>

名前の取り合い。Finally は、トップレベルのエフェクト、newtype、型エイリアスとして宣言できない:

  $ cat > fin13.kel <<'KEL'
  > effect Finally = { other: () => Unit }
  > KEL
  $ diktor --type-check fin13.kel; echo "exit: $?"
  ! fin13.kel:1:1: 型エラー: 標準環境の effect Finally は再宣言できません
  exit: 1
  $ cat > fin14.kel <<'KEL'
  > newtype Finally = F
  > KEL
  $ diktor --type-check fin14.kel; echo "exit: $?"
  ! fin14.kel:1:1: 型エラー: Finally は既に effect として宣言されています(newtype では再宣言できません)
  exit: 1
  $ cat > fin15.kel <<'KEL'
  > type Finally = Int32
  > KEL
  $ diktor --type-check fin15.kel; echo "exit: $?"
  ! fin15.kel:1:1: 型エラー: Finally は既に effect として宣言されています(型エイリアス では再宣言できません)
  exit: 1

同じ操作名 finally_mark を持つエフェクトは宣言できる。修飾しない perform は曖昧になり(fin16)、
修飾しない節も曖昧になる(fin16b)。修飾すればどちらも書ける(fin17):

  $ cat > fin16.kel <<'KEL'
  > effect Mine = { finally_mark: () => Unit }
  > let f() = perform finally_mark()
  > KEL
  $ diktor --type-check fin16.kel; echo "exit: $?"
  ! fin16.kel:2:11: 型エラー: 操作 finally_mark は複数のエフェクト(Finally, Mine)に属します。Finally.finally_mark、Mine.finally_mark のどれかに修飾してください
  exit: 1
  $ cat > fin16b.kel <<'KEL'
  > effect Mine = { finally_mark: () => Unit }
  > let f(): Unit @ Mine = perform Mine.finally_mark()
  > let r = f() handle { case finally_mark() => resume() }
  > KEL
  $ diktor --type-check fin16b.kel; echo "exit: $?"
  f : () => {} @ {Mine}
  ! fin16b.kel:3:9: 型エラー: handle の対象エフェクトが曖昧です(Finally, Mine)。Finally.finally_mark のように修飾してください
  exit: 1
  $ cat > fin17.kel <<'KEL'
  > effect Mine = { finally_mark: () => Unit }
  > let f(): Unit @ Mine = perform Mine.finally_mark()
  > let r = f() handle { case Mine.finally_mark() => { echoln("mine"); resume() } }
  > KEL
  $ diktor fin17.kel; echo "exit: $?"
  mine
  exit: 0

値の名前 finally_ は、トップレベルの束縛で隠せる:

  $ cat > fin18.kel <<'KEL'
  > let finally_(x: Int32): Int32 @ {} = x + 1
  > echoln(show(finally_(1)))
  > KEL
  $ diktor fin18.kel; echo "exit: $?"
  2
  exit: 0

KIR を経由する実行でも同じである:

  $ diktor --via-ir fin5.kel; diktor --via-ir fin8.kel; echo "exit: $?"
  body
  cleanup
  10
  body
  inner
  outer
  1
  body
  inner
  outer
  実行時エラー: ゼロ除算です
  exit: 3
  $ diktor --via-ir fin10.kel; echo "exit: $?"
  body
  cleanup
  cancel 節で例外が抑制されました: panic: C
  実行時エラー: ゼロ除算です
  exit: 3

行を @ Mine と注釈した関数の中でも、見えるエフェクトが 2 つあるので修飾を求める(LangSpec §13.3):

  $ cat > finrow.kel <<'KEL'
  > effect Mine = { finally_mark: () => Unit }
  > let f(): Unit @ Mine = perform finally_mark()
  > f() handle { case Mine.finally_mark() => { echoln("mine"); resume() } }
  > KEL
  $ diktor finrow.kel; echo "exit: $?"
  ! finrow.kel:2:24: 型エラー: 操作 finally_mark は複数のエフェクト(Finally, Mine)に属します。Finally.finally_mark、Mine.finally_mark のどれかに修飾してください
  exit: 1
