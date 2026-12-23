数値の変換、比較、表示、リテラル、パターンの動作を固定する。

Float64 から整数への変換は、NaN と範囲外の値を実行時エラーにする。
範囲内の値は、小数部を 0 の方向に切り捨てる:

  $ printf 'echoln(show(__f64_to_i32(2.7)))\necholn(show(__f64_to_i32(0.0 - 2.7)))\n' > cvok.kel
  $ diktor cvok.kel
  2
  -2

  $ printf 'echoln(show(__f64_to_i32(0.0 / 0.0)))\n' > cvnan.kel
  $ diktor cvnan.kel
  実行時エラー: __f64_to_i32: NaN は整数に変換できません
  [3]

  $ printf 'echoln(show(__f64_to_i32(1.0e20)))\n' > cvbig.kel
  $ diktor cvbig.kel
  実行時エラー: __f64_to_i32: 変換結果が範囲外です: 1e20
  [3]

  $ printf 'echoln(show(__f64_to_i32(1.0 / 0.0)))\n' > cvinf.kel
  $ diktor cvinf.kel
  実行時エラー: __f64_to_i32: 変換結果が範囲外です: inf
  [3]

境界値を確かめる。Int32 の最大値と最小値はちょうど変換でき、最大値 + 1 は実行時エラーになる:

  $ printf 'echoln(show(__f64_to_i32(2147483647.0)))\necholn(show(__f64_to_i32(0.0 - 2147483648.0)))\n' > cvedge.kel
  $ diktor cvedge.kel
  2147483647
  -2147483648

  $ printf 'echoln(show(__f64_to_i32(2147483648.0)))\n' > cvover.kel
  $ diktor cvover.kel
  実行時エラー: __f64_to_i32: 変換結果が範囲外です: 2147483648.0
  [3]

Int64 から Int32 への変換は、整数演算のオーバーフローと同じく折り返す(下位 32 ビットだけが残る):

  $ printf 'echoln(show(__i64_to_i32(__f64_to_i64(2147483648.0))))\n' > cvwrap.kel
  $ diktor cvwrap.kel
  -2147483648

Ord[Float64] は IEEE 754 に従う(NaN を含む <、<=、>、>= の比較はすべて偽になる):

  $ cat > nan_ord.kel <<'KEL'
  > let nan(): Float64 = 0.0 / 0.0
  > echoln(show(nan() < 1.0))
  > echoln(show(nan() <= 1.0))
  > echoln(show(nan() > 1.0))
  > echoln(show(nan() >= 1.0))
  > echoln(show(1.0 < nan()))
  > echoln(show(1.0 >= nan()))
  > echoln(show(nan() <= nan()))
  > echoln(show(nan() >= nan()))
  > echoln(show(nan() == nan()))
  > echoln(show(1.0 < 2.0))
  > echoln(show(1.0 <= 1.0))
  > echoln(show(0.0 <= -0.0))
  > echoln(show(0.0 < -0.0))
  > KEL
  $ diktor nan_ord.kel
  false
  false
  false
  false
  false
  false
  false
  false
  false
  true
  true
  true
  false

有限の Float64 は、読み戻すと同じ値になる表記で表示する:

  $ cat > big.kel <<'KEL'
  > echoln(show(1.0e16))
  > echoln(show(12345678901234568.0))
  > echoln(show(1.0e300))
  > echoln(show(1.0e-5))
  > echoln(show(0.0 - 1.0e16))
  > KEL
  $ diktor big.kel
  1e16
  12345678901234568.0
  1e300
  1e-5
  -1e16

「最短」は有効数字の桁数についての規則であり、固定小数点表記と指数表記のどちらを
選ぶかには関わらない(sample.kel の §2、sample.kel:112-113)。小さい側の境界は
指数 -4 にあり、0.0001 は固定小数点表記で、0.00001 は指数表記で表示する。下の出力の
うち 0.000123 は 1.23e-4、100000.0 は 1e5、1000000000000000.0 は 1e15 の
ほうが短いが、どれも使わない:

  $ cat > short.kel <<'KEL'
  > echoln(show(0.0001))
  > echoln(show(0.00001))
  > echoln(show(0.000123))
  > echoln(show(100000.0))
  > echoln(show(1.0e15))
  > KEL
  $ diktor short.kel
  0.0001
  1e-5
  0.000123
  100000.0
  1000000000000000.0

show の結果は、そのままソースに書ける:

  $ cat > roundtrip.kel <<'KEL'
  > let a: Float64 = 12345678901234568.0
  > let b: Float64 = 1e16
  > let c: Float64 = 1e-5
  > echoln(show(a))
  > echoln(show(b))
  > echoln(show(c))
  > KEL
  $ diktor roundtrip.kel
  12345678901234568.0
  1e16
  1e-5

非有限値は nan、inf、-inf と表示する。これらは Keleut のリテラルではないので、表記を規則として決めている。
NaN の符号は環境によって違うので、符号付きの NaN も nan と表示する:

  $ cat > infnan.kel <<'KEL'
  > echoln(show(1.0 / 0.0))
  > echoln(show(0.0 - 1.0 / 0.0))
  > echoln(show(0.0 / 0.0))
  > echoln(show(0.0 - 0.0 / 0.0))
  > KEL
  $ diktor infnan.kel
  inf
  -inf
  nan
  nan

実行時エラーの中の Float64 も、読み戻すと同じ値になる最短の表記で表示する。
警告が示す反例(1.0)は、実際にどの節にも一致しない値である:

  $ cat > nomatch.kel <<'KEL'
  > let f(x: Float64): Int32 = x match {
  >   case 0.0 => 1
  > }
  > echoln(show(f(0.1 + 0.2)))
  > KEL
  $ diktor nomatch.kel
  ⚠ match が非網羅的です。たとえば 1.0 が漏れています
  実行時エラー: match のどの節にも一致しません: 0.30000000000000004
  [3]

浮動小数のパターンが重複しているかどうかは、値ごとに異なるキーで判定する。
近いが異なる値の節を、冗長と誤って警告しない:

  $ cat > fdup.kel <<'KEL'
  > let f(x: Float64): Int32 = x match {
  >   case 1.0              => 1
  >   case 1.0000000000001  => 2
  >   case _                => 3
  > }
  > echoln(show(f(1.0)))
  > echoln(show(f(1.0000000000001)))
  > KEL
  $ diktor fdup.kel
  1
  2
  $ diktor --type-check --strict-exhaustive fdup.kel > /dev/null; echo "exit: $?"
  exit: 0

+0.0 と -0.0 は同じパターンとして扱う(実行時の == の結果に合わせる):

  $ cat > zdup.kel <<'KEL'
  > let g(x: Float64): Int32 = x match {
  >   case 0.0  => 1
  >   case -0.0 => 2
  >   case _    => 3
  > }
  > echoln(show(g(-0.0)))
  > echoln(show(g(0.0)))
  > KEL
  $ diktor zdup.kel
  ⚠ 第 2 節は到達不能です(冗長)
  1
  1

Int64 の 16 進リテラルのパターンは、64 ビットの値で区別する。
0x7FFFFFFFFFFFFFFF を -1 と同じ値とみなして、冗長と誤って警告することはない:

  $ cat > idup.kel <<'KEL'
  > let f(x: Int64): Int32 = x match {
  >   case -1                  => 1
  >   case 0x7FFFFFFFFFFFFFFF  => 2
  >   case _                   => 3
  > }
  > echoln(show(f(0i64 - 1i64)))
  > echoln(show(f(0x7FFFFFFFFFFFFFFF)))
  > KEL
  $ diktor idup.kel
  1
  2
  $ diktor --type-check --strict-exhaustive idup.kel > /dev/null; echo "exit: $?"
  exit: 0

基数が違っても、値が同じなら同じパターンとして扱う:

  $ cat > radix.kel <<'KEL'
  > let g(n: Int32): Int32 = n match {
  >   case 1    => 1
  >   case 0x1  => 2
  >   case _    => 3
  > }
  > KEL
  $ diktor --type-check --no-prelude radix.kel
  g : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)

反例には、節が扱っていない具体的な値を出す。文字列は空文字列、a、aa の順に、
Float64 は 0.0 から、整数は 0 から順に探し、節にない最初の値を出す:

  $ cat > cx.kel <<'KEL'
  > let g(s: String): Int32 = s match {
  >   case "a" => 1
  >   case "b" => 2
  > }
  > let h(x: Float64): Int32 = x match {
  >   case 0.0 => 1
  >   case 1.0 => 2
  > }
  > let k(n: Int32): Int32 = n match {
  >   case 0 => 1
  >   case 1 => 2
  > }
  > let e(s: String): Int32 = s match {
  >   case "" => 1
  > }
  > KEL
  $ diktor --type-check --no-prelude cx.kel
  g : (String) => Int32
  ⚠ match が非網羅的です。たとえば "" が漏れています
  h : (Float64) => Int32
  ⚠ match が非網羅的です。たとえば 2.0 が漏れています
  k : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 2 が漏れています
  e : (String) => Int32
  ⚠ match が非網羅的です。たとえば "a" が漏れています

i32、i64、f64 以外の接尾辞は言語にないので、型エラーとして拒否し、終了コード 1 で終了する
(LangSpec §4.2、§15.5)。
診断は、ソースに書いたとおりの表記でリテラルと接尾辞を示す。
幅の大きすぎる接尾辞 i9999 も、ほかの接尾辞と同じ診断になる:

  $ printf 'echoln(show(1u8))\n' > u8.kel
  $ diktor u8.kel
  ! u8.kel:1:13: 型エラー: 数値リテラル 1u8 の接尾辞 u8 はありません(接尾辞は i32、i64、f64 だけです)
  [1]

  $ printf 'echoln(show(1i9999))\n' > w9999.kel
  $ diktor w9999.kel
  ! w9999.kel:1:13: 型エラー: 数値リテラル 1i9999 の接尾辞 i9999 はありません(接尾辞は i32、i64、f64 だけです)
  [1]

先頭に 0 のある接尾辞も、トークンはソースの表記のままである(1i032 は 1i32 にならない):

  $ printf 'let x = 1i032\n' > lead0.kel
  $ diktor --dump-tokens lead0.kel | tail -2
     1  1i032
     2  <EOF>

意味を持つ接尾辞は i32、i64、f64 の 3 つだけで、同じ値に読める別の表記(i032、f064)は
ほかの接尾辞と同じく受理しない(LangSpec §4.2、付録 A.2):

  $ diktor lead0.kel
  ! lead0.kel:1:9: 型エラー: 数値リテラル 1i032 の接尾辞 i032 はありません(接尾辞は i32、i64、f64 だけです)
  [1]
  $ printf 'echoln(show(7f064))\n' > lead0f.kel
  $ diktor lead0f.kel
  ! lead0f.kel:1:13: 型エラー: 数値リテラル 7f064 の接尾辞 f064 はありません(接尾辞は i32、i64、f64 だけです)
  [1]

基数付きのリテラル、浮動小数のリテラルの接尾辞、パターンの位置、対話的な実行でも同じ型エラーになる:

  $ printf 'let x = 0xffu8\n' > hexu8.kel
  $ diktor hexu8.kel
  ! hexu8.kel:1:9: 型エラー: 数値リテラル 0xffu8 の接尾辞 u8 はありません(接尾辞は i32、i64、f64 だけです)
  [1]
  $ printf 'let x = 1.5f32\n' > f32.kel
  $ diktor f32.kel
  ! f32.kel:1:9: 型エラー: 数値リテラル 1.5f32 の接尾辞 f32 はありません(接尾辞は i32、i64、f64 だけです)
  [1]
  $ cat > patsfx.kel <<'EOF'
  > let f(n: Int32): Int32 = n match {
  >   case 1i8 => 0
  >   case _ => 1
  > }
  > EOF
  $ diktor patsfx.kel
  ! patsfx.kel:2:8: 型エラー: 数値リテラル 1i8 の接尾辞 i8 はありません(接尾辞は i32、i64、f64 だけです)
  [1]
  $ printf '1u8\n1 + 1\n' | diktor --repl
  ! <stdin>:1:1: 型エラー: 数値リテラル 1u8 の接尾辞 u8 はありません(接尾辞は i32、i64、f64 だけです)
  _ : Int32 = 2

浮動小数の本体に整数の接尾辞を付けたリテラルは、接尾辞の幅を調べる前に、本体のエラーとして報告する:

  $ printf 'let x = 1.5i8\n' > floati8.kel
  $ diktor floati8.kel
  ! floati8.kel:1:9: 型エラー: 数値リテラル 1.5i8 は浮動小数の本体に整数接尾辞が付いています
  [1]

Int8 は言語にない数値型の名前なので、宣言のない通常の型名として解決する。
int8.kel は型引数のない Int8 を型の位置に書く。宣言がないので未知の型になり、
診断に数値型の一覧が付く。
int8user.kel は、ユーザが同じ名前の型を宣言すれば使えることを示す:

  $ printf 'let f(x: Int8): Int8 = x\n' > int8.kel
  $ diktor int8.kel
  ! int8.kel:1:10: 型エラー: 未知の型: Int8(数値型は Int32、Int64、Float64 だけです)
  [1]
  $ cat > int8user.kel <<'EOF'
  > newtype Int8 = Int8(Int32)
  > let f(x: Int8): Int8 = x
  > echoln("ok")
  > EOF
  $ diktor int8user.kel
  ok

小数部を省いた浮動小数リテラル(1.、2.e3、1.f64)も書ける:

  $ cat > dotlit.kel <<'KEL'
  > let x: Float64 = 1.
  > let y = 2.e3
  > let z = 1.f64
  > echoln(show(x))
  > echoln(show(y))
  > echoln(show(z))
  > KEL
  $ diktor dotlit.kel
  1.0
  2000.0
  1.0

照合対象が Int32 のとき、10 進の 4294967295 は Int32 として読めない。同じビット列になる
16 進の 0xFFFFFFFF の節と並べても、宣言の終わりに型エラーになる(LangSpec §4.2):

  $ cat > mask.kel <<'KEL'
  > let f(x: Int32): Int32 = x match {
  >   case 4294967295 => 1
  >   case 0xFFFFFFFF => 2
  >   case _          => 3
  > }
  > echoln(show(f(0 - 1)))
  > KEL
  $ diktor --type-check mask.kel
  f : (Int32) => Int32
  ! mask.kel:2:8: 型エラー: 数値リテラルのパターン 4294967295 は Int32 の範囲を超えるので、どの値にも一致しません
  [1]

照合対象が Int64 のとき、0xFFFFFFFF と -1 は別の値なので、網羅性検査は両方の節を
残し、-1 の節を冗長と報告しない(Int32 として読めば、どちらも同じ -1 になる):

  $ cat > mask64.kel <<'KEL'
  > let f(x: Int64): Int32 = x match {
  >   case 0xFFFFFFFF => 1
  >   case -1 => 2
  >   case _ => 3
  > }
  > echoln(show(f(-1i64)) + show(f(4294967295i64)))
  > KEL
  $ diktor mask64.kel
  21
  $ diktor --type-check --strict-exhaustive mask64.kel
  f : (Int64) => Int32
  _ : {}

パターンの整数リテラルは、宣言の終わりに照合対象の型で読み、読めなければ
そのリテラルを指す型エラーにする(LangSpec §4.2)。読める範囲は、10 進では符号付きの範囲、
16 進ではビット幅で決まる。入れ子のパターン、操作節の引数、型が既定化で
Int32 に決まる注釈なしの引数でも同じである:

  $ cat > litpat.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 0x1FFFFFFFF => 1  case _ => 2 }
  > KEL
  $ diktor litpat.kel
  ! litpat.kel:1:41: 型エラー: 数値リテラルのパターン 0x1FFFFFFFF は Int32 の範囲を超えるので、どの値にも一致しません
  [1]
  $ printf 'let b(x: Int64): Int32 = x match { case 9223372036854775808 => 1  case _ => 2 }\n' > lit64.kel
  $ diktor lit64.kel
  ! lit64.kel:1:41: 型エラー: 数値リテラルのパターン 9223372036854775808 は Int64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ printf 'let c(o: Option[Int32]): Int32 = o match { case Some(4294967295) => 1  case _ => 2 }\n' > litnest.kel
  $ diktor litnest.kel
  ! litnest.kel:1:54: 型エラー: 数値リテラルのパターン 4294967295 は Int32 の範囲を超えるので、どの値にも一致しません
  [1]
  $ printf 'let d = fn(x) => x match { case 4294967295 => 1i32  case _ => 2i32 }\n' > litdef.kel
  $ diktor litdef.kel
  ! litdef.kel:1:33: 型エラー: 数値リテラルのパターン 4294967295 は Int32 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > litop.kel <<'KEL'
  > effect Ask = { ask: (Int32) => Int32 }
  > let r = { perform ask(7) } handle {
  >   case ask(4294967295) => resume(1)
  >   case ask(_) => resume(2)
  >   case return(v) => v
  > }
  > KEL
  $ diktor litop.kel
  ! litop.kel:3:12: 型エラー: 数値リテラルのパターン 4294967295 は Int32 の範囲を超えるので、どの値にも一致しません
  [1]

型の境界値のリテラルと、その型で読めるリテラルは受理する。ローカルの束縛で、網羅性検査の後に
照合対象の型が Int64 に決まる形も、Int64 で読んで受理する:

  $ cat > litok.kel <<'KEL'
  > let f(x: Int32): Int32 = x match {
  >   case 2147483647 => 1
  >   case -2147483648 => 2
  >   case 0xFFFFFFFF => 3
  >   case _ => 4
  > }
  > let id[A](y: A): A = y
  > let g(n: Int64): Int32 = {
  >   let k = id(fn(x) => x match { case 4294967295 => 1  case _ => 2 })
  >   k(n)
  > }
  > echoln(show(f(0 - 1)) + show(g(4294967295i64)))
  > KEL
  $ diktor litok.kel
  31

浮動小数の本体に整数の接尾辞は書けない。小数部を省いた形(1.)と指数の付いた形(1e0)に
整数の接尾辞を付けたリテラルも、型エラーで拒否する:

  $ printf 'let x = 1.i32\n' > fi.kel
  $ diktor --type-check fi.kel
  ! fi.kel:1:9: 型エラー: 数値リテラル 1.i32 は浮動小数の本体に整数接尾辞が付いています
  [1]

  $ printf 'let y = 1e0i64\n' > fe.kel
  $ diktor --type-check fe.kel
  ! fe.kel:1:9: 型エラー: 数値リテラル 1e0i64 は浮動小数の本体に整数接尾辞が付いています
  [1]

注釈のない引数(型は既定化の前で、Fractional の制約を持つ型変数である)でも、反例を浮動小数の表記で出す:

  $ cat > wit.kel <<'KEL'
  > let h = fn(x) => x match {
  >   case 0.0 => 1i32
  >   case 1.0 => 2i32
  > }
  > KEL
  $ diktor --type-check wit.kel
  h : (Float64) => Int32
  ⚠ match が非網羅的です。たとえば 2.0 が漏れています

残りの 3 つの変換(__i32_to_i64、__i32_to_f64、__i64_to_f64)は、どの入力にも結果が
あるので、実行時エラーにならない。__i64_to_f64 は、仮数部に収まらない値を丸める:

  $ cat > conv3.kel <<'KEL'
  > echoln(show(__i32_to_i64(2147483647)))
  > echoln(show(__i32_to_f64(2147483647)))
  > echoln(show(__i64_to_f64(9007199254740993i64)))
  > KEL
  $ diktor conv3.kel
  2147483647
  2147483647.0
  9007199254740992.0

整数演算のオーバーフローは折り返す(LangSpec §4.3)。sample.kel の §2 と §14 は、この動作を暫定としている。
変換の実行時エラーと扱いが違うのは、整数演算が必ずその型で表現できる値を返すためである:

  $ cat > wrap.kel <<'KEL'
  > let maxi = 2147483647
  > let mini = 0 - maxi - 1
  > echoln(show(maxi + 1))
  > echoln(show(mini - 1))
  > echoln(show(maxi * 2))
  > echoln(show(9223372036854775807i64 + 1i64))
  > KEL
  $ diktor wrap.kel
  -2147483648
  2147483647
  -2
  -9223372036854775808

String は UTF-8 のバイト列である(sample.kel の §2)。長さも部分文字列もバイト単位で数える。Char 型はない:

  $ cat > utf8.kel <<'KEL'
  > echoln(show(__string_length("あ")))
  > echoln(__string_sub("あい", 0, 3))
  > KEL
  $ diktor utf8.kel
  3
  あ

  $ printf 'let c: Char = 1\n' > nochar.kel
  $ diktor --type-check nochar.kel
  ! nochar.kel:1:8: 型エラー: 未知の型: Char
  [1]

非有限値のリテラルはない。文字列化した表記 nan と inf は読み戻せない(sample.kel の §14 の TODO):

  $ printf 'let x: Float64 = nan\n' > nanlit.kel
  $ diktor --type-check nanlit.kel
  ! nanlit.kel:1:18: 型エラー: 未束縛の変数: nan
  [1]

式に書いた整数リテラルも、型が決まった後に、その型の数値として読む(§4.2)。
読めないリテラルは、その式を評価するかどうかによらず、型エラーになる。
既定化で Int32 に決まるリテラル:

  $ cat > erange1.kel <<'KEL'
  > echoln("before")
  > let x = 2147483648
  > KEL
  $ diktor erange1.kel
  ! erange1.kel:2:9: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]

注釈で型が決まるリテラル、接尾辞の付いたリテラル、Int64 の範囲を超えるリテラル:

  $ cat > erange2.kel <<'KEL'
  > let x: Int32 = 4294967295
  > KEL
  $ diktor erange2.kel
  ! erange2.kel:1:16: 型エラー: 数値リテラル 4294967295 は Int32 の範囲を超えます
  [1]
  $ cat > erange3.kel <<'KEL'
  > let x = 3000000000i32
  > KEL
  $ diktor erange3.kel
  ! erange3.kel:1:9: 型エラー: 数値リテラル 3000000000i32 は Int32 の範囲を超えます
  [1]
  $ cat > erange4.kel <<'KEL'
  > let x: Int64 = 9223372036854775808
  > KEL
  $ diktor erange4.kel
  ! erange4.kel:1:16: 型エラー: 数値リテラル 9223372036854775808 は Int64 の範囲を超えます
  [1]

16 進のリテラルは、ビット列として読む。8 桁までは Int32 に収まり、9 桁からは超える:

  $ cat > erange5.kel <<'KEL'
  > echoln(show(0xFFFFFFFF))
  > let y = 0x100000000
  > KEL
  $ diktor erange5.kel
  ! erange5.kel:2:9: 型エラー: 数値リテラル 0x100000000 は Int32 の範囲を超えます
  [1]

呼ばれない関数の本体、選ばれない if の枝、インスタンスのメソッドの本体に書いても、型エラーになる:

  $ cat > erange6.kel <<'KEL'
  > let f() = 2147483648
  > echoln("x")
  > KEL
  $ diktor erange6.kel
  ! erange6.kel:1:11: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]
  $ cat > erange7.kel <<'KEL'
  > let x = if true then 1 else 2147483648
  > KEL
  $ diktor erange7.kel
  ! erange7.kel:1:29: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]
  $ cat > erange8.kel <<'KEL'
  > type class Big[A] { val big: (A) => Int32 }
  > type instance Big[Boolean] { let big(b) = 2147483648 }
  > KEL
  $ diktor erange8.kel
  ! erange8.kel:2:43: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]

括弧で囲んだリテラルの前の - は Neg.neg の呼び出しなので、-(2147483648) のリテラルは範囲を超える。
括弧のない -2147483648 は 1 つのリテラルで、Int32 に収まる:

  $ cat > erange9.kel <<'KEL'
  > echoln(show(-2147483648))
  > echoln(show(-(2147483648)))
  > KEL
  $ diktor erange9.kel
  ! erange9.kel:2:15: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]

検査は既定化の後に行う。同じ宣言の中で Int64 に決まるリテラルは受理する:

  $ cat > erange10.kel <<'KEL'
  > let a: Int64 = 2147483648
  > let b = 2147483648 + 1i64
  > let idf[A](x: A): A = x
  > let c: Int64 = idf(4294967295)
  > echoln(show(a + b + c))
  > KEL
  $ diktor erange10.kel
  8589934592

1 つの宣言に、範囲を超える式のリテラルとパターンのリテラルの両方があるときは、先に推論したほうを報告する。
match では、照合する式のリテラルが先で、節のパターンが後である:

  $ cat > erange11.kel <<'KEL'
  > let x = 2147483648 match { case 4294967295 => 1 case _ => 2 }
  > KEL
  $ diktor erange11.kel
  ! erange11.kel:1:9: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]

let のパターンに書いたリテラルも、同じ検査を受ける。let では、右辺の式が先である:

  $ cat > erange12.kel <<'KEL'
  > let 4294967295 = 1
  > KEL
  $ diktor erange12.kel
  ! erange12.kel:1:5: 型エラー: 数値リテラルのパターン 4294967295 は Int32 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > erange13.kel <<'KEL'
  > let 4294967295 = 2147483648
  > KEL
  $ diktor erange13.kel
  ! erange13.kel:1:18: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]

型検査だけを行うときと、対話的な実行でも同じである。:type も同じ診断を出力する:

  $ diktor --type-check erange6.kel
  f : () => Int32
  ! erange6.kel:1:11: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  [1]
  $ diktor --repl <<'KEL'
  > let f() = 2147483648
  > 2147483648
  > :type 2147483648
  > let g(): Int64 = 2147483648
  > g()
  > KEL
  ! <stdin>:1:11: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  ! <stdin>:2:1: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  ! <stdin>:3:7: 型エラー: 数値リテラル 2147483648 は Int32 の範囲を超えます
  g : () => Int64 = <fn>
  _ : Int64 = 2147483648

網羅漏れの反例は、どのガードなしの節にも一致しない値でなければならない(LangSpec §11.2)。
2 進と 8 進の 0、接尾辞 f64 の付いた 0 も、反例の候補の 0 と同じ値として扱う:

  $ cat > cxradix.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 0b0 => 1 }
  > let b(x: Int32): Int32 = x match { case 0o0 => 1 }
  > let c(x: Int32): Int32 = x match { case -0b0 => 1 }
  > let d(x: Int64): Int32 = x match { case 0b0i64 => 1 }
  > let e(x: Int32): Int32 = x match { case 0 => 1 case 0b1 => 2 }
  > let f(x: Int32): Int32 = x match { case 0 => 1 case 1 => 2 case 2 => 3 case 0b11 => 4 case 0o4 => 5 }
  > let g(x: (Int32, Boolean)): Int32 = x match { case (0b0, true) => 1 }
  > let h(x: Option[Int32]): Int32 = x match { case Some(0o0) => 1 case None => 2 }
  > let i(0b0: Int32): Int32 = 1
  > let j(x: {n: Int64, s: String}): Int32 = x match { case {n = 0o0, s = ""} => 1 }
  > let k = fn(x) => x match { case 0b0 => 1i32 }
  > KEL
  $ diktor --type-check cxradix.kel
  a : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 1 が漏れています
  b : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 1 が漏れています
  c : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 1 が漏れています
  d : (Int64) => Int32
  ⚠ match が非網羅的です。たとえば 1 が漏れています
  e : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 2 が漏れています
  f : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 5 が漏れています
  g : ((Int32, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (1, true) が漏れています
  h : (Option[Int32]) => Int32
  ⚠ match が非網羅的です。たとえば Some(1) が漏れています
  i : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 1 が漏れています
  j : ({n: Int64, s: String}) => Int32
  ⚠ match が非網羅的です。たとえば {n = 1, s = _} が漏れています
  k : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 1 が漏れています
  $ cat > cxfloat.kel <<'KEL'
  > let a(x: Float64): Int32 = x match { case 0f64 => 1 }
  > let b(x: Float64): Int32 = x match { case -0f64 => 1 }
  > let c(x: Float64): Int32 = x match { case 0.0 => 1 case 1f64 => 2 }
  > let d = fn(x) => x match { case 0f64 => 1i32 }
  > let e(x: Option[Float64]): Int32 = x match { case Some(0f64) => 1 case None => 2 }
  > KEL
  $ diktor --type-check cxfloat.kel
  a : (Float64) => Int32
  ⚠ match が非網羅的です。たとえば 1.0 が漏れています
  b : (Float64) => Int32
  ⚠ match が非網羅的です。たとえば 1.0 が漏れています
  c : (Float64) => Int32
  ⚠ match が非網羅的です。たとえば 2.0 が漏れています
  d : (Float64) => Int32
  ⚠ match が非網羅的です。たとえば 1.0 が漏れています
  e : (Option[Float64]) => Int32
  ⚠ match が非網羅的です。たとえば Some(1.0) が漏れています

Int32 の -0xFFFFFFFF と、Int64 の -0xFFFFFFFFFFFFFFFF は 1 である。候補の 1 は飛ばして 2 を示す。
Int64 の -0xFFFFFFFF は 1 でないので、cxneg の d では 1 も正しい反例だが、検査は列の型を見ないので 2 を示す。
示した値を渡すと、どの節にも一致しない:

  $ cat > cxneg.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 0 => 1 case -0xFFFFFFFF => 2 }
  > let b(x: Int64): Int32 = x match { case 0 => 1 case -0xFFFFFFFFFFFFFFFF => 2 }
  > let c(x: Int32): Int32 = x match { case 0 => 1 case 1 => 2 case -0b11111111111111111111111111111110 => 3 }
  > let d(x: Int64): Int32 = x match { case 0 => 1 case -0xFFFFFFFF => 2 }
  > KEL
  $ diktor --type-check cxneg.kel
  a : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 2 が漏れています
  b : (Int64) => Int32
  ⚠ match が非網羅的です。たとえば 2 が漏れています
  c : (Int32) => Int32
  ⚠ match が非網羅的です。たとえば 3 が漏れています
  d : (Int64) => Int32
  ⚠ match が非網羅的です。たとえば 2 が漏れています
  $ cat > cxrun.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 0 => 1 case -0xFFFFFFFF => 2 }
  > echoln(show(a(1)))
  > echoln(show(a(2)))
  > KEL
  $ diktor cxrun.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば 2 が漏れています
  2
  実行時エラー: match のどの節にも一致しません: 2
  exit: 3

同じ値を別の表記で書いた節は、到達できない節として報告する。
0x1f64 は接尾辞の付いた浮動小数ではなく、16 進の整数 8036 である(dupsame の c):

  $ cat > dupnew.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 0b0 => 1 case 0 => 2 case _ => 3 }
  > let b(x: Int32): Int32 = x match { case 0 => 1 case 0o0 => 2 case _ => 3 }
  > let c(x: Int32): Int32 = x match { case 0b0 => 1 case 0x0 => 2 case _ => 3 }
  > let d(x: Int64): Int32 = x match { case 0b0i64 => 1 case 0i64 => 2 case _ => 3 }
  > let e(x: Int32): Int32 = x match { case 0xFFFFFFFF => 1 case 0b11111111111111111111111111111111 => 2 case _ => 3 }
  > let f(x: Float64): Int32 = x match { case 1.0 => 1 case 1f64 => 2 case _ => 3 }
  > let g(x: Float64): Int32 = x match { case 0.0 => 1 case -0f64 => 2 case _ => 3 }
  > let h(x: Float64): Int32 = x match { case 9007199254740993f64 => 1 case 9007199254740992f64 => 2 case _ => 3 }
  > let i(x: (Int32, Boolean)): Int32 = x match { case (0b11, _) => 1 case (3, true) => 2 case _ => 3 }
  > KEL
  $ diktor --type-check dupnew.kel
  a : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  b : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  c : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  d : (Int64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  e : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  f : (Float64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  g : (Float64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  h : (Float64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  i : ((Int32, Boolean)) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  $ cat > dupsame.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 1 => 1 case 0x1 => 2 case _ => 3 }
  > let b(x: Int32): Int32 = x match { case 0b0 => 1 case 0o0 => 2 case _ => 3 }
  > let c(x: Int64): Int32 = x match { case 0x1f64 => 1 case 8036 => 2 case _ => 3 }
  > let d(x: Float64): Int32 = x match { case 0.0 => 1 case -0.0 => 2 case _ => 3 }
  > let e(x: Float64): Int32 = x match { case 1. => 1 case 10e-1 => 2 case _ => 3 }
  > KEL
  $ diktor --type-check dupsame.kel
  a : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  b : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  c : (Int64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  d : (Float64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  e : (Float64) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  $ printf 'let f(x: Int32): Int32 = x match { case 0b0 => 1 case 0 => 2 case _ => 3 }\n' > dupstrict.kel
  $ diktor --type-check --strict-exhaustive dupstrict.kel; echo "exit: $?"
  f : (Int32) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  exit: 1

Int32 と Int64 の片方だけで同じ値になる表記の組は、報告しない。
報告しない組は到達できないだけで、結果は変わらない。違う値の組では、第 2 節に届く:

  $ cat > dupmiss.kel <<'KEL'
  > let a(x: Int32): Int32 = x match { case 0xFFFFFFFF => 1 case -1 => 2 case _ => 3 }
  > let b(x: Int64): Int32 = x match { case 4294967295 => 1 case 0xFFFFFFFF => 2 case _ => 3 }
  > let c(x: Int64): Int32 = x match { case 0xFFFFFFFFFFFFFFFF => 1 case -1 => 2 case _ => 3 }
  > let d(x: Int32): Int32 = x match { case 0x80000000 => 1 case -2147483648 => 2 case _ => 3 }
  > KEL
  $ diktor --type-check dupmiss.kel
  a : (Int32) => Int32
  b : (Int64) => Int32
  c : (Int64) => Int32
  d : (Int32) => Int32
  $ cat > dupdistinct.kel <<'KEL'
  > let a(x: Int64): Int32 = x match { case 0xFFFFFFFF => 1 case -1 => 2 case _ => 3 }
  > let b(x: Int64): Int32 = x match { case 0x7FFFFFFFFFFFFFFF => 1 case -1 => 2 case _ => 3 }
  > let c(x: Int64): Int32 = x match { case 9007199254740993 => 1 case 9007199254740992 => 2 case _ => 3 }
  > let d(x: Int64): Int32 = x match { case 0x80000000 => 1 case -2147483648 => 2 case _ => 3 }
  > let e(x: Float64): Int32 = x match { case 0.1 => 1 case 0.10000000000000002 => 2 case _ => 3 }
  > let f(x: Float64): Int32 = x match { case 5e-324 => 1 case 0.0 => 2 case _ => 3 }
  > let g(x: Int64): Int32 = x match { case 0x1f64 => 1 case 1 => 2 case _ => 3 }
  > let h(x: Int32): Int32 = x match { case 0b0 if x < 0 => 1 case 0 => 2 case _ => 3 }
  > let id[A](y: A): A = y
  > let i(n: Int64): Int32 = {
  >   let k = id(fn(x) => x match { case 0xFFFFFFFF => 1  case -1 => 2  case _ => 3 })
  >   k(n)
  > }
  > echoln(show(a(-1i64)))
  > echoln(show(b(-1i64)))
  > echoln(show(c(9007199254740992i64)))
  > echoln(show(d(-2147483648i64)))
  > echoln(show(e(0.10000000000000002)))
  > echoln(show(f(0.0)))
  > echoln(show(g(1i64)))
  > echoln(show(h(0)))
  > echoln(show(i(-1i64)))
  > KEL
  $ diktor dupdistinct.kel
  2
  2
  2
  2
  2
  2
  2
  2
  2

反例の中の _ は、その位置の任意の値を表す。
ただし、行の末尾が開いている構造的ヴァリアントの位置では、ガードなしの節がその位置に挙げていないケースの値を表す。
(_, true) は、節に挙げた (#Click(_), true) を含まない:

  $ cat > cxopen.kel <<'KEL'
  > let f(ev, on: Boolean): Int32 = (ev, on) match { case (#Click(n), true) => n case (_, false) => 0 }
  > echoln(show(f(#Click(7), true)))
  > echoln(show(f(#Key, true)))
  > KEL
  $ diktor cxopen.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば (_, true) が漏れています
  7
  実行時エラー: match のどの節にも一致しません: (#Key, true)
  exit: 3

行の末尾が開いているレコードの位置は、レコードのパターンの記法で示し、検査の時点で分かっているフィールドだけを書く。
{_item = 1} は、ほかのフィールドを持つ (1, 5) にも当てはまる:

  $ cat > cxopenrec.kel <<'KEL'
  > let f[R](t: {_item: Int32 extends R}): String = t match { case {_item = 0, ...r} => "z" }
  > echoln(f((0, 5)))
  > echoln(f((1, 5)))
  > KEL
  $ diktor cxopenrec.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば {_item = 1} が漏れています
  z
  実行時エラー: match のどの節にも一致しません: (1, 5)
  exit: 3

フィールドの型が値を持たないときは、示した形の値が存在しないことがある。
f が受け取れる値は Ok だけなので、Err(_) の値は作れない:

  $ cat > cxnever.kel <<'KEL'
  > newtype Res[A, E] = Ok(A) | Err(E)
  > let f(r: Res[Int32, Never]): Int32 = r match { case Ok(n) => n }
  > echoln(show(f(Ok(1))))
  > KEL
  $ diktor cxnever.kel; echo "exit: $?"
  ⚠ match が非網羅的です。たとえば Err(_) が漏れています
  1
  exit: 0

## 行の末尾が開いているレコードの位置の反例

行の末尾が開いているレコードの位置は、ラベルが _item だけでも、タプルの記法にしない。
タプルの記法のパターンは行を閉じるので、注釈で固定された行変数とは型が合わない:

  $ cat > cxor1.kel <<'KEL'
  > let one[R](r: {_item: Boolean extends R}): Int32 = r match { case {_item = true} => 1 }
  > let two[R](r: {_item: Boolean, _item: Boolean extends R}): Int32 =
  >   r match { case {_item = false} => 1 case {_item = true, _item = false} => 2 }
  > KEL
  $ diktor --type-check cxor1.kel
  one : ({_item: Boolean extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {_item = false} が漏れています
  two : ({_item: Boolean, _item: Boolean extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {_item = true, _item = true} が漏れています

分かっているフィールドがなければ {} と示す:

  $ cat > cxor2.kel <<'KEL'
  > let none[R](r: {extends R}): Int32 = r match { }
  > KEL
  $ diktor --type-check cxor2.kel
  none : ({extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {} が漏れています

どの節もフィールドの値を書いていなければ、そのフィールドを _ と示す:

  $ cat > cxor3.kel <<'KEL'
  > let any[R](r: {_item: Boolean extends R}): Int32 = r match { }
  > KEL
  $ diktor --type-check cxor3.kel
  any : ({_item: Boolean extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {_item = _} が漏れています

タプルの要素の位置でも同じである。外側の閉じた行はタプルの記法のままである:

  $ cat > cxor4.kel <<'KEL'
  > let elem[R](p: ({_item: Boolean extends R}, Boolean)): Int32 =
  >   p match { case ({_item = true}, true) => 1 case (_, false) => 2 }
  > KEL
  $ diktor --type-check cxor4.kel
  elem : (({_item: Boolean extends R1}, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば ({_item = false}, true) が漏れています

ヴァリアントのペイロードが、分かっているフィールドのない開いた行なら、#A({}) と示す:

  $ cat > cxor5.kel <<'KEL'
  > let pay[R: RecordRow](p: (#A({extends R}) | #B, Boolean)): Int32 =
  >   p match { case (#A({}), true) => 1 case (#B, _) => 2 }
  > KEL
  $ diktor --type-check cxor5.kel
  pay : ((#A({extends R1}) | #B, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (#A({}), false) が漏れています

newtype の引数の位置でも同じである:

  $ cat > cxor6.kel <<'KEL'
  > newtype N[R: RecordRow] = MkN({_item: Boolean extends R})
  > let arg[R: RecordRow](n: N[R]): Int32 = n match { case MkN({_item = true}) => 1 }
  > KEL
  $ diktor --type-check cxor6.kel
  arg : (N[R1]) => Int32
  ⚠ match が非網羅的です。たとえば MkN({_item = false}) が漏れています

行が開いているかどうかは、検査の時点の型で決まる。
注釈のない引数の行は、検査の時点では開いている。
later の行は、検査の後で let (a,) = x が閉じるが、反例の示し方は変わらない:

  $ cat > cxor7.kel <<'KEL'
  > let free(r) = r match { case {_item = true} => 1 }
  > let later(x) = { let n = x match { case {_item = true} => 1 }; let (a,) = x; n }
  > KEL
  $ diktor --type-check cxor7.kel
  free : ({_item: Boolean extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {_item = false} が漏れています
  later : ((Boolean,)) => Int32
  ⚠ match が非網羅的です。たとえば {_item = false} が漏れています

示された反例を節として足すと、警告は消え、関数の型は変わらない:

  $ cat > cxor8.kel <<'KEL'
  > let one[R](r: {_item: Boolean extends R}): Int32 = r match { case {_item = true} => 1 case {_item = false} => 0 }
  > let two[R](r: {_item: Boolean, _item: Boolean extends R}): Int32 =
  >   r match { case {_item = false} => 1 case {_item = true, _item = false} => 2 case {_item = true, _item = true} => 0 }
  > let none[R](r: {extends R}): Int32 = r match { case {} => 0 }
  > let any[R](r: {_item: Boolean extends R}): Int32 = r match { case {_item = _} => 0 }
  > let elem[R](p: ({_item: Boolean extends R}, Boolean)): Int32 =
  >   p match { case ({_item = true}, true) => 1 case (_, false) => 2 case ({_item = false}, true) => 0 }
  > let pay[R: RecordRow](p: (#A({extends R}) | #B, Boolean)): Int32 =
  >   p match { case (#A({}), true) => 1 case (#B, _) => 2 case (#A({}), false) => 0 }
  > newtype N[R: RecordRow] = MkN({_item: Boolean extends R})
  > let arg[R: RecordRow](n: N[R]): Int32 = n match { case MkN({_item = true}) => 1 case MkN({_item = false}) => 0 }
  > let free(r) = r match { case {_item = true} => 1 case {_item = false} => 0 }
  > let later(x) = { let n = x match { case {_item = true} => 1 case {_item = false} => 0 }; let (a,) = x; n }
  > KEL
  $ diktor --type-check cxor8.kel
  one : ({_item: Boolean extends R1}) => Int32
  two : ({_item: Boolean, _item: Boolean extends R1}) => Int32
  none : ({extends R1}) => Int32
  any : ({_item: Boolean extends R1}) => Int32
  elem : (({_item: Boolean extends R1}, Boolean)) => Int32
  pay : ((#A({extends R1}) | #B, Boolean)) => Int32
  arg : (N[R1]) => Int32
  free : ({_item: Boolean extends R1}) => Int32
  later : ((Boolean,)) => Int32

閉じた行の位置と、_item 以外のラベルが混じる開いた行の位置は、示し方が変わらない。
開いたヴァリアントの行の位置も変わらない:

  $ cat > cxor9.kel <<'KEL'
  > let c1(r: (Boolean,)): Int32 = r match { case (true,) => 1 }
  > let c2(r: {}): Int32 = r match { }
  > newtype N[R: RecordRow] = MkN({_item: Boolean extends R})
  > let c3(n: N[{}]): Int32 = n match { case MkN({_item = true}) => 1 }
  > let c4(n: N[{y: Int32}]): Int32 = n match { case MkN({_item = true}) => 1 }
  > let c5[R](r: {_item: Boolean, x: Boolean extends R}): Int32 = r match { case {_item = true} => 1 }
  > let c6[R](r: {x: Boolean extends R}): Int32 = r match { case {x = true} => 1 }
  > let c7[R: RecordRow](v: #A({extends R}) | #B): Int32 = v match { case #B => 1 }
  > KEL
  $ diktor --type-check cxor9.kel
  c1 : ((Boolean,)) => Int32
  ⚠ match が非網羅的です。たとえば (false,) が漏れています
  c2 : ({}) => Int32
  ⚠ match が非網羅的です。たとえば () が漏れています
  c3 : (N[{}]) => Int32
  ⚠ match が非網羅的です。たとえば MkN((false,)) が漏れています
  c4 : (N[{y: Int32}]) => Int32
  ⚠ match が非網羅的です。たとえば MkN({_item = false, y = _}) が漏れています
  c5 : ({_item: Boolean, x: Boolean extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {_item = false, x = true} が漏れています
  c6 : ({x: Boolean extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {x = false} が漏れています
  c7 : (#A({extends R1}) | #B) => Int32
  ⚠ match が非網羅的です。たとえば #A(_) が漏れています

Float64 の表示は、桁数 p に丸めるとき、最も近い値に丸め、2 つの値から等距離なら p 桁目が偶数になるほうに丸める。
先の 3 つは 17 桁目で等距離になる値である。
5.9604644775390625e-8 は、16 桁では偶数の側に丸めた表記が元の値に戻らないので、17 桁になる。
600000000000000.25 は 16 桁目で等距離になる:

  $ cat > fround.kel <<'KEL'
  > echoln(show(1125899906842624.25))
  > echoln(show(1125899906842624.75))
  > echoln(show(-1125899906842624.25))
  > echoln(show(5.9604644775390625e-8))
  > echoln(show(600000000000000.25))
  > KEL
  $ diktor fround.kel
  1125899906842624.2
  1125899906842624.8
  -1125899906842624.2
  5.9604644775390625e-8
  600000000000000.2

Float64 のリテラルは、10 進数として読み、最も近い値に丸める(§4.2)。
丸めた結果が無限大になるリテラルは、整数リテラルと同じく、評価するかどうかによらず型エラーになる。
既定化で Float64 に決まるリテラル:

  $ cat > frange1.kel <<'KEL'
  > echoln("before")
  > let x = 1e999
  > KEL
  $ diktor frange1.kel
  ! frange1.kel:2:9: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]

注釈で型が決まるリテラル、接尾辞 f64 の付いた整数の表記、区切りの _ のある表記、小数点より前に桁を並べた表記:

  $ cat > frange2.kel <<'KEL'
  > let x: Float64 = 1e309
  > KEL
  $ diktor frange2.kel
  ! frange2.kel:1:18: 型エラー: 数値リテラル 1e309 は Float64 の範囲を超えます
  [1]
  $ cat > frange3.kel <<'KEL'
  > let x = 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f64
  > KEL
  $ diktor frange3.kel
  ! frange3.kel:1:9: 型エラー: 数値リテラル 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f64 は Float64 の範囲を超えます
  [1]
  $ cat > frange4.kel <<'KEL'
  > let x = 1_000.000_0e306
  > KEL
  $ diktor frange4.kel
  ! frange4.kel:1:9: 型エラー: 数値リテラル 1_000.000_0e306 は Float64 の範囲を超えます
  [1]
  $ cat > frange5.kel <<'KEL'
  > let x = 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999.5
  > KEL
  $ diktor frange5.kel
  ! frange5.kel:1:9: 型エラー: 数値リテラル 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999.5 は Float64 の範囲を超えます
  [1]
  $ cat > frange6.kel <<'KEL'
  > let x = 0.000001e315
  > KEL
  $ diktor frange6.kel
  ! frange6.kel:1:9: 型エラー: 数値リテラル 0.000001e315 は Float64 の範囲を超えます
  [1]

- をまとめたリテラルは、符号を含めて 1 つのリテラルとして報告する。- とリテラルの間に空白があっても同じである。
括弧で囲んだリテラルの前の - と、2 項の - の右のリテラルは、符号のないリテラルである:

  $ cat > frange7.kel <<'KEL'
  > let x = -1e400
  > KEL
  $ diktor frange7.kel
  ! frange7.kel:1:9: 型エラー: 数値リテラル -1e400 は Float64 の範囲を超えます
  [1]
  $ cat > frange8.kel <<'KEL'
  > let x = - 1e400
  > KEL
  $ diktor frange8.kel
  ! frange8.kel:1:9: 型エラー: 数値リテラル -1e400 は Float64 の範囲を超えます
  [1]
  $ cat > frange9.kel <<'KEL'
  > let x = -(1e400)
  > KEL
  $ diktor frange9.kel
  ! frange9.kel:1:11: 型エラー: 数値リテラル 1e400 は Float64 の範囲を超えます
  [1]
  $ cat > frange10.kel <<'KEL'
  > let x = 0.0 - 1e400
  > KEL
  $ diktor frange10.kel
  ! frange10.kel:1:15: 型エラー: 数値リテラル 1e400 は Float64 の範囲を超えます
  [1]

境目は、絶対値 2^1024 - 2^970 である。最大の有限値 2^1024 - 2^971 と 2^1024 との中間に当たる。
これより小さいリテラルは、最大の有限値に丸まる。1.7976931348623158e308 は境目より小さい。
3 行目からは、境目より 1 だけ小さい整数を 3 つの表記で書いたものと、その後に 9 を 82 桁続けた小数である:

  $ cat > fedge1.kel <<'KEL'
  > echoln(show(1.7976931348623157e308))
  > echoln(show(1.7976931348623158e308))
  > echoln(show(179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791.0))
  > echoln(show(179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791f64))
  > echoln(show(179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791e0))
  > echoln(show(179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791.9999999999999999999999999999999999999999999999999999999999999999999999999999999999))
  > echoln(show(-1.7976931348623158e308))
  > echoln(show(-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791.0))
  > KEL
  $ diktor fedge1.kel
  1.7976931348623157e308
  1.7976931348623157e308
  1.7976931348623157e308
  1.7976931348623157e308
  1.7976931348623157e308
  1.7976931348623157e308
  -1.7976931348623157e308
  -1.7976931348623157e308

境目の値と、それより大きいリテラルは拒否する。1.7976931348623159e308 は境目より大きい。
境目の値を 3 つの表記と、仮数と指数に分けた表記で書いたもの、境目に小数の端数を足したもの、境目より 1 だけ大きい整数、負の境目の値:

  $ cat > fedge2.kel <<'KEL'
  > let x = 1.7976931348623159e308
  > KEL
  $ diktor fedge2.kel
  ! fedge2.kel:1:9: 型エラー: 数値リテラル 1.7976931348623159e308 は Float64 の範囲を超えます
  [1]
  $ cat > fedge3.kel <<'KEL'
  > let x = 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.0
  > KEL
  $ diktor fedge3.kel
  ! fedge3.kel:1:9: 型エラー: 数値リテラル 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.0 は Float64 の範囲を超えます
  [1]
  $ cat > fedge4.kel <<'KEL'
  > let x = 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792f64
  > KEL
  $ diktor fedge4.kel
  ! fedge4.kel:1:9: 型エラー: 数値リテラル 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792f64 は Float64 の範囲を超えます
  [1]
  $ cat > fedge5.kel <<'KEL'
  > let x = 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792e0
  > KEL
  $ diktor fedge5.kel
  ! fedge5.kel:1:9: 型エラー: 数値リテラル 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792e0 は Float64 の範囲を超えます
  [1]
  $ cat > fedge6.kel <<'KEL'
  > let x = 1.79769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792e308
  > KEL
  $ diktor fedge6.kel
  ! fedge6.kel:1:9: 型エラー: 数値リテラル 1.79769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792e308 は Float64 の範囲を超えます
  [1]
  $ cat > fedge7.kel <<'KEL'
  > let x = 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.00000000000000000000000000000000000000001
  > KEL
  $ diktor fedge7.kel
  ! fedge7.kel:1:9: 型エラー: 数値リテラル 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.00000000000000000000000000000000000000001 は Float64 の範囲を超えます
  [1]
  $ cat > fedge8.kel <<'KEL'
  > let x = 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497793.0
  > KEL
  $ diktor fedge8.kel
  ! fedge8.kel:1:9: 型エラー: 数値リテラル 179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497793.0 は Float64 の範囲を超えます
  [1]
  $ cat > fedge9.kel <<'KEL'
  > let x = -179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.0
  > KEL
  $ diktor fedge9.kel
  ! fedge9.kel:1:9: 型エラー: 数値リテラル -179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.0 は Float64 の範囲を超えます
  [1]

指数の大きい表記は、仮数が小さければ範囲に収まる。仮数が 0 なら、指数によらず 0 である:

  $ cat > fexp1.kel <<'KEL'
  > echoln(show(0.0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e400))
  > echoln(show(0e999))
  > echoln(show(0.0e99999))
  > echoln(show(10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e-400))
  > KEL
  $ diktor fexp1.kel
  1e300
  0.0
  0.0
  1.0

絶対値が小さいリテラルは、同じ丸めで非正規化数か 0 になり、受理する。- をまとめたリテラルは -0.0 になる。
2.4703282292062327e-324 は最小の非正規化数の半分より小さく、2.4703282292062328e-324 は大きい:

  $ cat > fzero.kel <<'KEL'
  > echoln(show(1e-400))
  > echoln(show(-1e-999))
  > echoln(show(2.4703282292062327e-324))
  > echoln(show(2.4703282292062328e-324))
  > echoln(show(1e-320))
  > echoln(show(0.0 match { case 1e-400 => 1 case _ => 2 }))
  > echoln(show(1.0 / 0.0))
  > echoln(show(1e308 * 10.0))
  > KEL
  $ diktor fzero.kel
  0.0
  -0.0
  0.0
  5e-324
  1e-320
  1
  inf
  inf

パターンに書いたリテラルも、同じ検査を受ける。match の節、- をまとめたパターン、組の中、let のパターン、引数のパターン:

  $ cat > fpat1.kel <<'KEL'
  > let f(x: Float64): Int32 = x match { case 1e999 => 1 case _ => 2 }
  > KEL
  $ diktor fpat1.kel
  ! fpat1.kel:1:43: 型エラー: 数値リテラルのパターン 1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > fpat2.kel <<'KEL'
  > let f(x: Float64): Int32 = x match { case -1e999 => 1 case _ => 2 }
  > KEL
  $ diktor fpat2.kel
  ! fpat2.kel:1:43: 型エラー: 数値リテラルのパターン -1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > fpat3.kel <<'KEL'
  > let f(x: (Int32, Float64)): Int32 = x match { case (1, 1.7976931348623159e308) => 1 case _ => 2 }
  > KEL
  $ diktor fpat3.kel
  ! fpat3.kel:1:56: 型エラー: 数値リテラルのパターン 1.7976931348623159e308 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > fpat4.kel <<'KEL'
  > let 1e999 = 1.0
  > KEL
  $ diktor fpat4.kel
  ! fpat4.kel:1:5: 型エラー: 数値リテラルのパターン 1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > fpat5.kel <<'KEL'
  > let f(1e999: Float64): Int32 = 1
  > KEL
  $ diktor fpat5.kel
  ! fpat5.kel:1:7: 型エラー: 数値リテラルのパターン 1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > fpat6.kel <<'KEL'
  > let f = fn(x) => x match { case 1e999 => 1 case _ => 2 }
  > KEL
  $ diktor fpat6.kel
  ! fpat6.kel:1:33: 型エラー: 数値リテラルのパターン 1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]

範囲を超えるリテラルのパターンが 2 つ並ぶと、到達不能の警告は出力せず、最初のリテラルの型エラーを報告する。
式のリテラルとパターンのリテラルの両方があるときは、先に推論したほうを報告する:

  $ cat > fpat7.kel <<'KEL'
  > let f(x: Float64): Int32 = x match { case 1e999 => 1 case 1e1000 => 2 case _ => 3 }
  > KEL
  $ diktor --type-check fpat7.kel
  f : (Float64) => Int32
  ! fpat7.kel:1:43: 型エラー: 数値リテラルのパターン 1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  [1]
  $ cat > fpat8.kel <<'KEL'
  > let x = 1e999 match { case 1e1000 => 1 case _ => 2 }
  > KEL
  $ diktor fpat8.kel
  ! fpat8.kel:1:9: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]

無限大に一致させるには、ガードで比べる:

  $ cat > fpat9.kel <<'KEL'
  > let inf = 1.0 / 0.0
  > let f(x: Float64): String = x match { case y if y == inf => "+inf" case y if y == 0.0 - inf => "-inf" case _ => "other" }
  > echoln(f(inf))
  > echoln(f(0.0 - inf))
  > echoln(f(1.7976931348623157e308))
  > KEL
  $ diktor fpat9.kel
  +inf
  -inf
  other

呼ばれない関数の本体、選ばれない if の枝、インスタンスのメソッドの本体、一般化する束縛の本体に書いても、型エラーになる:

  $ cat > flazy1.kel <<'KEL'
  > let f() = 1e999
  > echoln("x")
  > KEL
  $ diktor flazy1.kel
  ! flazy1.kel:1:11: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ cat > flazy2.kel <<'KEL'
  > echoln(show(if false then 1e999 else 0.0))
  > KEL
  $ diktor flazy2.kel
  ! flazy2.kel:1:27: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ cat > flazy3.kel <<'KEL'
  > type class Big[A] { val big: (A) => Float64 }
  > type instance Big[Boolean] { let big(b) = 1e999 }
  > KEL
  $ diktor flazy3.kel
  ! flazy3.kel:2:43: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ cat > flazy4.kel <<'KEL'
  > let g(x) = x + 1e999
  > echoln(show(g(1.0)))
  > KEL
  $ diktor flazy4.kel
  ! flazy4.kel:1:16: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ cat > flazy5.kel <<'KEL'
  > let idf[A](x: A): A = x
  > let pair[A, B](a: A, b: B): (A, B) = (a, b)
  > let p = pair(idf(1e999), 1)
  > KEL
  $ diktor flazy5.kel
  ! flazy5.kel:3:18: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]

基数の接頭辞の付いたリテラルは整数なので、この検査の対象ではない。0x1e999 は 16 進の整数 0x1E999 である:

  $ cat > fhex.kel <<'KEL'
  > echoln(show(0x1e999))
  > KEL
  $ diktor fhex.kel
  125337

型検査だけを行うときと、対話的な実行でも同じである。対話的な実行は、拒否の後も次の入力へ進む:

  $ diktor --type-check flazy1.kel
  f : () => Float64
  ! flazy1.kel:1:11: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ diktor --repl <<'KEL'
  > let f() = 1e999
  > 1e999
  > :type -1e999
  > 1.0 match { case 1e999 => 1 case _ => 2 }
  > 1.7976931348623158e308
  > -1e-999
  > let g(): Float64 = 1e308
  > g() * 10.0
  > KEL
  ! <stdin>:1:11: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  ! <stdin>:2:1: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  ! <stdin>:3:7: 型エラー: 数値リテラル -1e999 は Float64 の範囲を超えます
  ! <stdin>:4:18: 型エラー: 数値リテラルのパターン 1e999 は Float64 の範囲を超えるので、どの値にも一致しません
  _ : Float64 = 1.7976931348623157e308
  _ : Float64 = -0.0
  g : () => Float64 = <fn>
  _ : Float64 = inf
