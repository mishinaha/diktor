無限大のリテラルを持つ KIR を、読み手がそのまま読むことのテストである(IRSpec 10.4 節)。
丸めた結果が無限大になる Float64 のリテラルは型エラーなので(LangSpec §4.2)、このような KIR はソースからは書けない。
KIR は Float64 のリテラルをビット列で持つので、読み手にとって、無限大のリテラルはほかの値のリテラルと同じである。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

float_inf.kir は、そのリテラルを受理していた版の Diktor が書き出したものである。ソースから作り直すことはできない。
元のソースは、次の float_inf.kel の 8 行である。
式の 1e999 と -1e999 は、ビット列 0x7ff0000000000000 と 0xfff0000000000000 のリテラルになり、パターンの 2 つも同じである:

  $ cat > float_inf.kel <<'KEL'
  > echoln(show(1e999))
  > echoln(show(-1e999))
  > let inf = 1.0 / 0.0
  > let f(x: Float64): String = x match { case 1e999 => "+inf" case -1e999 => "-inf" case _ => "other" }
  > echoln(f(inf))
  > echoln(f(0.0 - inf))
  > echoln(f(1.7976931348623157e308))
  > echoln(show(1e999 == inf))
  > KEL
  $ diktor --run-ir float_inf.kir
  inf
  -inf
  +inf
  -inf
  other
  true

元のソースは、型エラーになる。KIR も書き出さない:

  $ diktor float_inf.kel
  ! float_inf.kel:1:13: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ diktor --emit-ir out.kir float_inf.kel
  ! float_inf.kel:1:13: 型エラー: 数値リテラル 1e999 は Float64 の範囲を超えます
  [1]
  $ test -e out.kir
  [1]
