extern の引数に書けるパターンの検査である(LangSpec §17)。
外部関数には本体がないので、引数のパターンを照合する箇所がない。
変数と _ のほかのパターンは、照合されると誤解されないように型エラーにする。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

リテラルのパターンを受理すると、sqrt(9.0) が照合に失敗せずに 3.0 になってしまう。module の中でも同じである:

  $ cat > x01number.kel <<'KEL'
  > extern "C" let sqrt(4.0: Float64): Float64
  > echoln(show(sqrt(9.0)))
  > KEL
  $ diktor x01number.kel; echo "exit: $?"
  ! x01number.kel:1:21: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1
  $ cat > x06module.kel <<'KEL'
  > module X { pub extern "C" let sqrt(4.0: Float64): Float64 }
  > echoln(show(X.sqrt(9.0)))
  > KEL
  $ diktor x06module.kel; echo "exit: $?"
  ! x06module.kel:1:36: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1

コンストラクタ、レコード、空のレコード、タプルのパターンも、"prim" と "C" のどちらでも拒否する:

  $ cat > x02ctor.kel <<'KEL'
  > extern "prim" let foo(x: Int32, Some(y): Option[Int32]): Int32
  > echoln("ok")
  > KEL
  $ diktor x02ctor.kel; echo "exit: $?"
  ! x02ctor.kel:1:33: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1
  $ cat > x03record.kel <<'KEL'
  > extern "prim" let foo({a}: {a: Int32}): Int32
  > echoln("ok")
  > KEL
  $ diktor x03record.kel; echo "exit: $?"
  ! x03record.kel:1:23: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1
  $ cat > x04unit.kel <<'KEL'
  > extern "prim" let foo((): {}): Int32
  > echoln("ok")
  > KEL
  $ diktor x04unit.kel; echo "exit: $?"
  ! x04unit.kel:1:23: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1
  $ cat > x05tuple.kel <<'KEL'
  > pub extern "prim" let foo((x, y): (Int32, Int32)): Int32
  > echoln("ok")
  > KEL
  $ diktor x05tuple.kel; echo "exit: $?"
  ! x05tuple.kel:1:27: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1

パターンの形は、パターンの型より先に調べる。未知のコンストラクタや、注釈と合わない型が書いてあっても、同じ診断になる:

  $ cat > x07unknownctor.kel <<'KEL'
  > extern "prim" let foo(NoSuch(x): Int32): Int32
  > KEL
  $ diktor x07unknownctor.kel; echo "exit: $?"
  ! x07unknownctor.kel:1:23: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1
  $ cat > x08mismatch.kel <<'KEL'
  > extern "C" let sqrt(Some(x): Float64): Float64
  > KEL
  $ diktor x08mismatch.kel; echo "exit: $?"
  ! x08mismatch.kel:1:21: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  exit: 1

変数と _ は、型注釈や括弧を付けても書ける。同じ名前の変数を 2 回書けないことは、関数の引数と同じである:

  $ cat > x10ok.kel <<'KEL'
  > extern "C" let sqrt(_: Float64): Float64
  > extern "C" let cos((x): Float64): Float64
  > extern "prim" let foo((x), _, ((y)): Int32): Int32
  > echoln(show(sqrt(9.0)))
  > KEL
  $ diktor x10ok.kel; echo "exit: $?"
  3.0
  exit: 0
  $ cat > x11dup.kel <<'KEL'
  > extern "prim" let foo(x: Int32, x: Int32): Int32
  > KEL
  $ diktor x11dup.kel; echo "exit: $?"
  ! x11dup.kel:1:33: 型エラー: 同じパターン内で変数 x が重複しています
  exit: 1

対話的な実行では、この誤りの後も次の入力を受け付ける:

  $ diktor --repl <<'EOF2'
  > extern "C" let sqrt(4.0: Float64): Float64
  > extern "C" let sqrt(x: Float64): Float64
  > sqrt(9.0)
  > EOF2
  ! <stdin>:1:21: 型エラー: extern の引数に書けるパターンは、変数か _ だけです(外部関数には本体がないので、パターンを照合しません)
  _ : Float64 = 3.0
