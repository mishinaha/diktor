処理系が名前で実装に結び付ける宣言の、シグネチャの検査のテストである。
実装は、引数が宣言の型の値であることを前提にする。
型を偽った宣言を受理すると、型検査を通ったプログラムが、実行で誤った結果になるか異常終了する。
そこで型検査は、これらの宣言の型を、処理系が持つシグネチャと照合する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

extern "prim" の既知名(実装表にある 48 個の実装名)は、引数と返り値の型が表と一致しなければならない。
--no-prelude を付けると、ユーザのファイルがこれらの名前を宣言できる。

引数と返り値の型が違う宣言:

  $ cat > bs1.kel <<'KEL'
  > extern "prim" let __int32_add(x: String, y: String): String
  > KEL
  $ diktor --no-prelude --type-check bs1.kel
  ! bs1.kel:1:1: 型エラー: extern "prim" の既知名 __int32_add の型は (Int32, Int32) => Int32 でなければなりません
  [1]

引数の個数が違う宣言:

  $ cat > bs2.kel <<'KEL'
  > extern "prim" let __int32_neg(x: Int32, y: Int32): Int32
  > KEL
  $ diktor --no-prelude --type-check bs2.kel
  ! bs2.kel:1:1: 型エラー: extern "prim" の既知名 __int32_neg の型は (Int32) => Int32 でなければなりません
  [1]

引数を型パラメータにした宣言:

  $ cat > bs3.kel <<'KEL'
  > extern "prim" let __int32_neg[A](x: A): Int32
  > KEL
  $ diktor --no-prelude --type-check bs3.kel
  ! bs3.kel:1:1: 型エラー: extern "prim" の既知名 __int32_neg の型は (Int32) => Int32 でなければなりません
  [1]

返り値を型パラメータにした宣言:

  $ cat > bs4.kel <<'KEL'
  > extern "prim" let __int32_neg[A](x: Int32): A
  > KEL
  $ diktor --no-prelude --type-check bs4.kel
  ! bs4.kel:1:1: 型エラー: extern "prim" の既知名 __int32_neg の型は (Int32) => Int32 でなければなりません
  [1]

引数の型注釈を省いた宣言:

  $ cat > bs5.kel <<'KEL'
  > extern "prim" let __string_length(x): Int32
  > KEL
  $ diktor --no-prelude --type-check bs5.kel
  ! bs5.kel:1:1: 型エラー: extern "prim" の既知名 __string_length の型は (String) => Int32 でなければなりません
  [1]

__panic は、引数が String で、返り値が制約のない型パラメータでなければならない:

  $ cat > bs6.kel <<'KEL'
  > extern "prim" let __panic(message: Int32): Int32
  > KEL
  $ diktor --no-prelude --type-check bs6.kel
  ! bs6.kel:1:1: 型エラー: extern "prim" の既知名 __panic の型は [A] (String) => A でなければなりません
  [1]

__panic の返り値を Never と書いた宣言も拒否する。シグネチャを 1 つの形に保つためである:

  $ cat > bs7.kel <<'KEL'
  > extern "prim" let __panic(message: String): Never
  > KEL
  $ diktor --no-prelude --type-check bs7.kel
  ! bs7.kel:1:1: 型エラー: extern "prim" の既知名 __panic の型は [A] (String) => A でなければなりません
  [1]

__panic の型パラメータに制約を付けた宣言:

  $ cat > bs8.kel <<'KEL'
  > extern "prim" let __panic[A: Show](message: String): A
  > KEL
  $ diktor --no-prelude --type-check bs8.kel
  ! bs8.kel:1:1: 型エラー: extern "prim" の既知名 __panic の型は [A] (String) => A でなければなりません
  [1]

型は、エイリアスを展開してから比べる。String のエイリアスは Int32 の位置に書けない:

  $ cat > bs9.kel <<'KEL'
  > type I = String
  > extern "prim" let __int32_add(x: I, y: I): I
  > KEL
  $ diktor --no-prelude --type-check bs9.kel
  ! bs9.kel:2:1: 型エラー: extern "prim" の既知名 __int32_add の型は (Int32, Int32) => Int32 でなければなりません
  [1]

module の中の宣言も照合する。照合のキーは、修飾しない実装名である:

  $ cat > bs10.kel <<'KEL'
  > module M {
  >   pub extern "prim" let __int32_add(x: String, y: String): String
  > }
  > KEL
  $ diktor --no-prelude --type-check bs10.kel
  ! bs10.kel:2:3: 型エラー: extern "prim" の既知名 __int32_add の型は (Int32, Int32) => Int32 でなければなりません
  [1]

表と一致する宣言は受理する。エフェクト行、引数の名前、型パラメータの個数は照合しない。
行を @ {} と書いても、行変数で書いてもよい。Int32 のエイリアスは Int32 の位置に書ける。
引数にも返り値にも現れない型パラメータを足してもよい。表にない実装名は、照合せずに受理する:

  $ cat > bs11.kel <<'KEL'
  > extern "prim" let __int32_add(x: Int32, y: Int32): Int32
  > extern "prim" let __int32_sub(x: Int32, y: Int32): Int32 @ {}
  > extern "prim" let __int32_mul[E](x: Int32, y: Int32): Int32 @ E
  > extern "prim" let __int32_div[A](x: Int32, y: Int32): Int32
  > type I = Int32
  > extern "prim" let __int32_rem(x: I, y: I): I
  > extern "prim" let __int32_neg(value: Int32): Int32
  > extern "prim" let __panic[A, E](message: String): A @ E
  > extern "prim" let __not_a_primitive(x: String): Int32
  > module M {
  >   pub extern "prim" let __int64_add(x: Int64, y: Int64): Int64
  > }
  > let r: Int32 = __int32_mul(__int32_neg(3), __int32_rem(__int32_div(__int32_sub(__int32_add(20, 1), 0), 2), 4))
  > let s: Int64 = M.__int64_add(1i64, 2i64)
  > KEL
  $ diktor --no-prelude --type-check bs11.kel
  __int32_add : (Int32, Int32) => Int32
  __int32_sub : (Int32, Int32) => Int32 @ {}
  __int32_mul : (Int32, Int32) => Int32
  __int32_div : (Int32, Int32) => Int32
  __int32_rem : (Int32, Int32) => Int32
  __int32_neg : (Int32) => Int32
  __panic : (String) => A
  __not_a_primitive : (String) => Int32
  M.__int64_add : (Int64, Int64) => Int64
  r : Int32
  s : Int64
  $ diktor --no-prelude bs11.kel; echo "exit: $?"
  exit: 0

--prelude で差し替えたプレリュードの宣言も、同じように照合する。診断はプレリュードのファイルの位置を指す:

  $ cat > bspre1.kel <<'KEL'
  > extern "prim" let __show_int32(x: String): String
  > KEL
  $ printf '%s\n' 'let x = 1' > bsuse.kel
  $ diktor --prelude bspre1.kel --type-check bsuse.kel
  ! bspre1.kel:1:1: 型エラー: extern "prim" の既知名 __show_int32 の型は (Int32) => String でなければなりません
  [1]
  $ diktor --prelude bspre1.kel bsuse.kel
  ! bspre1.kel:1:1: 型エラー: extern "prim" の既知名 __show_int32 の型は (Int32) => String でなければなりません
  [1]

上で --no-prelude のユーザのファイルとして拒否した宣言は、プレリュードに書いても同じ診断で拒否する。
利用する側のファイル bsuse.kel などは printf で作る。プレリュードなしでは意味を持たないので、単独のプログラムとしては扱わない:

  $ for n in 2 3 4 5 6 7 8 9 10; do diktor --prelude bs$n.kel --type-check bsuse.kel; done
  ! bs2.kel:1:1: 型エラー: extern "prim" の既知名 __int32_neg の型は (Int32) => Int32 でなければなりません
  ! bs3.kel:1:1: 型エラー: extern "prim" の既知名 __int32_neg の型は (Int32) => Int32 でなければなりません
  ! bs4.kel:1:1: 型エラー: extern "prim" の既知名 __int32_neg の型は (Int32) => Int32 でなければなりません
  ! bs5.kel:1:1: 型エラー: extern "prim" の既知名 __string_length の型は (String) => Int32 でなければなりません
  ! bs6.kel:1:1: 型エラー: extern "prim" の既知名 __panic の型は [A] (String) => A でなければなりません
  ! bs7.kel:1:1: 型エラー: extern "prim" の既知名 __panic の型は [A] (String) => A でなければなりません
  ! bs8.kel:1:1: 型エラー: extern "prim" の既知名 __panic の型は [A] (String) => A でなければなりません
  ! bs9.kel:2:1: 型エラー: extern "prim" の既知名 __int32_add の型は (Int32, Int32) => Int32 でなければなりません
  ! bs10.kel:2:3: 型エラー: extern "prim" の既知名 __int32_add の型は (Int32, Int32) => Int32 でなければなりません
  [1]

上で受理した宣言は、プレリュードに書いても受理する:

  $ diktor --prelude bs11.kel --type-check bsuse.kel
  x : Int32

表と一致する宣言だけを持つプレリュードは受理する:

  $ cat > bspre2.kel <<'KEL'
  > extern "prim" let __int32_add(x: Int32, y: Int32): Int32
  > pub let inc(x: Int32): Int32 = __int32_add(x, 1)
  > KEL
  $ printf '%s\n' 'let y: Int32 = inc(41)' > bsuse2.kel
  $ diktor --prelude bspre2.kel --type-check bsuse2.kel
  y : Int32
  $ diktor --prelude bspre2.kel bsuse2.kel; echo "exit: $?"
  exit: 0

予約型名(Boolean / Int32 / Int64 / Float64 / String)は、差し替えたプレリュードでも再宣言できない。
再宣言を許すと、型を名前で照合する検査が、別の型を指す同じ名前で通ってしまう。

newtype による再宣言:

  $ cat > bspre3.kel <<'KEL'
  > newtype Int32 = I(String)
  > KEL
  $ diktor --prelude bspre3.kel --type-check bsuse.kel
  ! bspre3.kel:1:1: 型エラー: 組み込み型 Int32 は newtype で再宣言できません
  [1]

型エイリアスによる再宣言:

  $ cat > bspre4.kel <<'KEL'
  > type String = {}
  > KEL
  $ diktor --prelude bspre4.kel --type-check bsuse.kel
  ! bspre4.kel:1:1: 型エラー: 組み込み型 String は型エイリアスで再宣言できません
  [1]

effect による再宣言:

  $ cat > bspre5.kel <<'KEL'
  > effect Boolean = { b: () => {} }
  > KEL
  $ diktor --prelude bspre5.kel --type-check bsuse.kel
  ! bspre5.kel:1:1: 型エラー: 組み込み型 Boolean は effect で再宣言できません
  [1]

Float64 を別の型にして、extern "C" の既知名 sin の照合を通そうとするプレリュード:

  $ cat > bspre6.kel <<'KEL'
  > newtype Float64 = F({})
  > extern "C" let sin(x: Float64): Float64
  > KEL
  $ diktor --prelude bspre6.kel --type-check bsuse.kel
  ! bspre6.kel:1:1: 型エラー: 組み込み型 Float64 は newtype で再宣言できません
  [1]
  $ diktor --prelude bspre6.kel bsuse.kel
  ! bspre6.kel:1:1: 型エラー: 組み込み型 Float64 は newtype で再宣言できません
  [1]

処理系は、プレリュードの effect Console の操作 write を、標準出力への書き出しとして実装する。
実装は引数を文字列として読み、Unit を返す。そこで、プレリュードが宣言する write の型を (String) => {} と照合する。
診断は、write の型の位置を指す。

返り値の型が違う宣言。受理すると、perform write の結果を Float64 として使うプログラムが型検査を通る:

  $ cat > bscon1.kel <<'KEL'
  > pub effect Console = { write: (String) => Float64 }
  > KEL
  $ printf '%s\n' 'let x: Float64 = perform write("a")' 'let y = x + 1.0' > bsuse3.kel
  $ diktor --prelude bscon1.kel --type-check bsuse3.kel
  ! bscon1.kel:1:31: 型エラー: プレリュードの effect Console の操作 write の型は (String) => {} でなければなりません
  [1]
  $ diktor --prelude bscon1.kel bsuse3.kel
  ! bscon1.kel:1:31: 型エラー: プレリュードの effect Console の操作 write の型は (String) => {} でなければなりません
  [1]

引数の型が違う宣言:

  $ cat > bscon2.kel <<'KEL'
  > pub effect Console = { write: (Int32) => {} }
  > KEL
  $ diktor --prelude bscon2.kel --type-check bsuse.kel
  ! bscon2.kel:1:31: 型エラー: プレリュードの effect Console の操作 write の型は (String) => {} でなければなりません
  [1]

引数の個数が違う宣言:

  $ cat > bscon3.kel <<'KEL'
  > pub effect Console = { write: (String, String) => {} }
  > KEL
  $ diktor --prelude bscon3.kel --type-check bsuse.kel
  ! bscon3.kel:1:31: 型エラー: プレリュードの effect Console の操作 write の型は (String) => {} でなければなりません
  [1]

返り値を Never にした宣言:

  $ cat > bscon4.kel <<'KEL'
  > pub effect Console = { write: (String) => Never }
  > KEL
  $ diktor --prelude bscon4.kel --type-check bsuse.kel
  ! bscon4.kel:1:31: 型エラー: プレリュードの effect Console の操作 write の型は (String) => {} でなければなりません
  [1]

型は、エイリアスを展開してから比べる。Unit を Int32 のエイリアスにしたプレリュードは拒否し、診断は {} を求める:

  $ cat > bscon5.kel <<'KEL'
  > type Unit = Int32
  > pub effect Console = { write: (String) => Unit }
  > KEL
  $ diktor --prelude bscon5.kel --type-check bsuse.kel
  ! bscon5.kel:2:31: 型エラー: プレリュードの effect Console の操作 write の型は (String) => {} でなければなりません
  [1]

(String) => {} と一致する宣言は受理する。エイリアスで書いてもよい。
write のほかの操作を足した Console と、write のない Console も受理する。操作の集合は照合しない:

  $ cat > bscon6.kel <<'KEL'
  > type Unit = {}
  > type Text = String
  > pub effect Console = { write: (Text) => Unit, flush: () => Unit }
  > KEL
  $ cat > bscon7.kel <<'KEL'
  > pub effect Console = { flush: () => {} }
  > KEL
  $ printf '%s\n' 'let u: {} = perform write("ok\n")' > bsuse4.kel
  $ diktor --prelude bscon6.kel bsuse4.kel
  ok
  $ diktor --prelude bscon6.kel --type-check bsuse.kel
  x : Int32
  $ diktor --prelude bscon7.kel --type-check bsuse.kel
  x : Int32

操作名の重複と、矢印型でない操作は、その診断が型の照合の診断より先に出る:

  $ cat > bscon8.kel <<'KEL'
  > pub effect Console = { write: (Int32) => {}, write: (String) => {} }
  > KEL
  $ cat > bscon9.kel <<'KEL'
  > pub effect Console = { write: (Int32) => {}, other: Int32 }
  > KEL
  $ diktor --prelude bscon8.kel --type-check bsuse.kel
  ! bscon8.kel:1:53: 型エラー: 操作 write が二重に宣言されています
  [1]
  $ diktor --prelude bscon9.kel --type-check bsuse.kel
  ! bscon9.kel:1:53: 型エラー: 操作 other の型は矢印型でなければなりません
  [1]

--no-prelude でユーザが宣言した Console は、ランタイムの Console ではないので照合しない:

  $ cat > bscon10.kel <<'KEL'
  > effect Console = { write: (Int32) => {} }
  > KEL
  $ diktor --no-prelude --type-check bscon10.kel

対話的な実行は、プレリュードの effect Print の操作 print を、標準出力への書き出しとして実装する。
print の型も (String) => {} と照合する。対話的でない実行でも照合する。

引数の型が違う宣言と、返り値の型が違う宣言:

  $ cat > bsprint1.kel <<'KEL'
  > pub effect Print = { print: (Int32) => {} }
  > KEL
  $ cat > bsprint2.kel <<'KEL'
  > pub effect Print = { print: (String) => Int32 }
  > KEL
  $ printf 'let y = 1\n' | diktor --repl --prelude bsprint1.kel; echo "exit: $?"
  ! bsprint1.kel:1:29: 型エラー: プレリュードの effect Print の操作 print の型は (String) => {} でなければなりません
  exit: 1
  $ printf 'let y = 1\n' | diktor --repl --prelude bsprint2.kel; echo "exit: $?"
  ! bsprint2.kel:1:29: 型エラー: プレリュードの effect Print の操作 print の型は (String) => {} でなければなりません
  exit: 1
  $ diktor --prelude bsprint1.kel --type-check bsuse.kel
  ! bsprint1.kel:1:29: 型エラー: プレリュードの effect Print の操作 print の型は (String) => {} でなければなりません
  [1]

操作名の重複は、その診断が先に出る。一致する宣言は受理する:

  $ cat > bsprint3.kel <<'KEL'
  > pub effect Print = { print: (Int32) => {}, print: (String) => {} }
  > KEL
  $ cat > bsprint4.kel <<'KEL'
  > pub effect Print = { print: (String) => {} }
  > KEL
  $ printf 'let y = 1\n' | diktor --repl --prelude bsprint3.kel; echo "exit: $?"
  ! bsprint3.kel:1:51: 型エラー: 操作 print が二重に宣言されています
  exit: 1
  $ printf 'let y = 1\n' | diktor --repl --prelude bsprint4.kel; echo "exit: $?"
  y : Int32 = 1
  exit: 0

プレリュードの effect でも、操作の型の先頭の矢印に @ は書けない(LangSpec §13.2)。空の行 @ {} も書けない。
この診断は、型の照合の診断より先に出る(bsconrow2 は、型も (String) => {} と合わない)。
対話的な実行でも、プレリュードを読んだところで終了コード 1 になる:

  $ cat > bsconrow1.kel <<'KEL'
  > pub effect Console = { write: (String) => {} @ {}, flush: () => {} }
  > KEL
  $ cat > bsconrow2.kel <<'KEL'
  > pub effect Console = { write: (Int32) => {} @ Console }
  > KEL
  $ cat > bsconrow3.kel <<'KEL'
  > pub effect Console = { write: (String) => {} }
  > pub effect Print = { print: (String) => {} @ {} }
  > KEL
  $ diktor --prelude bsconrow1.kel --type-check bsuse.kel
  ! bsconrow1.kel:1:48: 型エラー: 操作 write の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --prelude bsconrow1.kel bsuse4.kel
  ! bsconrow1.kel:1:48: 型エラー: 操作 write の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --prelude bsconrow2.kel --type-check bsuse.kel
  ! bsconrow2.kel:1:47: 型エラー: 操作 write の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ diktor --prelude bsconrow3.kel --type-check bsuse.kel
  ! bsconrow3.kel:2:46: 型エラー: 操作 print の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  [1]
  $ printf 'let y = 1\n' | diktor --repl --prelude bsconrow1.kel; echo "exit: $?"
  ! bsconrow1.kel:1:48: 型エラー: 操作 write の型の先頭の矢印に @ は書けません(perform の行は、操作を処理する handle が決めます。LangSpec §13.2)
  exit: 1
