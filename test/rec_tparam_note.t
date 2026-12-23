再帰群の中で、完全なシグネチャを持たない束縛への、前にある束縛からの参照は単相である(LangSpec §6.3)。
前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決めると、2 つのスコーレム定数(診断では
「スコープ付きの型」)か、スコーレム定数と具体的な型が一致せずに、型エラーになる。
下の twotp、twotprev、concrete、recfield、rechkt、alias3 は、その報告に原因の説明を括弧で添える形である。
selfrec、selfret、recfieldself、notp、region は、何も添えない形である。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

[A: Eq] と [B: Eq] を注釈した 2 つの関数が互いを呼ぶ形である。f の本体が g を呼ぶ時点で、
g の引数の型が f の A に決まる。g の本体が f を呼ぶ位置(引数 x)で、A と g の B が
一致しない:

  $ cat > twotp.kel <<'KEL'
  > let rec f[A: Eq](x: A, y: A): Boolean = x == y && g(x, y)
  > and g[B: Eq](x: B, y: B): Boolean = x == y || f(x, y)
  > echoln(show(f(1, 2)))
  > KEL
  $ diktor twotp.kel
  ! twotp.kel:2:49: 型エラー: スコープ付きの型が一致しません: ς1 と ς2(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。f の型パラメータ A が g の型に現れるようになっています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3)
  [1]

2 つの束縛を逆の順に書いても、互いを呼ぶので同じ形の型エラーになる。報告に出る名前は
入れ替わる:

  $ cat > twotprev.kel <<'KEL'
  > let rec g[B: Eq](x: B, y: B): Boolean = x == y || f(x, y)
  > and f[A: Eq](x: A, y: A): Boolean = x == y && g(x, y)
  > echoln(show(f(1, 2)))
  > KEL
  $ diktor twotprev.kel
  ! twotprev.kel:2:49: 型エラー: スコープ付きの型が一致しません: ς1 と ς2(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。g の型パラメータ B が f の型に現れるようになっています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3)
  [1]

後ろの g の型パラメータの注釈を外すと、g の型は f の A から決まり、再帰群の終わりに
一般化されるので、型検査に通る:

  $ cat > twotpinfer.kel <<'KEL'
  > let rec f[A: Eq](x: A, y: A): Boolean = x == y && g(x, y)
  > and g(x, y) = x == y || f(x, y)
  > echoln(show(f(1, 2)))
  > KEL
  $ diktor twotpinfer.kel
  false

前にある束縛が、後ろの束縛の型パラメータの位置に具体的な型の値を渡す形である。不一致は、g の
本体の型を g の名前の型と一致させるところで起きる:

  $ cat > concrete.kel <<'KEL'
  > let rec f[A](x: A): Int32 = g(1i32)
  > and g[B](y: B): Int32 = 0
  > echoln(show(f(1)))
  > KEL
  $ diktor concrete.kel
  ! concrete.kel:2:5: 型エラー: スコープ付きの型が一致しません: Int32 と ς1(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。f の本体が、型パラメータを持つ g を参照しています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3、§18.2)
  [1]

selfrec では、前にある f が後ろの g を参照するが、g の型パラメータ B を Int32 に決めるのは
g 自身の本体の g(1i32)(多相再帰)なので、報告は前の束縛を挙げない。selfrecone は g だけの再帰群、
selfrecrev は 2 つを逆の順に書いた形で、どちらも selfrec と同じメッセージの型エラーになる:

  $ cat > selfrec.kel <<'KEL'
  > let rec f(n: Int32): Int32 = { let k = g; n }
  > and g[B](y: B): Int32 = g(1i32)
  > echoln(show(f(1i32)))
  > KEL
  $ diktor selfrec.kel
  ! selfrec.kel:2:5: 型エラー: スコープ付きの型が一致しません: Int32 と ς1
  [1]
  $ cat > selfrecone.kel <<'KEL'
  > let rec g[B](y: B): Int32 = g(1i32)
  > echoln(show(g(1i32)))
  > KEL
  $ diktor selfrecone.kel
  ! selfrecone.kel:1:9: 型エラー: スコープ付きの型が一致しません: Int32 と ς1
  [1]
  $ cat > selfrecrev.kel <<'KEL'
  > let rec g[B](y: B): Int32 = g(1i32)
  > and f(n: Int32): Int32 = { let k = g; n }
  > echoln(show(f(1i32)))
  > KEL
  $ diktor selfrecrev.kel
  ! selfrecrev.kel:1:9: 型エラー: スコープ付きの型が一致しません: Int32 と ς1
  [1]

selfret では、前にある f が useret(g) で g の返り値の位置を Int32 に決めるが、g の型パラメータ B
を Int32 に決めるのは g 自身の本体の g(1i32) なので、報告は前の束縛を挙げない:

  $ cat > selfret.kel <<'KEL'
  > let useret[X](h: (X) => Int32): Int32 = 0
  > let rec f(n: Int32): Int32 = useret(g)
  > and g[B](y: B) = g(1i32)
  > KEL
  $ diktor --type-check selfret.kel
  useret : ((A) => Int32 @ {}) => Int32
  ! selfret.kel:3:5: 型エラー: スコープ付きの型が一致しません: Int32 と ς1
  [1]

recfield では、前にある f が、g の注釈 {a: Int32, b: B} とラベルの順が違うレコード式
{b = 1i32, a = ???} を渡し、型が B であるフィールド b を Int32 に決めるので、報告は f を挙げる:

  $ cat > recfield.kel <<'KEL'
  > let rec f(n: Int32): Int32 = g({b = 1i32, a = ???})
  > and g[B](r: {a: Int32, b: B}): Int32 = 0
  > KEL
  $ diktor --type-check recfield.kel
  ! recfield.kel:2:5: 型エラー: スコープ付きの型が一致しません: Int32 と ς1(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。f の本体が、型パラメータを持つ g を参照しています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3、§18.2)
  [1]

recfieldself では、前にある f が、g の注釈 {a: B, b: Int32} とラベルの順が違うレコード式を渡すが、
型が B であるフィールド a は ??? のままで型が決まらないので、報告は f を挙げない。B を Int32 に決めるのは
g 自身の本体の呼び出しである。g だけの再帰群の recfieldselfone も、同じメッセージの型エラーになる:

  $ cat > recfieldself.kel <<'KEL'
  > let rec f(n: Int32): Int32 = g({b = 1i32, a = ???})
  > and g[B](r: {a: B, b: Int32}): Int32 = g({a = 1i32, b = 2i32})
  > KEL
  $ diktor --type-check recfieldself.kel
  ! recfieldself.kel:2:5: 型エラー: スコープ付きの型が一致しません: Int32 と ς1
  [1]
  $ cat > recfieldselfone.kel <<'KEL'
  > let rec g[B](r: {a: B, b: Int32}): Int32 = g({a = 1i32, b = 2i32})
  > KEL
  $ diktor --type-check recfieldselfone.kel
  ! recfieldselfone.kel:1:9: 型エラー: スコープ付きの型が一致しません: Int32 と ς1
  [1]

rechkt では、前にある f が、高カインドの型パラメータ F を持つ g の引数 F[Int32] の位置に
Option[Int32] の値を渡し、F を Option に決めるので、報告は f を挙げる:

  $ cat > rechkt.kel <<'KEL'
  > let rec f(n: Option[Int32]): Int32 = g(n)
  > and g[F[_]](y: F[Int32]): Int32 = 0
  > KEL
  $ diktor --type-check rechkt.kel
  ! rechkt.kel:2:5: 型エラー: スコープ付きの型が一致しません: Option と ς1(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。f の本体が、型パラメータを持つ g を参照しています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3、§18.2)
  [1]

alias3 では、前にある f の本体の fn(x) => g(x, x) が、g の型パラメータ B と C の位置を
具体的な型に決めずに、同じ単一化変数につなぐので、報告は f を挙げる。B と C はその単一化変数を通して
単一化され、g の名前の型と本体の型を一致させるところで、2 つのスコーレム定数が一致しない。
alias3rev は 2 つを逆の順に書いた形で、g の本体の検査が f の参照より先に終わるので、型検査に通る:

  $ cat > alias3.kel <<'KEL'
  > let rec f(n: Int32): Int32 = { let h = fn(x) => g(x, x); n }
  > and g[B, C](p: B, q: C): Int32 = 0
  > KEL
  $ diktor --type-check alias3.kel
  ! alias3.kel:2:5: 型エラー: スコープ付きの型が一致しません: ς1 と ς2(再帰群の中で、前にある束縛から後ろにある束縛への参照は単相です。f の本体が、型パラメータを持つ g を参照しています。前にある束縛の本体が後ろの束縛の型パラメータを何かの型に決める形は、型検査に通りません。LangSpec §6.3、§18.2)
  [1]
  $ cat > alias3rev.kel <<'KEL'
  > let rec g[B, C](p: B, q: C): Int32 = 0
  > and f(n: Int32): Int32 = { let h = fn(x) => g(x, x); n }
  > KEL
  $ diktor --type-check alias3rev.kel
  g : (A, B) => Int32
  f : (Int32) => Int32

notp は、型パラメータを持たない g の Int32 の位置に、f が自分の型パラメータ A の値を渡す
形で、報告に何も添えない。notprev は 2 つを逆の順に書いた形で、これも型エラーになり、何も添えない:

  $ cat > notp.kel <<'KEL'
  > let rec f[A](x: A): Int32 = g(x)
  > and g(y: Int32): Int32 = 0
  > echoln(show(f(1)))
  > KEL
  $ diktor notp.kel
  ! notp.kel:2:5: 型エラー: スコープ付きの型が一致しません: ς1 と Int32
  [1]
  $ cat > notprev.kel <<'KEL'
  > let rec g(y: Int32): Int32 = 0
  > and f[A](x: A): Int32 = g(x)
  > echoln(show(f(1)))
  > KEL
  $ diktor notprev.kel
  ! notprev.kel:2:27: 型エラー: スコープ付きの型が一致しません: ς1 と Int32
  [1]

region は、bump の本体の run の中で bump の引数の配列を使う形で、リージョンの取り違えの
報告に何も添えない。regionone は bump だけの再帰群で、同じメッセージの型エラーになる:

  $ cat > region.kel <<'KEL'
  > let rec f[h](a: MutableArray[h, Int32]): Unit = bump(a)
  > and bump[k](a: MutableArray[k, Int32]): Unit = run h2 { MutableArray.set(a, 0, 42) }
  > KEL
  $ diktor --type-check region.kel
  ! region.kel:2:74: 型エラー: ほかのリージョンの MutableArray を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]
  $ cat > regionone.kel <<'KEL'
  > let rec bump[k](a: MutableArray[k, Int32]): Unit = run h2 { MutableArray.set(a, 0, 42) }
  > KEL
  $ diktor --type-check regionone.kel
  ! regionone.kel:1:78: 型エラー: ほかのリージョンの MutableArray を使おうとしています(スコープ付きの型が一致しません: ς1 と ς2)
  [1]
