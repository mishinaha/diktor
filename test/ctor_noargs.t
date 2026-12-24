引数を 1 個も書かないコンストラクタパターン(C と C())は、すべてのフィールドを省略した形である(LangSpec §11.1)。
フィールドの個数と値によらず、そのコンストラクタの値に一致する。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

位置のフィールド 1 個のコンストラクタ。case C は case C(_) と同じ値に一致するので、2 番目の節には到達しない:

  $ cat > one.kel <<'KEL'
  > newtype T = C(Int32)
  > let get(t: T): Int32 = t match { case C => 0 case C(n) => n }
  > let unit(t: T): Int32 = t match { case C() => 1 }
  > echoln(show(get(C(7))))
  > echoln(show(unit(C(7))))
  > KEL
  $ diktor one.kel
  ⚠ 第 2 節は到達不能です(冗長)
  0
  1

フィールドが 2 個でも、名前付きのフィールドでも同じである。標準環境の Some と Cons にも書ける:

  $ cat > two.kel <<'KEL'
  > newtype P = MkP(Int32, Boolean)
  > newtype Q = MkQ(x: Int32, y: Boolean)
  > let p(v: P): Int32 = v match { case MkP => 2 }
  > let q(v: Q): Int32 = v match { case MkQ(y = true) => 3 case MkQ() => 4 }
  > let o(v: Option[Int32]): Int32 = v match { case Some => 5 case None => 6 }
  > let l(v: List[Int32]): Int32 = v match { case Cons => 7 case Nil => 8 }
  > echoln(show(p(MkP(1, true))))
  > echoln(show(q(MkQ(1, false))))
  > echoln(show(o(Some(9))))
  > echoln(show(l(Cons(1, Nil))))
  > KEL
  $ diktor two.kel
  2
  4
  5
  7

関数の引数と let のパターンにも書ける:

  $ cat > bind.kel <<'KEL'
  > newtype T = C(Int32)
  > let k(C): Int32 = 5
  > let C = C(7)
  > echoln(show(k(C(1))))
  > KEL
  $ diktor bind.kel
  5

位置で指定するパターンを 1 個でも書いたら、すべてのフィールドを書く:

  $ cat > pos.kel <<'KEL'
  > newtype P = MkP(Int32, Boolean)
  > let f(v: P): Int32 = v match { case MkP(_) => 0 }
  > KEL
  $ diktor --type-check pos.kel
  ! pos.kel:2:37: 型エラー: コンストラクタ MkP のパターンは 2 個のフィールドを取ります(1 個与えられました)
  [1]

フィールドのないコンストラクタに引数を書くと、個数が合わない:

  $ cat > none.kel <<'KEL'
  > let f(v: Option[Int32]): Int32 = v match { case None(x) => x case Some(n) => n }
  > KEL
  $ diktor --type-check none.kel
  ! none.kel:1:49: 型エラー: コンストラクタ None のパターンは 0 個のフィールドを取ります(1 個与えられました)
  [1]

構造的ヴァリアントのパターンに、この省略はない。#C と #C() は、ペイロードが Unit のラベルにだけ一致する:

  $ cat > var.kel <<'KEL'
  > type V = #C(Int32)
  > let f(v: V): Int32 = v match { case #C => 0 }
  > KEL
  $ diktor --type-check var.kel
  ! var.kel:2:37: 型エラー: 型が一致しません: Int32 と {}
  [1]
  $ cat > var0.kel <<'KEL'
  > type V = #C(Int32)
  > let f(v: V): Int32 = v match { case #C() => 0 }
  > KEL
  $ diktor --type-check var0.kel
  ! var0.kel:2:37: 型エラー: 型が一致しません: Int32 と {}
  [1]
  $ cat > varu.kel <<'KEL'
  > type U = #C | #D(Int32)
  > let f(u: U): Int32 = u match { case #C => 0 case #D(n) => n }
  > let g(u: U): Int32 = u match { case #C() => 1 case #D(n) => n }
  > echoln(show(f(#C)))
  > echoln(show(g(#C(()))))
  > KEL
  $ diktor varu.kel
  0
  1

操作節は、操作の引数の個数だけパターンを書く:

  $ cat > op.kel <<'KEL'
  > effect E = { op: (Int32) => Int32 }
  > let r = perform op(1) handle { case op() => resume(0) }
  > KEL
  $ diktor --type-check op.kel
  ! op.kel:2:37: 型エラー: 操作 op は 1 引数です(節には 0 個書かれています)
  [1]
  $ cat > opq.kel <<'KEL'
  > effect E = { op: (Int32) => Int32 }
  > let r = perform op(1) handle { case E.op => resume(0) }
  > KEL
  $ diktor --type-check opq.kel
  ! opq.kel:2:37: 型エラー: 操作 op は 1 引数です(節には 0 個書かれています)
  [1]

式では、引数を取るコンストラクタを名前だけで書けない(LangSpec §10.2):

  $ cat > exp.kel <<'KEL'
  > newtype T = C(Int32)
  > let v = C
  > KEL
  $ diktor --type-check exp.kel
  ! exp.kel:2:9: 型エラー: コンストラクタ C の引数が不足しています(式では全フィールド必須)
  [1]
