コンストラクタの修飾子の検査のテストである。
コンストラクタを Q.C と修飾して書けるのは、Q が、C を持つ newtype を宣言した module で、その位置から参照できるときだけである(§15.1)。
式にもパターンにも同じ規則を適用する。

宣言した module の名前での修飾は受理する。引数のないコンストラクタ、module の中からの自己修飾、module と同じ名前の型のコンストラクタも受理する:

  $ cat > cq1.kel <<'KEL'
  > module M {
  >   pub newtype T = A(Int32) | B
  >   pub let f(t: T): Int32 = t match { case M.A(n) => n case M.B => 0 }
  >   pub let g(): T = M.B
  > }
  > module Counter { pub newtype Counter = Counter(Int32) }
  > let c = Counter.Counter(3)
  > echoln(show(M.f(M.A(7))) + show(M.f(M.g())))
  > echoln(c match { case Counter.Counter(n) => show(n) })
  > echoln(M.B match { case M.A(_) => "a" case M.B => "b" })
  > KEL
  $ diktor cq1.kel; echo "exit: $?"
  70
  3
  b
  exit: 0

import した module の名前での修飾も受理する。import されるファイルの中の自己修飾も受理する:

  $ mkdir cq
  $ cat > cq/k.kel <<'KEL'
  > pub module M {
  >   pub newtype T = A(Int32) | B
  >   pub let mk(): T = M.A(5)
  >   pub let isb(t: T): Boolean = t match { case M.B => true case M.A(_) => false }
  > }
  > pub newtype Top = TA(Int32) | TB
  > pub module N { pub newtype U = UA(Int32) | UB }
  > KEL
  $ cat > cq/main.kel <<'KEL'
  > from "./k" import { M, N, Top }
  > let a = M.A(1)
  > let b = M.B
  > echoln(show(M.isb(b)) + show(M.isb(M.mk())))
  > echoln(a match { case M.A(n) => show(n) case M.B => "b" })
  > KEL
  $ (cd cq && diktor main.kel); echo "exit: $?"
  truefalse
  1
  exit: 0

拒否する形。式の側から。存在しない修飾子:

  $ cat > cq2.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let x = Zzz.A(1)
  > KEL
  $ diktor cq2.kel; echo "exit: $?"
  ! cq2.kel:2:9: 型エラー: 未知のコンストラクタ: Zzz.A(コンストラクタ A は Zzz の宣言ではありません)
  exit: 1

引数のないコンストラクタは、変数の参照と同じ経路で検査する:

  $ cat > cq3.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let x = Zzz.B
  > KEL
  $ diktor cq3.kel; echo "exit: $?"
  ! cq3.kel:2:9: 型エラー: 未知のコンストラクタ: Zzz.B(コンストラクタ B は Zzz の宣言ではありません)
  exit: 1

型の名前での修飾:

  $ cat > cq4.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let x = T.A(1)
  > KEL
  $ diktor cq4.kel; echo "exit: $?"
  ! cq4.kel:2:9: 型エラー: 未知のコンストラクタ: T.A(コンストラクタ A は T の宣言ではありません)
  exit: 1

トップレベルの型のコンストラクタは修飾できない:

  $ cat > cq5.kel <<'KEL'
  > newtype W = WA(Int32) | WB
  > let x = W.WA(1)
  > KEL
  $ diktor cq5.kel; echo "exit: $?"
  ! cq5.kel:2:9: 型エラー: 未知のコンストラクタ: W.WA(コンストラクタ WA は W の宣言ではありません)
  exit: 1

標準環境の型のコンストラクタも修飾できない。型クラスの名前とエフェクトの名前での修飾も拒否する:

  $ cat > cq6.kel <<'KEL'
  > let x = Option.Some(1)
  > KEL
  $ diktor cq6.kel; echo "exit: $?"
  ! cq6.kel:1:9: 型エラー: 未知のコンストラクタ: Option.Some(コンストラクタ Some は Option の宣言ではありません)
  exit: 1
  $ cat > cq7.kel <<'KEL'
  > let x = Option.None
  > KEL
  $ diktor cq7.kel; echo "exit: $?"
  ! cq7.kel:1:9: 型エラー: 未知のコンストラクタ: Option.None(コンストラクタ None は Option の宣言ではありません)
  exit: 1
  $ cat > cq8.kel <<'KEL'
  > let x = Show.Some(1)
  > KEL
  $ diktor cq8.kel; echo "exit: $?"
  ! cq8.kel:1:9: 型エラー: 未知のコンストラクタ: Show.Some(コンストラクタ Some は Show の宣言ではありません)
  exit: 1
  $ cat > cq9.kel <<'KEL'
  > let x = Console.Some(1)
  > KEL
  $ diktor cq9.kel; echo "exit: $?"
  ! cq9.kel:1:9: 型エラー: 未知のコンストラクタ: Console.Some(コンストラクタ Some は Console の宣言ではありません)
  exit: 1

別の module の名前での修飾:

  $ cat > cq10.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > module L { pub newtype V = VA(Int32) | VB }
  > let x = L.A(1)
  > KEL
  $ diktor cq10.kel; echo "exit: $?"
  ! cq10.kel:3:9: 型エラー: 未知のコンストラクタ: L.A(コンストラクタ A は L の宣言ではありません)
  exit: 1
  $ cat > cq11.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > module L { pub newtype V = VA(Int32) | VB }
  > let x = M.VB
  > KEL
  $ diktor cq11.kel; echo "exit: $?"
  ! cq11.kel:3:9: 型エラー: 未知のコンストラクタ: M.VB(コンストラクタ VB は M の宣言ではありません)
  exit: 1

成分が 3 つ以上の修飾は、module を入れ子にできないので、つねに拒否する:

  $ cat > cq12.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let x = M.M.A(1)
  > KEL
  $ diktor cq12.kel; echo "exit: $?"
  ! cq12.kel:2:9: 型エラー: 未知のコンストラクタ: M.M.A(コンストラクタ A は M.M の宣言ではありません)
  exit: 1

パターンの側:

  $ cat > cq13.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let f(t: M.T): Int32 = t match { case Zzz.A(n) => n case M.B => 0 }
  > KEL
  $ diktor cq13.kel; echo "exit: $?"
  ! cq13.kel:2:39: 型エラー: 未知のコンストラクタ: Zzz.A(コンストラクタ A は Zzz の宣言ではありません)
  exit: 1
  $ cat > cq14.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let f(t: M.T): Int32 = t match { case M.A(n) => n case T.B => 0 }
  > KEL
  $ diktor cq14.kel; echo "exit: $?"
  ! cq14.kel:2:56: 型エラー: 未知のコンストラクタ: T.B(コンストラクタ B は T の宣言ではありません)
  exit: 1
  $ cat > cq15.kel <<'KEL'
  > newtype W = WA(Int32) | WB
  > let f(t: W): Int32 = t match { case W.WA(n) => n case WB => 0 }
  > KEL
  $ diktor cq15.kel; echo "exit: $?"
  ! cq15.kel:2:37: 型エラー: 未知のコンストラクタ: W.WA(コンストラクタ WA は W の宣言ではありません)
  exit: 1
  $ cat > cq16.kel <<'KEL'
  > let f(t: Option[Int32]): Int32 = t match { case Option.Some(n) => n case None => 0 }
  > KEL
  $ diktor cq16.kel; echo "exit: $?"
  ! cq16.kel:1:49: 型エラー: 未知のコンストラクタ: Option.Some(コンストラクタ Some は Option の宣言ではありません)
  exit: 1
  $ cat > cq17.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let f(t: M.T): Int32 = t match { case M.M.A(n) => n case M.B => 0 }
  > KEL
  $ diktor cq17.kel; echo "exit: $?"
  ! cq17.kel:2:39: 型エラー: 未知のコンストラクタ: M.M.A(コンストラクタ A は M.M の宣言ではありません)
  exit: 1

パターンでも、型クラスの名前とエフェクトの名前での修飾を拒否する:

  $ cat > cq17b.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let f(t: M.T): Int32 = t match { case Show.A(n) => n case M.B => 0 }
  > KEL
  $ diktor cq17b.kel; echo "exit: $?"
  ! cq17b.kel:2:39: 型エラー: 未知のコンストラクタ: Show.A(コンストラクタ A は Show の宣言ではありません)
  exit: 1
  $ cat > cq17c.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let f(t: M.T): Int32 = t match { case M.A(n) => n case Console.B => 0 }
  > KEL
  $ diktor cq17c.kel; echo "exit: $?"
  ! cq17c.kel:2:56: 型エラー: 未知のコンストラクタ: Console.B(コンストラクタ B は Console の宣言ではありません)
  exit: 1

import した名前でも同じである。import した別の module、import したトップレベルの型の名前での修飾を拒否する:

  $ printf 'from "./k" import { M, N, Top }\nlet x = N.A(1)\n' > cq/b1.kel
  $ (cd cq && diktor b1.kel); echo "exit: $?"
  ! b1.kel:2:9: 型エラー: 未知のコンストラクタ: N.A(コンストラクタ A は N の宣言ではありません)
  exit: 1
  $ printf 'from "./k" import { M, N, Top }\nlet x = Top.TA(1)\n' > cq/b2.kel
  $ (cd cq && diktor b2.kel); echo "exit: $?"
  ! b2.kel:2:9: 型エラー: 未知のコンストラクタ: Top.TA(コンストラクタ TA は Top の宣言ではありません)
  exit: 1
  $ printf 'from "./k" import { M, N, Top }\nlet f(t: M.T): Int32 = t match { case N.A(n) => n case M.B => 0 }\n' > cq/b3.kel
  $ (cd cq && diktor b3.kel); echo "exit: $?"
  ! b3.kel:2:39: 型エラー: 未知のコンストラクタ: N.A(コンストラクタ A は N の宣言ではありません)
  exit: 1

可視性の検査が先である。非公開の型のコンストラクタに誤った修飾子を付けた式は、可視性の診断になる:

  $ cat > cq18.kel <<'KEL'
  > module M { newtype T = A(Int32) | B }
  > let x = Zzz.A(1)
  > KEL
  $ diktor cq18.kel; echo "exit: $?"
  ! cq18.kel:2:9: 型エラー: コンストラクタ A は module M の外からは参照できません(newtype M.T に pub を付けてください)
  exit: 1

どの型のコンストラクタでもない名前は、修飾子の成分をすべて表示する:

  $ cat > cq19.kel <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > let x = M.Qqq(1)
  > KEL
  $ diktor cq19.kel; echo "exit: $?"
  ! cq19.kel:2:9: 型エラー: 未知のコンストラクタ: M.Qqq
  exit: 1
  $ cat > cq20.kel <<'KEL'
  > let x = Zzz.Qqq
  > KEL
  $ diktor cq20.kel; echo "exit: $?"
  ! cq20.kel:1:9: 型エラー: 未知のコンストラクタ: Zzz.Qqq
  exit: 1

対話的な実行でも同じである:

  $ diktor --repl <<'KEL'
  > module M { pub newtype T = A(Int32) | B }
  > M.A(1)
  > M.B
  > Z.A(1)
  > T.B
  > let f(t: M.T) = t match { case M.A(n) => n case Q.B => 0 }
  > let g(t: M.T) = t match { case M.A(n) => n case M.B => 0 }
  > g(M.A(4))
  > KEL
  _ : M.T = A(1)
  _ : M.T = B
  ! <stdin>:4:1: 型エラー: 未知のコンストラクタ: Z.A(コンストラクタ A は Z の宣言ではありません)
  ! <stdin>:5:1: 型エラー: 未知のコンストラクタ: T.B(コンストラクタ B は T の宣言ではありません)
  ! <stdin>:6:49: 型エラー: 未知のコンストラクタ: Q.B(コンストラクタ B は Q の宣言ではありません)
  g : (M.T) => Int32 = <fn>
  _ : Int32 = 4
