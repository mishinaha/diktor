構造的ヴァリアントの行を閉じる規則の検査である(LangSpec §11.2)。
ある位置の行を閉じるのは、その位置に残るケースを受け取るガードなしの節が 1 つもないときだけである。
ほかの位置に書いたパターンと、フィールドの順序は、判定に影響しない(§18.3)。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"
  $ chk() { diktor --type-check "$1.kel"; echo "exit: $?"; }

型に書いたフィールドの順序を入れ替えても、受理と型と警告は同じである:

  $ cat > lab1.kel <<'KEL'
  > let g[R](p: {x: #A | R, y: Boolean}): Int32 = p match { case {y = true, x = #A} => 1 case {y = false, x = _} => 2 }
  > echoln(show(g({x = #Z, y = false})))
  > KEL
  $ chk lab1
  g : ({x: #A | R1, y: Boolean}) => Int32
  ⚠ match が非網羅的です。たとえば {x = _, y = true} が漏れています
  _ : {}
  exit: 0
  $ cat > lab2.kel <<'KEL'
  > let g[R](p: {y: Boolean, x: #A | R}): Int32 = p match { case {y = true, x = #A} => 1 case {y = false, x = _} => 2 }
  > echoln(show(g({x = #Z, y = false})))
  > KEL
  $ chk lab2
  g : ({y: Boolean, x: #A | R1}) => Int32
  ⚠ match が非網羅的です。たとえば {y = true, x = _} が漏れています
  _ : {}
  exit: 0
  $ diktor lab1.kel 2> /dev/null; diktor lab2.kel 2> /dev/null
  2
  2

注釈のないときは、パターンに書いたフィールドの順序を入れ替えても、どちらの行も同じに決まる:

  $ cat > inf1.kel <<'KEL'
  > let g(p) = p match { case {x = #A, y = true} => 1 case {x = _, y = false} => 2 }
  > KEL
  $ chk inf1
  g : ({x: #A | R1, y: Boolean extends R2}) => Int32
  ⚠ match が非網羅的です。たとえば {x = _, y = true} が漏れています
  exit: 0
  $ cat > inf2.kel <<'KEL'
  > let g(p) = p match { case {y = true, x = #A} => 1 case {y = false, x = _} => 2 }
  > KEL
  $ chk inf2
  g : ({y: Boolean, x: #A | R1 extends R2}) => Int32
  ⚠ match が非網羅的です。たとえば {y = true, x = _} が漏れています
  exit: 0

組でも、要素の位置によらない。2 つの位置のどちらにも残りを受け取る節があれば、どちらも閉じない:

  $ cat > tup1.kel <<'KEL'
  > let g[R](p: (Boolean, #A | R)): Int32 = p match { case (true, #A) => 1 case (false, _) => 2 }
  > let h[R](p: (#A | R, Boolean)): Int32 = p match { case (#A, true) => 1 case (_, false) => 2 }
  > let k[R, S](p: (#A | R, #B | S)): Int32 = p match { case (#A, _) => 1 case (_, #B) => 2 }
  > KEL
  $ chk tup1
  g : ((Boolean, #A | R1)) => Int32
  ⚠ match が非網羅的です。たとえば (true, _) が漏れています
  h : ((#A | R1, Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (_, true) が漏れています
  k : ((#A | R1, #B | R2)) => Int32
  ⚠ match が非網羅的です。たとえば (_, _) が漏れています
  exit: 0

その位置を囲む位置を `_` で受け取る節も、残りを受け取る(some2)。
コンストラクタの違う節(None)と、ガード付きの節は、判定に使わない(some1、guard):

  $ cat > some1.kel <<'KEL'
  > let f(o) = o match { case Some(#A) => 1 case None => 2 }
  > KEL
  $ chk some1
  f : (Option[#A]) => Int32
  exit: 0
  $ cat > some2.kel <<'KEL'
  > let f(o) = o match { case Some(#A) => 1 case _ => 2 }
  > KEL
  $ chk some2
  f : (Option[#A | R1]) => Int32
  exit: 0
  $ cat > guard.kel <<'KEL'
  > let f(b: Boolean, x) = (b, x) match { case (true, #A) => 1 case (false, #B) => 2 case (_, y) if b => 3 }
  > KEL
  $ chk guard
  f : (Boolean, #A | #B) => Int32
  ⚠ match が非網羅的です。たとえば (true, #B(_)) が漏れています
  exit: 0

パターンに書いていないフィールドは、`_` で受け取るものとして扱う:

  $ cat > omit.kel <<'KEL'
  > let f(p) = p match { case {y = true, x = #A, ...r} => 1 case {y = false, ...r} => 2 }
  > KEL
  $ chk omit
  f : ({y: Boolean, x: #A | R1 extends R2}) => Int32
  ⚠ match が非網羅的です。たとえば {y = true, x = _} が漏れています
  exit: 0

どの節も残りを受け取らなければ閉じる。明示した行変数は閉じられないので、型エラーになる:

  $ cat > close1.kel <<'KEL'
  > let f(p) = p match { case {y = true, x = #A} => 1 case {y = false, x = #B} => 2 }
  > KEL
  $ chk close1
  f : ({y: Boolean, x: #A | #B extends R1}) => Int32
  ⚠ match が非網羅的です。たとえば {y = true, x = #B(_)} が漏れています
  exit: 0
  $ cat > close2.kel <<'KEL'
  > let f[R](p: {x: #A | R, y: Boolean}): Int32 = p match { case {y = true, x = #A} => 1 case {y = false, x = #A} => 2 }
  > KEL
  $ chk close2
  ! close2.kel:1:5: 型エラー: 行 ς1 は注釈で固定された行変数なので、空の行と一致させられません
  exit: 1

行が開いたままなら、挙げていないケースを網羅漏れとして報告する。
来ないと分かっているときは、型に書けば報告しない(ann2)。
閉じた行を要求する構造的な `==` にも、型を書く(eq2):

  $ cat > ann1.kel <<'KEL'
  > let f(b, x) = (b, x) match { case (true, #A) => 1 case (true, #B) => 2 case (false, _) => 3 }
  > KEL
  $ chk ann1
  f : (Boolean, #A | #B | R1) => Int32
  ⚠ match が非網羅的です。たとえば (true, _) が漏れています
  exit: 0
  $ cat > ann2.kel <<'KEL'
  > let f(b, x: #A | #B) = (b, x) match { case (true, #A) => 1 case (true, #B) => 2 case (false, _) => 3 }
  > KEL
  $ chk ann2
  f : (Boolean, #A | #B) => Int32
  exit: 0
  $ cat > eq1.kel <<'KEL'
  > let g(p) = { let n = p match { case (true, #A) => 1 case (false, _) => 2 }; p }
  > echoln(show(g((true, #A)) == g((false, #A))))
  > KEL
  $ chk eq1
  g : ((Boolean, #A | R1)) => (Boolean, #A | R1)
  ⚠ match が非網羅的です。たとえば (true, _) が漏れています
  ! eq1.kel:2:13: 型エラー: 行変数を含む型 #A | _R1 に Eq の構造的導出は適用できません(行が閉じていません)
  exit: 1
  $ cat > eq2.kel <<'KEL'
  > let g(p: (Boolean, #A)) = { let n = p match { case (true, #A) => 1 case (false, _) => 2 }; p }
  > echoln(show(g((true, #A)) == g((false, #A))))
  > KEL
  $ chk eq2
  g : ((Boolean, #A)) => (Boolean, #A)
  _ : {}
  exit: 0

コンストラクタパターンで省略したフィールドも、`_` で受け取るものとして扱う:

  $ cat > named.kel <<'KEL'
  > newtype P[A] = MkP(x: A, y: Boolean)
  > let f(p) = p match { case MkP(x = #A, y = true) => 1 case MkP(y = false) => 2 }
  > KEL
  $ chk named
  f : (P[#A | R1]) => Int32
  ⚠ match が非網羅的です。たとえば MkP(_, true) が漏れています
  exit: 0

同じ行が 2 つの位置に現れるときは、1 つの位置で閉じる条件が成り立てば閉じる。
組の 2 番目の位置と、リストの先頭の要素の位置には `_` の節があるが、同じ行なので閉じる:

  $ cat > share.kel <<'KEL'
  > let f(x) = (x, x) match { case (#A, _) => 1 case (#B, _) => 2 }
  > let g(l) = l match { case Nil => 0 case Cons(#A, Nil) => 1 case Cons(_, Cons(#B, _)) => 2 }
  > KEL
  $ chk share
  f : (#A | #B) => Int32
  g : (List[#A | #B]) => Int32
  ⚠ match が非網羅的です。たとえば Cons(#B(_), Nil) が漏れています
  exit: 0
