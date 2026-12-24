操作節が必ず一致する節かどうかの判定と、値を持たない型(LangSpec §13.4、§11.2)。各操作には、
ガードがなく、どんな引数にも一致する節が 1 つ以上要る。節がこの条件を満たすかどうかは、引数の
並びを照合対象とし、その節だけを持つ match が網羅的かどうかで決める。パターンが 1 つだけの
位置では、受ける型が値を持たなければ網羅漏れを報告しないので、引数の並びが値を持たない操作では、
ガードのない節はパターンの形によらず条件を満たす。型に書いたラベルの順、引数の順でも変わらない。

値を持たない引数を取る操作は起こせないので、同じエフェクトに、引数が値を持つ操作 ask を宣言して
起こし、絞り込む節を持つハンドラが動くことを見る。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

ラベルの順。op の引数の型 {p: Void, b: Boolean} は、p が値を持たないので値を持たない。
節 {p = MkVoid(_), b = true} は b = false を受けないが、条件を満たす。first は p を先に、
last は b を先に型に書く。どちらも受理し、同じ値を出力する:

  $ cat > first.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor first.kel
  30
  $ cat > last.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor last.kel
  30

op が Never を返し、ハンドラが return 節を持つ形。操作節の本体の型は handle 式の型で、
ラベルの順によらず受理する:

  $ cat > never_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Never, ask: (Int32) => Int32 }
  > let g(k: () => Int32 @ E): Int32 = k() handle {
  >   case return(v) => v + 1
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10) + 100
  > }
  > echoln(show(g(fn() => perform E.ask(1) + perform E.ask(2))))
  > KEL
  $ diktor never_pb.kel
  231
  $ cat > never_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Never, ask: (Int32) => Int32 }
  > let g(k: () => Int32 @ E): Int32 = k() handle {
  >   case return(v) => v + 1
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10) + 100
  > }
  > echoln(show(g(fn() => perform E.ask(1) + perform E.ask(2))))
  > KEL
  $ diktor never_bp.kel
  231

値を持たないフィールドを _ で受ける節と、コンストラクタが 2 個あってどちらも値を持たない型
Empty の片方だけを書いた節。どちらの引数の型も値を持たないので、受理する:

  $ cat > wild_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = _, b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor wild_pb.kel
  30
  $ cat > wild_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = _, b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor wild_bp.kel
  30
  $ cat > two.kel <<'KEL'
  > newtype Empty = Left(Never) | Right(Never)
  > effect E = { op: (Empty) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(Left(_)) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor two.kel
  30

引数が 2 個の操作。値を持つかどうかは、引数の並びの全体で決める。値を持たない引数が前でも
後ろでも、それをコンストラクタで受けても _ で受けても、受理する。引数が 1 個のタプルでも同じ:

  $ cat > args_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (Void, Boolean) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(MkVoid(_), true) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor args_pb.kel
  30
  $ cat > args_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (Boolean, Void) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(true, MkVoid(_)) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor args_bp.kel
  30
  $ cat > argswild_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (Void, Boolean) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(_, true) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor argswild_pb.kel
  30
  $ cat > argswild_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (Boolean, Void) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(true, _) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor argswild_bp.kel
  30
  $ cat > tuple_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ((Void, Boolean)) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op((MkVoid(_), true)) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor tuple_pb.kel
  30
  $ cat > tuple_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ((Boolean, Void)) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op((true, MkVoid(_))) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor tuple_bp.kel
  30

入れ子のレコードの中の値を持たないフィールド、リテラルで絞り込むフィールドの後ろにある値を
持たないフィールド、ケースが 1 個でペイロードが値を持たない構造的ヴァリアント。どれも受理する:

  $ cat > nest_qc.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: {q: Void, c: Boolean}, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = {q = MkVoid(_), c = true}, b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor nest_qc.kel
  30
  $ cat > nest_cq.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: {c: Boolean, q: Void}, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = {q = MkVoid(_), c = true}, b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor nest_cq.kel
  30
  $ cat > lit_zpb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({z: Int32, p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({z = 0, p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor lit_zpb.kel
  30
  $ cat > lit_pzb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, z: Int32, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({z = 0, p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor lit_pzb.kel
  30
  $ cat > variant_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: #A(Void)}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({b = true, p = #A(_)}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor variant_bp.kel
  30
  $ cat > variant_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: #A(Void), b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({b = true, p = #A(_)}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor variant_pb.kel
  30

拒否のままの形。valued の引数の型 #A(Void) | #B は、#B があるので値を持つ。rec の R は
再帰するデータ型で、値を持つものとして扱う(LangSpec §11.2)。guard は、引数の型が値を
持たなくても、節がガード付きの 1 つだけである:

  $ cat > valued.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (#A(Void) | #B) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(#A(MkVoid(_))) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor valued.kel
  ! valued.kel:3:18: 型エラー: 操作 op には、ガードがなく、どんな引数にも一致する節がありません(どの節にも一致しなかった操作を外側のハンドラへ回す規則はありません)。ガードのない case op(_) を最後に置いてください
  [1]
  $ cat > rec.kel <<'KEL'
  > newtype R = MkR(R)
  > effect E = { op: ({b: Boolean, p: R}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({b = true, p = MkR(_)}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor rec.kel
  ! rec.kel:3:18: 型エラー: 操作 op には、ガードがなく、どんな引数にも一致する節がありません(どの節にも一致しなかった操作を外側のハンドラへ回す規則はありません)。ガードのない case op(_) を最後に置いてください
  [1]
  $ cat > guard.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (Void) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op(_) if true => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor guard.kel
  ! guard.kel:3:18: 型エラー: 操作 op には、ガードがなく、どんな引数にも一致する節がありません(どの節にも一致しなかった操作を外側のハンドラへ回す規則はありません)。ガードのない case op(_) を最後に置いてください
  [1]

到達できない操作節の警告。引数の並びが値を持たない操作では、ガードのない最初の節が必ず一致する
節なので、同じ操作のそれより後ろの節を警告する。警告の数は、型に書いたラベルの順によらない。
w は絞り込む節と case E.op(_) の 2 節、w3 は絞り込む節 2 つと case E.op(_) の 3 節、full は
b = true と b = false の 2 節である。gfirst は、ガード付きの節を先頭に置く。ガード付きの節は
必ず一致する節に数えないので、警告は 3 つ目の節の 1 件である:

  $ cat > w_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op(_) => 2
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor w_pb.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30
  $ cat > w_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op(_) => 2
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor w_bp.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30
  $ cat > w3_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op({p = MkVoid(_), b = false}) => 1
  >   case E.op(_) => 2
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor w3_pb.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30
  $ cat > w3_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op({p = MkVoid(_), b = false}) => 1
  >   case E.op(_) => 2
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor w3_bp.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30
  $ cat > full_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op({p = MkVoid(_), b = false}) => 1
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor full_pb.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30
  $ cat > full_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op({p = MkVoid(_), b = false}) => 1
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor full_bp.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30
  $ cat > gfirst.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({b: Boolean, p: Void}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = (perform E.ask(1) + perform E.ask(2)) handle {
  >   case E.op({b = x}) if x => 3
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.op(_) => 2
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor gfirst.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  30

--strict-exhaustive では、警告があるので実行しない。終了コードも、ラベルの順によらない:

  $ diktor --strict-exhaustive w_pb.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]
  $ diktor --strict-exhaustive w_bp.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]
  $ diktor --strict-exhaustive w3_pb.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]
  $ diktor --strict-exhaustive w3_bp.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]
  $ diktor --strict-exhaustive full_pb.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]
  $ diktor --strict-exhaustive full_bp.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]
  $ diktor --strict-exhaustive gfirst.kel
  ⚠ 操作 op の節は到達できません(前の節が既に何も漏らしません)
  [1]

return 節のパターンは、パターンが 1 つだけの位置である。受ける型が値を持たなければ、
ラベルの順によらず、警告なしで受理する:

  $ cat > ret_pb.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: () => Unit }
  > let h(r: () => {p: Void, b: Boolean} @ E): Unit = r() handle {
  >   case E.op() => resume(())
  >   case return({p = MkVoid(_), b = true}) => ()
  > }
  > echoln("ok")
  > KEL
  $ diktor --strict-exhaustive ret_pb.kel
  ok
  $ cat > ret_bp.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: () => Unit }
  > let h(r: () => {b: Boolean, p: Void} @ E): Unit = r() handle {
  >   case E.op() => resume(())
  >   case return({p = MkVoid(_), b = true}) => ()
  > }
  > echoln("ok")
  > KEL
  $ diktor --strict-exhaustive ret_bp.kel
  ok

型を調べる量が処理系の上限を超える型は、値を持つものとして扱う(LangSpec §11.2)。そのような
型を引数に含む操作では、処理系がその型をどちらに扱うかで判定が変わる(LangSpec §13.4)。
Big は上限を超える型、p は値を持たないフィールドである。型を調べるのはフィールドを書いた順で、
値を持たないフィールドを見つけたらそこでやめる。b, p, big の順では、big を調べる前に p で
値を持たないと分かるので、受理する。b, big, p の順では、big で上限を超えて値を持つものとして
扱い、節は b = false を受けないので、拒否する。big, p, b の順では、節のパターンだけから
漏れる引数がないと分かるので、受理する:

  $ cat > big.py <<'PY'
  > import sys
  > n, m = 14, 40
  > ps = ', '.join(f'A{i}' for i in range(n))
  > rest = ', '.join(f'A{i}' for i in range(1, n))
  > print(f'newtype D0[{ps}] = MkD0(Int32)')
  > for k in range(1, n + 1): print(f'newtype D{k}[{ps}] = MkD{k}(D{k-1}[{rest}, Never], D{k-1}[{rest}, Int32])')
  > print('newtype Q0[A] = MkQ0(Int32)')
  > for k in range(1, m + 1): print(f'newtype Q{k}[A] = MkQ{k}(Q{k-1}[(A, A)])')
  > i = ', '.join(['Int32'] * n)
  > print('newtype Void = MkVoid(Never)')
  > print(f'newtype Big = MkBig(D{n}[{i}], Q{m}[Int32])')
  > ty = {'b': 'Boolean', 'p': 'Void', 'big': 'Big'}
  > print('effect E = { op: ({' + ', '.join(f'{l}: {ty[l]}' for l in sys.argv[1:]) + '}) => Unit }')
  > print('let h(): Unit = () handle { case E.op({p = MkVoid(_), b = true}) => () }')
  > PY
  $ python3 big.py b p big > big_b_p_big.kel
  $ timeout 20 diktor --type-check big_b_p_big.kel
  h : () => {}
  $ python3 big.py b big p > big_b_big_p.kel
  $ timeout 20 diktor --type-check big_b_big_p.kel
  ! big_b_big_p.kel:60:17: 型エラー: 操作 op には、ガードがなく、どんな引数にも一致する節がありません(どの節にも一致しなかった操作を外側のハンドラへ回す規則はありません)。ガードのない case op(_) を最後に置いてください
  [1]
  $ python3 big.py big p b > big_big_p_b.kel
  $ timeout 20 diktor --type-check big_big_p_b.kel
  h : () => {}

節が 2 つ以上の通常の match の警告は、上限を超えない型でも、型に書いたフィールドの順で
変わることがある(LangSpec §18)。{p = MkVoid(_), b = true} を 2 回書くと、p が先の型では
到達不能の警告が 2 件、b が先の型では、それに網羅漏れの警告が加わる。どちらも受理する:

  $ cat > dup.py <<'PY'
  > import sys
  > ty = {'b': 'Boolean', 'p': 'Void'}
  > print('newtype Void = MkVoid(Never)')
  > print('let f(x: {' + ', '.join(f'{l}: {ty[l]}' for l in sys.argv[1:]) + '}): Int32 = x match {')
  > print('  case {p = MkVoid(_), b = true} => 1')
  > print('  case {p = MkVoid(_), b = true} => 2')
  > print('}')
  > PY
  $ python3 dup.py p b > dup_p_b.kel
  $ diktor --type-check dup_p_b.kel
  f : ({p: Void, b: Boolean}) => Int32
  ⚠ 第 1 節は到達不能です(冗長)
  ⚠ 第 2 節は到達不能です(冗長)
  $ python3 dup.py b p > dup_b_p.kel
  $ diktor --type-check dup_b_p.kel
  f : ({b: Boolean, p: Void}) => Int32
  ⚠ match が非網羅的です。たとえば {b = false, p = MkVoid(_)} が漏れています
  ⚠ 第 1 節は到達不能です(冗長)
  ⚠ 第 2 節は到達不能です(冗長)
