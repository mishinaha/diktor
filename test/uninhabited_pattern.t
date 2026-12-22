値を持たない型を受けるパターン(LangSpec §11.2)。関数の引数、無名関数の引数、let のパターン
束縛、return 節、節が 1 つの match のように、パターンが 1 つだけの位置では、受ける型が
値を持たなければ、網羅漏れも、一致する値がないことも報告しない。その位置には値が来ないので、
照合が失敗することもない。値を持つかどうかは型だけで決め、パターンの形は調べない。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

関数と無名関数の引数。pv は右辺を省いた newtype の Empt を変数で、pr は {x: Empt} を
レコードで、pt は (Int32, Never) をタプルで、pc は Absurd をコンストラクタで、pnest は
{x: Absurd} を入れ子のパターンで、pvar は #V(Never) をヴァリアントで受ける。lc は無名関数の
引数で Absurd をコンストラクタで受ける。--strict-exhaustive でも、どれにも警告は出ない:

  $ cat > params.kel <<'KEL'
  > newtype Empt
  > newtype Absurd = MkA(Empt)
  > let pv(n: Empt) = 1
  > let pr({x}: {x: Empt}) = 2
  > let pt((a, b): (Int32, Never)) = 3
  > let pc(MkA(n)) = 4
  > let pnest({x = MkA(n)}: {x: Absurd}) = 5
  > let pvar(#V(n): #V(Never)) = 6
  > let lc = fn(MkA(n)) => 7
  > KEL
  $ diktor --strict-exhaustive --type-check --no-prelude params.kel
  pv : (Empt) => Int32
  pr : ({x: Empt}) => Int32
  pt : ((Int32, Never)) => Int32
  pc : (Absurd) => Int32
  pnest : ({x: Absurd}) => Int32
  pvar : (#V(Never)) => Int32
  lc : (Absurd) => Int32

let のパターン束縛(bt はタプル、bc はコンストラクタ)、節が 1 つの match(mv は Never を
変数で、mc は Absurd をコンストラクタで受ける)、return 節(rc は Absurd をコンストラクタで
受ける)にも、警告は出ない:

  $ cat > single.kel <<'KEL'
  > newtype Empt
  > newtype Absurd = MkA(Empt)
  > effect Fail = { throw: (String) => Never }
  > effect Nop = { nop: () => Int32 }
  > let bt(): Int32 @ Fail = { let (a, b): (Int32, Never) = (1, perform throw("y")); a }
  > let bc(): Int32 @ Fail = { let MkA(n) = perform throw("z"); 2 }
  > let mv(n: Never): Int32 = n match { case m => 1 }
  > let mc(a: Absurd): Int32 = a match { case MkA(_) => 2 }
  > let rc(t: () => Absurd @ Nop): Int32 = t() handle { case nop() => resume(1)  case return(MkA(n)) => 3 }
  > KEL
  $ diktor --strict-exhaustive --type-check --no-prelude single.kel
  bt : () => Int32 @ {Fail}
  bc : () => Int32 @ {Fail}
  mv : (Never) => Int32
  mc : (Absurd) => Int32
  rc : (() => Absurd @ {Nop}) => Int32

値を持たないデータ型 Absurd の引数を、引数のコンストラクタパターン(elimA)と、節が 1 つの match
(elimB)で分解し、中の Empt を節のない match で受ける。警告が出ないので、--strict-exhaustive でも実行して 42 を出力する:

  $ cat > elim.kel <<'KEL'
  > newtype Empt
  > newtype Absurd = MkA(Empt)
  > let elimA[A](MkA(n)): A = n match {}
  > let elimB[A](a: Absurd): A = a match { case MkA(n) => n match {} }
  > let pick(r: #Ok(Int32) | #Err(Absurd)): Int32 = r match {
  >   case #Ok(n) => n
  >   case #Err(a) => elimA(a)
  > }
  > echo(show(pick(#Ok(41)) + 1))
  > KEL
  $ diktor --strict-exhaustive elim.kel
  42

警告が残る形。k1 の Opt2[Empt] には Nn の値があるので、Sm(x) には Nn の漏れと、一致する
値がないことを警告する。k2 は Never に節を 2 つ書いた match で、どちらの節も到達不能と
報告する。k3 はペイロードが Never の #Err(e) の節で、到達不能と報告する。k4 は
コンストラクタを持つが値を持たない型 Absurd への節のない match {} で、網羅漏れを警告する:

  $ cat > keep.kel <<'KEL'
  > newtype Empt
  > newtype Absurd = MkA(Empt)
  > newtype Opt2[A] = Sm(A) | Nn
  > let k1(Sm(x): Opt2[Empt]) = 1
  > let k2(n: Never): Int32 = n match { case a => 1  case b => 2 }
  > let k3(o: #Ok(Int32) | #Err(Never)): Int32 = o match { case #Ok(n) => n  case #Err(e) => 0 }
  > let k4[A](a: Absurd): A = a match {}
  > KEL
  $ diktor --type-check --no-prelude keep.kel
  k1 : (Opt2[Empt]) => Int32
  ⚠ match が非網羅的です。たとえば Nn が漏れています
  ⚠ このパターンには一致する値がありません
  k2 : (Never) => Int32
  ⚠ 第 1 節は到達不能です(冗長)
  ⚠ 第 2 節は到達不能です(冗長)
  k3 : (#Ok(Int32) | #Err(Never)) => Int32
  ⚠ 第 2 節は到達不能です(冗長)
  k4 : (Absurd) => A
  ⚠ match が非網羅的です。たとえば MkA(_) が漏れています

再帰するデータ型。処理系は、はじめはどの型も値を持つと仮定し、型引数が値を持つかどうかで分けた型ごとに、
答えが変わらなくなるまで調べる。r1 の M[Never] は、S の引数 M[Int32] が Z(0) という値を持つので値を持つ。
Z(x) には S(_) の漏れと、一致する値がないことを警告する。r2 の L = C(L) | D(L) は値を作れない型だが、
L だけをたどっても仮定は変わらないので、値を持つとみなし、C(x) に D(_) の漏れを警告する。
r3 は M の S の引数 M[Int32] を M2[Empt] に替えた M2 で、Empt は値を持たないので、M2[Empt] は M2[Never] と
同じ型として調べる。M2[Never] は値を作れないが、仮定は変わらないので、Z2(x) には r1 と同じ 2 つの警告が出る:

  $ cat > rec.kel <<'KEL'
  > newtype M[A] = Z(A) | S(M[Int32])
  > newtype L = C(L) | D(L)
  > let r1(Z(x): M[Never]) = 1
  > let r2(C(x)) = 2
  > newtype Empt
  > newtype M2[A] = Z2(A) | S2(M2[Empt])
  > let r3(Z2(x): M2[Never]) = 3
  > KEL
  $ diktor --type-check --no-prelude rec.kel
  r1 : (M[Never]) => Int32
  ⚠ match が非網羅的です。たとえば S(_) が漏れています
  ⚠ このパターンには一致する値がありません
  r2 : (L) => Int32
  ⚠ match が非網羅的です。たとえば D(_) が漏れています
  r3 : (M2[Never]) => Int32
  ⚠ match が非網羅的です。たとえば S2(_) が漏れています
  ⚠ このパターンには一致する値がありません

W[A] = Wr(A, Boolean) の A に置く型によって、値を持つとみなすかどうかが分かれる。a1 の関数型、
a2 の組み込みの不透明な型 Array[Never]、a3 の型パラメータ、a4 の String、a6 の開いた行の
ヴァリアントは値を持つとみなすので、W も値を持ち、Wr(x, true) に Wr(_, false) の漏れを
警告する。a5 の Never と a7 の閉じた行の #A(Never) は値を持たないので、W も値を持たず、
警告しない:

  $ cat > valued.kel <<'KEL'
  > newtype W[A] = Wr(A, Boolean)
  > let a1(Wr(x, true): W[(Int32) => Never]) = 1
  > let a2(Wr(x, true): W[Array[Never]]) = 2
  > let a3[B](Wr(x, true): W[B]) = 3
  > let a4(Wr(x, true): W[String]) = 4
  > let a5(Wr(x, true): W[Never]) = 5
  > let a6[R](Wr(x, true): W[#A(Never) | R]) = 6
  > let a7(Wr(x, true): W[#A(Never)]) = 7
  > KEL
  $ diktor --type-check valued.kel
  a1 : (W[(Int32) => Never @ {}]) => Int32
  ⚠ match が非網羅的です。たとえば Wr(_, false) が漏れています
  a2 : (W[Array[Never]]) => Int32
  ⚠ match が非網羅的です。たとえば Wr(_, false) が漏れています
  a3 : (W[A]) => Int32
  ⚠ match が非網羅的です。たとえば Wr(_, false) が漏れています
  a4 : (W[String]) => Int32
  ⚠ match が非網羅的です。たとえば Wr(_, false) が漏れています
  a5 : (W[Never]) => Int32
  a6 : (W[#A(Never) | R1]) => Int32
  ⚠ match が非網羅的です。たとえば Wr(_, false) が漏れています
  a7 : (W[#A(Never)]) => Int32

値を持つかどうかを調べ終えたデータ型は、1 回の判定の中で結果を記録し、たどり直さない。deep.kel の
T0 から T31 は、2 つのコンストラクタがどちらも次の番号の型を引数に持ち、T32 は値を持たない型
だけを引数に持つ。たどり直すと 2 の 32 乗に比例する時間がかかる形だが、型検査は終了し、警告は出ない:

  $ { echo 'newtype Empt'
  >   for i in $(seq 0 31); do echo "newtype T$i = A$i(T$((i+1))) | B$i(T$((i+1)))"; done
  >   echo 'newtype T32 = A32(Empt) | B32(Empt)'
  >   echo 'let f(A0(x)) = 1'; } > deep.kel
  $ diktor --type-check --no-prelude deep.kel
  f : (T0) => Int32

データ型の型引数は、値を持つかどうかだけを区別して調べるので、入れ子の順序や深さによらずに判定できる。
Box[Box[Never]] と、値を持たない要素を必ず 1 個持つ NE[NE[Never]] は値を持たない。
Alt のコンストラクタ Bad は値を持たないので、フィールドの順序によらず、#Good だけの match は網羅的である:

  $ cat > nested.kel <<'KEL'
  > newtype Box[A] = MkBox(A)
  > let b1(MkBox(MkBox(_)): Box[Box[Never]]) = 1
  > let b2({x = MkBox(MkBox(_)), y = true}: {x: Box[Box[Never]], y: Boolean}) = 2
  > newtype NE[A] = One(A) | More(A, NE[A])
  > let n1({x = One(_)}: {x: NE[NE[Never]]}) = 1
  > newtype W = MkW(Box[Never])
  > newtype Alt = Bad(Box[W]) | Good
  > let w1(p: {a: Alt, w: W}) = p match { case {a = Good} => 0 }
  > let w2(p: {w: W, a: Alt}) = p match { case {a = Good} => 0 }
  > newtype V[R: VariantRow] = MkV(#A(Never) | R)
  > let v1(p: {v: V[{}], y: #L | #M}) = p match { case {y = #M} => 0 }
  > let ok(p: {v: Box[Box[Int32]], y: #L | #M}) = p match { case {y = #M} => 0 }
  > KEL
  $ diktor --type-check nested.kel
  b1 : (Box[Box[Never]]) => Int32
  b2 : ({x: Box[Box[Never]], y: Boolean}) => Int32
  n1 : ({x: NE[NE[Never]]}) => Int32
  w1 : ({a: Alt, w: W}) => Int32
  w2 : ({w: W, a: Alt}) => Int32
  v1 : ({v: V[{}], y: #L | #M}) => Int32
  ok : ({v: Box[Box[Int32]], y: #L | #M}) => Int32
  ⚠ match が非網羅的です。たとえば {v = MkBox(_), y = #L(_)} が漏れています

再帰のたびに行が伸びる型でも、判定は終わる。同じラベルの重なりは、値の有無を決める部分だけを残す。
End を持つ N は値を持ち、ほかは値を持つことがないが、再帰する型は値を持つとみなしてよい(LangSpec §11.2):

  $ cat > growrow.kel <<'KEL'
  > newtype N1[E: EffectRow] = MkN1(N1[{Print extends E}], () => {} @ E) | End
  > let f1(x: N1[{}]) = x match { case End => 1 }
  > newtype N3[E: EffectRow] = MkN3(N3[{Print extends E}], () => {} @ E)
  > let f3(MkN3(_, y): N3[{}]) = 1
  > newtype N7[E: EffectRow] = MkN7(M7[{Print extends E}], () => {} @ E)
  > newtype M7[E: EffectRow] = MkM7(N7[E], () => {} @ E)
  > let f7(MkN7(_, _): N7[{}]) = 1
  > KEL
  $ timeout 20 diktor --type-check growrow.kel
  f1 : (N1[{}]) => Int32
  ⚠ match が非網羅的です。たとえば MkN1(_, _) が漏れています
  f3 : (N3[{}]) => Int32
  f7 : (N7[{}]) => Int32

調べる型の種類は、型引数の個数やラベルの個数の指数になりうる。1 回の判定で調べる型が多すぎれば、
同じ名前の型に戻ったら値を持つとみなす粗い規則で判定し直すので、判定は短い時間で終わる。
rowkeys.kel は 20 個のエフェクトの部分集合がすべて別の型になる形、rotate.kel は 23 個の引数を
長さ 3、5、7、8 の組ごとに回す形で、どちらも timeout にかからない:

  $ python3 - > rowkeys.kel <<'PY'
  > n = 20
  > for i in range(n): print(f'effect E{i} = {{ o{i}: () => Int32 }}')
  > print('newtype N[E: EffectRow] = MkN(' + ', '.join(f'N[{{E{i} extends E}}]' for i in range(n)) + ', () => {} @ E)')
  > print('let f(MkN(' + ', '.join(['_'] * (n + 1)) + '): N[{}]) = 1')
  > PY
  $ timeout 20 diktor --type-check rowkeys.kel
  f : (N[{}]) => Int32
  $ python3 - > rotate.kel <<'PY'
  > ls = [3, 5, 7, 8]
  > g = [[f'A{i}_{j}' for j in range(l)] for i, l in enumerate(ls)]
  > flat = lambda x: ', '.join(a for r in x for a in r)
  > up, dn = flat([r[1:] + r[:1] for r in g]), flat([r[-1:] + r[:-1] for r in g])
  > heads = ' | '.join(f'#C{i}({r[0]})' for i, r in enumerate(g))
  > args = ', '.join('Never' if j == 0 else 'Int32' for l in ls for j in range(l))
  > print(f'newtype N[{flat(g)}] = V(N[{up}], Never) | K(N[{dn}], ({heads}))')
  > for k in range(3): print(f'let f{k}(K(_, _): N[{args}]) = 1')
  > PY
  $ timeout 20 diktor --type-check rotate.kel > rotate.out; echo "exit: $?"; grep -c '⚠' rotate.out
  exit: 0
  0
  [1]

粗い規則が値を持つと誤るのは、同じ名前に戻る型と、粗い規則の上限(下の double.kel)を超える型だけである。
D14 は値を持ち、Emp は値を持たないので、この大きさでは、W1 と W2 は粗い規則で判定し直しても値を持たない。
C を 31,000 段つないだ形でも同じである:

  $ python3 - > many.kel <<'PY'
  > n = 14
  > ps = ', '.join(f'A{i}' for i in range(n))
  > rest = ', '.join(f'A{i}' for i in range(1, n))
  > print('newtype Emp = MkEmp(Never)')
  > print(f'newtype D0[{ps}] = MkD0(Int32)')
  > for k in range(1, n + 1): print(f'newtype D{k}[{ps}] = MkD{k}(D{k-1}[{rest}, Never], D{k-1}[{rest}, Int32])')
  > i = ', '.join(['Int32'] * n)
  > print(f'newtype W1 = MkW1(Emp, D{n}[{i}], Boolean)')
  > print(f'newtype W2 = MkW2(D{n}[{i}], Emp, Boolean)')
  > print('let g1(MkW1(_, _, true)) = 0')
  > print('let g2(MkW2(_, _, true)) = 0')
  > PY
  $ timeout 20 diktor --type-check many.kel
  g1 : (W1) => Int32
  g2 : (W2) => Int32
  $ python3 - > long.kel <<'PY'
  > n = 31000
  > print('newtype Emp = MkEmp(Never)')
  > print('newtype C0 = K0(Int32)')
  > for i in range(1, n): print(f'newtype C{i} = K{i}(C{i-1})')
  > print(f'newtype W = MkW(C{n-1}, Emp, Boolean)')
  > print('let g(MkW(_, _, true)) = 0')
  > PY
  $ timeout 60 diktor --type-check long.kel
  g : (W) => Int32

上限は、ラベルの多い行を型引数に取る型を、多くの関数が受けても、判定の時間が短く済むように数える:

  $ python3 - > rowmany.kel <<'PY'
  > n, m = 60, 40
  > for i in range(n): print(f'effect E{i} = {{ o{i}: () => Int32 }}')
  > print('newtype N[E: EffectRow] = MkN(' + ', '.join(f'N[{{E{i} extends E}}]' for i in range(n)) + ', () => {} @ E)')
  > for k in range(m): print(f'let f{k}(MkN(' + ', '.join(['_'] * (n + 1)) + '): N[{}]) = 1')
  > PY
  $ timeout 20 diktor --type-check rowmany.kel > rowmany.out; echo "exit: $?"; grep -c '⚠' rowmany.out
  exit: 0
  0
  [1]

型引数の違う同じ名前の型に戻っても、その型が値を持たなければ、警告しない:

  $ cat > backnever.kel <<'KEL'
  > newtype R[A] = MkR(R[Never], A)
  > let f(MkR(_, 1): R[Int32]) = 0
  > KEL
  $ diktor --type-check backnever.kel
  f : (R[Int32]) => Int32

粗い規則にも、調べる量の上限がある。many.kel の D14 で粗い規則に切り替わった後で、段ごとに型引数が倍になる列を
たどっても、判定は短い時間で終わる。上限を超えた型は値を持つとみなすので、Emp があっても漏れを警告する:

  $ python3 - > double.kel <<'PY'
  > n, m = 14, 40
  > ps = ', '.join(f'A{i}' for i in range(n))
  > rest = ', '.join(f'A{i}' for i in range(1, n))
  > print(f'newtype D0[{ps}] = MkD0(Int32)')
  > for k in range(1, n + 1): print(f'newtype D{k}[{ps}] = MkD{k}(D{k-1}[{rest}, Never], D{k-1}[{rest}, Int32])')
  > print('newtype Q0[A] = MkQ0(Int32)')
  > for k in range(1, m + 1): print(f'newtype Q{k}[A] = MkQ{k}(Q{k-1}[(A, A)])')
  > i = ', '.join(['Int32'] * n)
  > print('newtype Emp = MkEmp(Never)')
  > print(f'newtype W = MkW(D{n}[{i}], Q{m}[Int32], Emp, Boolean)')
  > print('let f(MkW(_, _, _, true)) = 0')
  > PY
  $ timeout 20 diktor --type-check double.kel
  f : (W) => Int32
  ⚠ match が非網羅的です。たとえば MkW(MkD14(_, _), MkQ40(_), MkEmp(_), false) が漏れています

型構成子を取る型引数は縮めずに区別する。F が大きな型を含む型構成子に決まっても、その後ろの型引数の違う型を
混同しない。H[F, Int32] は値を持つので、H[F, Never] が値を持たなくても、漏れを警告する:

  $ python3 - > bigctor.kel <<'PY'
  > m = 18
  > print('newtype P2[A, B] = P2(A, B)')
  > print('type T0 = Int32')
  > for i in range(1, m + 1): print(f'type T{i} = (T{i-1}, T{i-1})')
  > print('newtype H[F[_], A] = MkH(A, F[Int32])')
  > print('let f[F[_]](p: (Option[H[F, Never]], H[F, Int32]), q: F[Boolean]): Int32 = 0')
  > print(f'let g(q: P2[T{m}, Boolean]) = fn(p) => {{ let r = f(p, q); p match {{ case (None, MkH(1, _)) => r }} }}')
  > PY
  $ timeout 60 diktor --type-check bigctor.kel | grep '⚠'
  ⚠ match が非網羅的です。たとえば (Some(_), MkH(_, _)) が漏れています

キーの大きさも上限に数えるので、大きな型構成子を型引数に渡した再帰型でも、判定は短い時間で終わる:

  $ python3 - > hkrec.kel <<'PY'
  > m, n = 14, 10
  > ps = [f'A{i}' for i in range(n)]
  > print('newtype P2[A, B] = P2(A, B)')
  > print('type T0 = Int32')
  > for i in range(1, m + 1): print(f'type T{i} = (T{i-1}, T{i-1})')
  > rest = ', '.join(ps[1:])
  > print(f'newtype N[F[_], {", ".join(ps)}] = MkN(N[F, {rest}, Never], N[F, {rest}, Int32]) | Ni(F[Int32])')
  > print(f'let f[F[_]](p: N[F, {", ".join(["Int32"] * n)}], q: F[Boolean]): Int32 = 0')
  > print(f'let g(q: P2[T{m}, Boolean]) = fn(p) => {{ let r = f(p, q); p match {{ case Ni(_) => r }} }}')
  > PY
  $ timeout 20 diktor --type-check hkrec.kel | grep '⚠'
  ⚠ match が非網羅的です。たとえば MkN(_, _) が漏れています

同じラベルのケースを 2 つ以上書いたヴァリアント型(LangSpec §9)。構築もパターンも最初のケースを指す:

  $ cat > dupcase1.kel <<'KEL'
  > type A = #K(Int32) | #K(String)
  > let x: A = #K(3)
  > echoln(show(x match { case #K(n) => n + 1 }))
  > KEL
  $ diktor dupcase1.kel
  4

2 番目のケースの値は作れず、2 番目のケースのペイロードとして取り出すこともできない:

  $ cat > dupcase2.kel <<'KEL'
  > type A = #K(Int32) | #K(String)
  > let x: A = #K("s")
  > KEL
  $ diktor --type-check dupcase2.kel
  ! dupcase2.kel:2:5: 型エラー: 注釈された型を満たしません(型が一致しません: Int32 と String)
  [1]
  $ cat > dupcase3.kel <<'KEL'
  > type A = #K(Int32) | #K(String)
  > let f(x: A): String = x match { case #K(s) => s }
  > KEL
  $ diktor --type-check dupcase3.kel
  ! dupcase3.kel:2:5: 型エラー: 注釈された返り値型を満たしません(型が一致しません: String と Int32)
  [1]

値を持つかどうかの判定では、ラベルごとに最初のケースだけを数える。fst は最初のケースが Never なので
値を持たず、網羅漏れを報告しない。snd は最初のケースが Int32 なので値を持つ:

  $ cat > dupcase4.kel <<'KEL'
  > let fst(x: (#K(Never) | #K(Int32), Boolean)): Int32 = x match { case (_, true) => 1 }
  > let snd(x: (#K(Int32) | #K(Never), Boolean)): Int32 = x match { case (_, true) => 1 }
  > KEL
  $ diktor --type-check dupcase4.kel
  fst : ((#K(Never) | #K(Int32), Boolean)) => Int32
  snd : ((#K(Int32) | #K(Never), Boolean)) => Int32
  ⚠ match が非網羅的です。たとえば (#K(_), false) が漏れています

== は、値を作れない 2 番目のケースのペイロードの型にも Eq のインスタンスを求める(LangSpec §12.5):

  $ cat > dupcase5.kel <<'KEL'
  > type A = #K(Int32) | #K((Int32) => Int32)
  > let x: A = #K(3)
  > echoln(show(x == x))
  > KEL
  $ diktor --type-check dupcase5.kel
  x : #K(Int32) | #K((Int32) => Int32 @ {})
  ! dupcase5.kel:3:13: 型エラー: (Int32) => Int32 @ {} は Eq のインスタンスではありません
  [1]
  $ cat > dupcase6.kel <<'KEL'
  > type A = #K(Int32) | #K(String)
  > let x: A = #K(3)
  > echoln(show(x == #K(3)) + " " + show(x == #K(4)))
  > KEL
  $ diktor dupcase6.kel
  true false
