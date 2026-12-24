パターンが 1 つだけの位置では、受け取る型が値を持たなければ、パターンの形によらず、網羅漏れを報告しない(LangSpec §11.2)。
操作節が必ず一致する節かどうかも、その節だけを持つ match が網羅的かどうかで決まる(§13.4)。
この 2 つの文が、パターンを書けるどの位置でも、型に書いたラベルの順とパターンに書いたラベルの順によらず成り立つことを、
すべての組み合わせを作って確かめる。

single.py は、次の組み合わせのプログラムを書く。乱数は使わない。

- 位置は 9 つ: 関数束縛の引数、無名関数の引数、末尾ブロックの { case … } の 1 節、with の左辺、let のパターン束縛、節が 1 つの match、return 節、操作節の引数、操作節の 2 個目の引数。
- 照合する型は {p: T, b: Boolean} で、T は 8 種: Never、newtype Void = MkVoid(Never)(MkVoid(_) で分解するものと、_ で受けるもの)、#V(Never)、{v: Never}、(Never,)、Boolean、newtype Box = MkBox(Int32)。前の 6 種は値を持たない。
- 書き方は 4 つ: b を _ で受ける、b = true に絞り込む、b を _ で受けてガードを付ける(節のある 5 つの位置だけ)、b = true に絞り込み、T を型エイリアスで書く。
- 順は 4 つ: 型に p を先に書くか b を先に書くかと、パターンに p を先に書くか b を先に書くか。

期待は、single.py が、型とパターンの形から、次の規則を上から順に当てはめて計算する。

- ガードだけの節は、操作節では必ず一致する節にならず、return 節には書けない(§13.4)。どちらも型エラーである。{ case … } と match では、型が値を持つときだけ、網羅漏れの警告が 1 つ出る。
- ガードのない節は、型が値を持たないか、パターンが型の値のすべてに一致すれば、型エラーも警告もない。
- ガードのない節が、値を持つ型を絞り込めば、操作節は型エラーで、ほかの位置は網羅漏れの警告が 1 つ出る。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > single.py <<'PY'
  > # パターンが 1 つだけの位置に、レコードのパターンを 1 つ書いたプログラムを、すべての組み合わせで作る。
  > #   single.py gen     受理を期待するプログラムを acc-TP.kel の 4 本に、拒否を期待するプログラムを
  > #                     rej-NNN-TP.kel に 1 本ずつ書く(T は型の順、P はパターンの順。0 は p が先、1 は b が先)
  > #   single.py check   各ファイルの型検査の出力(.out)と終了コード(.code)を、期待と比べる
  > # 期待は、LangSpec §11.2 と §13.4 の文から、型とパターンの形を見て計算する。乱数は使わない。
  > import itertools, re, sys
  > 
  > # ---- 型とパターン ----
  > # 型は ('never',)、('bool',)、('i32',)、('data', コンストラクタのフィールドの型の並びの並び)、
  > # ('var', ケースのペイロードの型の並び)、('rec', フィールドの型の並び)、('tup', 要素の型の並び) のどれかである。
  > # パターンは '_'、('lit',)、('con', 何番目のコンストラクタか, 中のパターンの並び)、
  > # ('rec', 中のパターンの並び)、('tup', 中のパターンの並び) のどれかである
  > NEVER, BOOL, I32 = ('never',), ('bool',), ('i32',)
  > VOID, BOX = ('data', ((NEVER,),)), ('data', ((I32,),))
  > 
  > # 値を持つ型(§11.2)。値を持たないのは、Never と、どのコンストラクタを選んでも、
  > # いずれかのフィールドの型が値を持たない型である。レコードとタプルは、形そのものを
  > # 1 つのコンストラクタとして、ヴァリアントは各ケースをコンストラクタとして数える
  > def inhabited(t):
  >     if t == NEVER: return False
  >     if t[0] in ('rec', 'tup'): return all(map(inhabited, t[1]))
  >     if t[0] == 'var': return any(map(inhabited, t[1]))
  >     if t[0] == 'data': return any(all(map(inhabited, us)) for us in t[1])
  >     return True
  > 
  > # 型の値のすべてに一致するパターン(§13.4)。変数と _、それらだけからなるレコードとタプル、
  > # コンストラクタが 1 個の型の分解と、ケースが 1 個のヴァリアントの分解で、中のパターンもそうであるもの
  > def total(p, t):
  >     if p == '_': return True
  >     if p[0] == 'lit': return False
  >     if p[0] == 'con':
  >         alts = t[1] if t[0] == 'data' else [(u,) for u in t[1]]
  >         return len(alts) == 1 and all(map(total, p[2], alts[p[1]]))
  >     return all(map(total, p[1], t[1]))
  > 
  > # p の型の形。名前、型の表記、その型の値をすべて受けるパターンの表記、型、パターン
  > SHAPES = [
  >     ('never', 'Never', '_', NEVER, '_'),
  >     ('box', 'Void', 'MkVoid(_)', VOID, ('con', 0, ('_',))),
  >     ('wild', 'Void', '_', VOID, '_'),
  >     ('variant', '#V(Never)', '#V(_)', ('var', (NEVER,)), ('con', 0, ('_',))),
  >     ('record', '{v: Never}', '{v = _}', ('rec', (NEVER,)), ('rec', ('_',))),
  >     ('tuple', '(Never,)', '(_,)', ('tup', (NEVER,)), ('tup', ('_',))),
  >     ('bool', 'Boolean', '_', BOOL, '_'),
  >     ('live', 'Box', 'MkBox(_)', BOX, ('con', 0, ('_',))),
  > ]
  > PRE = 'newtype Void = MkVoid(Never)\nnewtype Box = MkBox(Int32)\neffect E = { op: () => Unit }\n'
  > 
  > # パターンを書く位置。T は型、P はパターン、G はガード、i はプログラムの番号である。
  > # kind は、節のない位置が 'bind'、match と同じ検査を受ける節が 'case'、return 節が 'ret'、操作節が 'op' である
  > POS = [
  >     ('fn', 'bind', 'let f{i}({P}: {T}): Int32 = 1\n'),
  >     ('lam', 'bind', 'let f{i}: ({T}) => Int32 = fn({P}) => 1\n'),
  >     ('casefn', 'case', 'let w{i}(k: ({T}) => Int32): Int32 = 0\nlet f{i}(): Int32 = w{i}() {{ case {P}{G} => 1 }}\n'),
  >     ('with', 'bind', 'let w{i}(k: ({T}) => Int32): Int32 = 0\nlet f{i}(): Int32 = {{ with {P} = w{i}(); 1 }}\n'),
  >     ('let', 'bind', 'let f{i}(x: {T}): Int32 = {{ let {P} = x; 1 }}\n'),
  >     ('match', 'case', 'let f{i}(x: {T}): Int32 = x match {{ case {P}{G} => 1 }}\n'),
  >     ('ret', 'ret', 'let f{i}(k: () => {T} @ E): Int32 = k() handle {{ case return({P}){G} => 1\n  case E.op() => 2 }}\n'),
  >     ('op', 'op', 'effect F{i} = {{ o: ({T}) => Unit }}\nlet f{i}(): Unit = () handle {{ case F{i}.o({P}){G} => () }}\n'),
  >     ('op2', 'op', 'effect F{i} = {{ o: (Int32, {T}) => Unit }}\nlet f{i}(): Unit = () handle {{ case F{i}.o(_, {P}){G} => () }}\n'),
  > ]
  > # 書き方。total は b を _ で受け、partial は b = true に絞り込む。guard は total にガードを付け、
  > # alias は partial の p の型を型エイリアスで書く
  > MODES = ['total', 'partial', 'guard', 'alias']
  > ORDERS = ['00', '01', '10', '11']
  > NOCLAUSE = '操作 o には、ガードがなく、どんな引数にも一致する節がありません'
  > RETGUARD = 'return 節にガードは書けません'
  > WARN = '⚠ match が非網羅的です。'
  > 
  > # 期待。拒否なら診断の先頭の句を、受理なら警告の数を返す。規則は上から順に当てはめる
  > def expect(kind, mode, ty, pat):
  >     if mode == 'guard':
  >         # ガードだけの節。操作節は条件を満たさず、return 節にはガードを書けない(§13.4)。
  >         # ほかの位置は、照合する型が値を持つときだけ、網羅漏れになる(§11.2)
  >         if kind == 'op': return NOCLAUSE
  >         if kind == 'ret': return RETGUARD
  >         return 1 if inhabited(ty) else 0
  >     # ガードのない節。値を持たない型か、型の値のすべてに一致するパターンなら、誤りも警告もない
  >     if not inhabited(ty) or total(pat, ty): return 0
  >     # 値を持つ型を絞り込めば、操作節は条件を満たさず、ほかの位置は網羅漏れが 1 つである
  >     return NOCLAUSE if kind == 'op' else 1
  > 
  > def rows():
  >     i = 0
  >     for (pos, kind, tmpl), (shape, ty_s, pat_s, ty, pat), mode in itertools.product(POS, SHAPES, MODES):
  >         if mode == 'guard' and kind == 'bind': continue
  >         b_pat = '_' if mode in ('total', 'guard') else ('lit',)
  >         want = expect(kind, mode, ('rec', (ty, BOOL)), ('rec', (pat, b_pat)))
  >         yield i, f'{pos} {shape} {mode}', tmpl, ty_s, pat_s, mode, want
  >         i += 1
  > 
  > def record(p, b, rev): return '{' + ', '.join((b, p) if rev else (p, b)) + '}'
  > 
  > def source(i, tmpl, ty_s, pat_s, mode, order):
  >     T = record('p: ' + (f'Pl{i}' if mode == 'alias' else ty_s), 'b: Boolean', order[0] == '1')
  >     P = record('p = ' + pat_s, 'b = ' + ('_' if mode in ('total', 'guard') else 'true'), order[1] == '1')
  >     G = ' if true' if mode == 'guard' else ''
  >     return (f'type Pl{i} = {ty_s}\n' if mode == 'alias' else '') + tmpl.format(i=i, T=T, P=P, G=G)
  > 
  > def gen():
  >     for order in ORDERS:
  >         acc = PRE
  >         for i, _, tmpl, ty_s, pat_s, mode, want in rows():
  >             src = source(i, tmpl, ty_s, pat_s, mode, order)
  >             if isinstance(want, int): acc += src
  >             else: open(f'rej-{i:03}-{order}.kel', 'w').write(PRE + src)
  >         open(f'acc-{order}.kel', 'w').write(acc)
  > 
  > def read(name): return open(name, encoding='utf-8').read()
  > 
  > def check():
  >     table = list(rows())
  >     accept = [r for r in table if isinstance(r[6], int)]
  >     reject = [r for r in table if not isinstance(r[6], int)]
  >     bad = 0
  >     def err(msg):
  >         nonlocal bad
  >         bad += 1
  >         print('誤り: ' + msg, file=sys.stderr)
  >     # 受理を期待するプログラム。束縛の行 fN : … の後ろの警告を、N 番のプログラムのものとして数える
  >     for order in ORDERS:
  >         if read(f'acc-{order}.code').strip() != '0':
  >             err(f'acc-{order}.kel が受理されない\n'
  >                 + '\n'.join(l for l in read(f'acc-{order}.out').splitlines() if l.startswith('!')))
  >             continue
  >         got, cur = {}, None
  >         for line in read(f'acc-{order}.out').splitlines():
  >             m = re.match(r'[fw](\d+) : ', line)
  >             if m:
  >                 cur = int(m.group(1))
  >                 got.setdefault(cur, 0)
  >             elif line.startswith(WARN) and cur is not None: got[cur] += 1
  >             elif line.startswith(('⚠', '!')): err(f'acc-{order}.kel に予期しない行: {line}')
  >         for i, name, *_, want in accept:
  >             if got.get(i) != want: err(f'acc-{order}.kel の f{i}({name}): 警告は {want} 個のはずが {got.get(i)} 個')
  >     print(f'受理を期待する {len(accept)} 個の形を、4 つの順で: 誤り {bad} 件')
  >     # 拒否を期待するプログラム。4 つの順とも型エラーで、位置を除いた診断の 1 行目が同じである
  >     bad = 0
  >     for i, name, *_, want in reject:
  >         heads = set()
  >         for order in ORDERS:
  >             f = f'rej-{i:03}-{order}'
  >             out = read(f + '.out').splitlines()
  >             if read(f + '.code').strip() != '1' or not out: err(f'{f}.kel({name})が型エラーにならない')
  >             else: heads.add(re.sub(r'^! [^ ]* ', '', out[0]))
  >         if len(heads) > 1: err(f'rej-{i:03}({name})の診断が順で変わる: {sorted(heads)}')
  >         for h in heads:
  >             if not h.startswith('型エラー: ' + want): err(f'rej-{i:03}({name})の診断が期待と違う: {h}')
  >     print(f'拒否を期待する {len(reject)} 個の形を、4 つの順で: 誤り {bad} 件')
  > 
  > gen() if sys.argv[1] == 'gen' else check()
  > PY

受理を期待するプログラムは、順ごとに 1 本のファイル(acc-00.kel から acc-11.kel)にまとめる。
4 本とも受理され、束縛ごとの警告の数が期待と同じであることを見る。
表示される型は、型のラベルを書いた順に従うので、比べない。
拒否を期待するプログラムは 1 本ずつ別のファイルにし、4 つの順とも型エラーで、位置を除いた診断の 1 行目が同じであることを見る:

  $ python3 single.py gen
  $ for f in acc-*.kel rej-*.kel; do
  >   diktor --type-check $f > ${f%.kel}.out 2>&1
  >   echo $? > ${f%.kel}.code
  > done
  $ python3 single.py check
  受理を期待する 224 個の形を、4 つの順で: 誤り 0 件
  拒否を期待する 32 個の形を、4 つの順で: 誤り 0 件

代表の形を、手で書いたプログラムでも確かめる。
9 つの位置に、値を持たない型 {p: Void, b: Boolean} を b = true に絞り込むパターンを書く。
どれも受理され、警告は出ない。関数束縛の引数:

  $ cat > fn.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > let f({p = MkVoid(_), b = true}: {p: Void, b: Boolean}): Int32 = 1
  > echoln("fn")
  > KEL
  $ diktor fn.kel
  fn

無名関数の引数:

  $ cat > lam.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > let f: ({p: Void, b: Boolean}) => Int32 = fn({p = MkVoid(_), b = true}) => 1
  > echoln("lam")
  > KEL
  $ diktor lam.kel
  lam

末尾ブロックの { case … } の 1 節。w は k を呼ばない:

  $ cat > casefn.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > let w(k: ({p: Void, b: Boolean}) => Int32): Int32 = 7
  > let f(): Int32 = w() { case {p = MkVoid(_), b = true} => 1 }
  > echoln(show(f()))
  > KEL
  $ diktor casefn.kel
  7

with の左辺:

  $ cat > with.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > let w(k: ({p: Void, b: Boolean}) => Int32): Int32 = 8
  > let f(): Int32 = { with {p = MkVoid(_), b = true} = w(); 1 }
  > echoln(show(f()))
  > KEL
  $ diktor with.kel
  8

let のパターン束縛:

  $ cat > let.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > let f(x: {p: Void, b: Boolean}): Int32 = { let {p = MkVoid(_), b = true} = x; 1 }
  > echoln("let")
  > KEL
  $ diktor let.kel
  let

節が 1 つの match:

  $ cat > match.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > let f(x: {p: Void, b: Boolean}): Int32 = x match { case {p = MkVoid(_), b = true} => 1 }
  > echoln("match")
  > KEL
  $ diktor match.kel
  match

return 節。本体は再開しない操作を起こすので、return 節には届かない:

  $ cat > ret.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { stop: () => Never }
  > let g(k: () => {p: Void, b: Boolean} @ E): Int32 = k() handle {
  >   case return({p = MkVoid(_), b = true}) => 1
  >   case E.stop() => 2
  > }
  > echoln(show(g(fn() => perform E.stop())))
  > KEL
  $ diktor ret.kel
  2

操作節の引数。op は起こせないので、同じエフェクトの ask を起こす:

  $ cat > op.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: ({p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = perform E.ask(4) handle {
  >   case E.op({p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor op.kel
  40

操作節の 2 個目の引数:

  $ cat > op2.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { op: (Int32, {p: Void, b: Boolean}) => Unit, ask: (Int32) => Int32 }
  > let h(): Int32 = perform E.ask(5) handle {
  >   case E.op(_, {p = MkVoid(_), b = true}) => 0
  >   case E.ask(n) => resume(n * 10)
  > }
  > echoln(show(h()))
  > KEL
  $ diktor op2.kel
  50

同じ型を、ラベルの順を変えて 2 つの操作の引数に書く。どちらの操作節も、必ず一致する節である:

  $ cat > paired.kel <<'KEL'
  > newtype Void = MkVoid(Never)
  > effect E = { a: ({p: Void, b: Boolean}) => Unit, d: ({b: Boolean, p: Void}) => Unit }
  > let h(): Unit = () handle {
  >   case E.a({p = MkVoid(_), b = true}) => ()
  >   case E.d({p = MkVoid(_), b = true}) => ()
  > }
  > echoln("ok")
  > KEL
  $ diktor paired.kel
  ok

末尾が _ の名前と、モジュールの中の同じ名前:

  $ cat > fresh.kel <<'KEL'
  > let a = 1
  > let zq0_ = 2
  > module M { pub let zq0_: Int32 = 3 }
  > echoln(show(a) + show(zq0_) + show(M.zq0_))
  > KEL
  $ diktor fresh.kel
  123

モジュールの中で、基本型の名前 Int32 を宣言し直す:

  $ cat > redecl.kel <<'KEL'
  > module M {
  >  newtype Int32 = C
  >  let t: Int32 = C
  > }
  > echoln("ok")
  > KEL
  $ diktor redecl.kel
  ok
