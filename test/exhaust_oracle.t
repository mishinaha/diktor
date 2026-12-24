網羅性検査(LangSpec §11.2)の警告を、検査と独立に計算した答えと突き合わせる。

oracle.py は、数値、文字列、Boolean、タプル、レコード、newtype、構造的ヴァリアントを入れ子にした型と、
その型を照合する match を、決まった乱数の種から作る。
検査の警告を読み、次のことを確かめる。

- 反例として示した値が、どの節にも一致しない。反例の中の _ は、型に合う値に置き換えて調べる。
- 網羅漏れの警告がない match では、調べた値のどれにも、一致する節がある。
- 到達できないと報告した節に、先に一致する値がない。報告しなかった節には、その節に初めて一致する値がある。

値がどの節に一致するかは、oracle.py が LangSpec §4.2 と §11.1 に従って計算し、
同じ match に最後の節 case _ => -1 を足したプログラムの実行結果とも比べる。
Int32 と Int64 の片方だけで同じ値になる整数の表記の組(Int32 の 0xFFFFFFFF と -1 など)を含む match だけは、
到達できない節を報告しなくてもよいとする。
再帰型と、省略したフィールドは作らない。
Never は、3 つ目の組と、最後の操作節の組だけで使う。
行の末尾が開いたレコードは、4 つ目と 5 つ目の組だけで使う。
その 2 つの組では、値を作って照合し直すことはせず、反例を節に書き戻した結果だけを確かめる。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > oracle.py <<'PY'
  > # 網羅性検査の警告を、検査と独立に計算した答えと突き合わせる。
  > #   oracle.py gen SEED N    match を N 個持つ warn.kel を標準出力に書く
  > #   oracle.py plan SEED N FILE   FILE(diktor --type-check warn.kel の出力)を読み、
  > #                             警告を確かめ、反例と標本の値を照合し直すプログラムを書く
  > #   oracle.py check SEED N FILE RUN  RUN(そのプログラムの出力)を、期待する節の番号と比べる
  > #   oracle.py cx SEED N FILE     反例のある match に、FILE の反例を最後の節として足したプログラムを書く
  > #   oracle.py same SEED N FILE CX  CX(そのプログラムの型検査の出力)を FILE と比べ、
  > #                             節を足しても関数の型が変わらず、足した節に到達できることを確かめる
  > # 最後に never を付けると、Never を含む型、1 引数の newtype の入れ子、行の引数を持つ newtype を作る。
  > # 最後に open を付けると、行の末尾が開いたレコードを含む型を作る。gen、cx、same だけが使える。
  > # 最後に free を付けると、open と同じ形の型から match を作り、関数の引数に型の注釈を書かない。
  > # 引数の型は節のパターンから決まるので、反例の節が行を閉じれば、エラーにならずに関数の型が変わる
  > #   oracle.py ops SEED N never   節が 1 つの match を N 個持つ opm.kel と、同じ型を引数に取る操作に
  > #                             同じパターンの操作節を 1 つ書いたハンドラを、op0.kel から 1 本ずつ書く
  > #   oracle.py opcheck SEED N FILE never  FILE(diktor --type-check opm.kel の出力)と、op0.kel からの
  > #                             型検査の出力(op0.out)と終了コード(op0.code)を読み、操作節の受理を確かめる
  > # 同じ SEED と N からは、いつも同じ match ができる(乱数は自前の線形合同法)。
  > import math, sys
  > from itertools import product
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  > 
  > # ---- 型 ----
  > # 型は ('i32',)、('i64',)、('f64',)、('str',)、('bool',)、('tup', 型の並び)、
  > # ('rec', (ラベル, 型) の並び)、('data', 名前, (コンストラクタ, 型の並び) の並び)、
  > # ('var', (ラベル, 型か None) の並び) のどれかである。never を付けると、次の 2 つも作る。
  > # ('never',) と、('row', ヴァリアント)。後者は newtype V の値で、V の行の引数はヴァリアントから決まる。
  > # 行の引数は型に書けないので、関数の引数はヴァリアントの型で受け取り、照合の前に MkV で包む。
  > # open を付けると、('orec', (ラベル, 型) の並び) も作る。行の末尾が行変数のレコードで、
  > # 並びは検査の時点で分かっているフィールドである。行変数には、関数ごとに R0、R1、… と名前を付ける
  > I32, I64, F64, STR, BOOL = ('i32',), ('i64',), ('f64',), ('str',), ('bool',)
  > def opt(t): return ('data', 'Option', (('None', ()), ('Some', (t,))))
  > W = ('data', 'W', (('WI', (I32,)), ('WP', (F64, BOOL)), ('WN', ())))
  > DECLS = 'newtype W = WI(Int32) | WP(Float64, Boolean) | WN\n'
  > SCALARS = [I32, I32, I64, I64, F64, F64, STR, BOOL]
  > NEVER = ('never',)
  > EMPTY = sys.argv[-1] == 'never'
  > FREE = sys.argv[-1] == 'free'
  > OPEN = FREE or sys.argv[-1] == 'open'
  > def box(t): return ('data', 'Box', (('Box', (t,)),))
  > def wrap2(t): return ('data', 'Wr', (('Wr', (box(t), BOOL)),))
  > def two(t, u): return ('data', 'Two', (('L', (t,)), ('R', (u, t))))
  > if EMPTY:
  >     DECLS = ('newtype Box[A] = Box(A)\nnewtype Wr[A] = Wr(Box[A], Boolean)\n'
  >              'newtype Two[A, B] = L(A) | R(B, A)\nnewtype V[E: VariantRow] = MkV(#N(Never) | E)\n')
  > 
  > # show_ty が開いたレコードの行変数に付けた名前。関数の型を書くたびに空にする
  > ROWS = []
  > def tparams(): return '[' + ', '.join(f'{r}: RecordRow' for r in ROWS) + ']' if ROWS else ''
  > 
  > def show_ty(t):
  >     k = t[0]
  >     if k == 'orec':
  >         ROWS.append(f'R{len(ROWS)}')
  >         return '{' + ', '.join([f'{l}: {show_ty(u)}' for l, u in t[1]]) + f'{" " if t[1] else ""}extends {ROWS[-1]}}}'
  >     if k == 'tup': return '(' + ', '.join(map(show_ty, t[1])) + (',)' if len(t[1]) == 1 else ')')
  >     if k == 'rec': return '{' + ', '.join(f'{l}: {show_ty(u)}' for l, u in t[1]) + '}'
  >     if k == 'row': return show_ty(t[1])
  >     if k == 'data':
  >         args = {'W': [], 'Option': [1], 'Box': [0], 'Wr': [0], 'Two': [0, 1]}[t[1]]
  >         us = [t[2][i][1][0] for i in args]
  >         if t[1] == 'Wr': us = [us[0][2][0][1][0]]
  >         return t[1] + ('[' + ', '.join(map(show_ty, us)) + ']' if us else '')
  >     if k == 'var': return ' | '.join(f'#{l}' + (f'({show_ty(u)})' if u else '') for l, u in t[1])
  >     return {'i32': 'Int32', 'i64': 'Int64', 'f64': 'Float64', 'str': 'String', 'bool': 'Boolean', 'never': 'Never'}[k]
  > 
  > def rand_empty(r, depth):
  >     if depth == 0 or r.below(5) == 0: return r.pick([NEVER, NEVER, NEVER, BOOL, I32])
  >     sub = lambda: rand_empty(r, depth - 1)
  >     k = r.below(8)
  >     if k == 0: return ('tup', (sub(), sub()))
  >     if k == 1: return ('rec', (('a', sub()), ('b', sub())))
  >     if k == 2: return opt(sub())
  >     if k in (3, 4): return box(sub())
  >     if k == 5: return wrap2(sub())
  >     if k == 6: return two(sub(), sub())
  >     return ('var', (('A', sub()), ('B', None)))
  > 
  > # 開いたレコード。フィールドは、_item が 1 個、_item が 2 個、ほかのラベルが 1 個、
  > # _item とほかのラベル、0 個のどれかである
  > def rand_orec(r):
  >     sub = lambda: rand_ty(r, 1)
  >     k = r.below(5)
  >     if k == 0: return ('orec', (('_item', sub()),))
  >     if k == 1: return ('orec', (('_item', sub()), ('_item', sub())))
  >     if k == 2: return ('orec', ((r.pick(['a', 'b']), sub()),))
  >     if k == 3: return ('orec', (('_item', sub()), ('a', sub())))
  >     return ('orec', ())
  > 
  > # 開いたレコードを、最上位、タプルの要素、ヴァリアントのペイロードの位置に置く
  > def rand_open(r):
  >     o = rand_orec(r)
  >     k = r.below(6)
  >     if k == 0: return o
  >     if k == 1: return ('tup', (o, rand_ty(r, 1)))
  >     if k == 2: return ('tup', (rand_ty(r, 1), o))
  >     if k == 3: return ('tup', (o, rand_orec(r)))
  >     v = ('var', (('A', o), ('B', None)))
  >     return v if k == 4 else ('tup', (v, BOOL))
  > 
  > # 注釈を書かない関数には、ヴァリアントを作らない。どの節もラベルを書いた位置では
  > # ヴァリアントの行が閉じ、反例の _ を節に足すと行が開いて、関数の型が変わるからである
  > def novar(t):
  >     if t[0] == 'var': return BOOL
  >     if t[0] == 'tup': return ('tup', tuple(novar(u) for u in t[1]))
  >     if t[0] in ('rec', 'orec'): return (t[0], tuple((l, novar(u)) for l, u in t[1]))
  >     if t[0] == 'data': return ('data', t[1], tuple((c, tuple(novar(u) for u in us)) for c, us in t[2]))
  >     return t
  > 
  > def rand_case_ty(r):
  >     if OPEN: return novar(rand_open(r)) if FREE else rand_open(r)
  >     if not EMPTY: return rand_ty(r, 2)
  >     t = rand_empty(r, 3)
  >     if r.below(4): return t
  >     v = ('row', ('var', (('N', NEVER), ('A', rand_empty(r, 2)), ('B', None))))
  >     return ('tup', (v, rand_empty(r, 1))) if r.below(2) else v
  > 
  > def rand_ty(r, depth):
  >     if depth == 0 or r.below(3) == 0: return r.pick(SCALARS)
  >     sub = lambda: rand_ty(r, depth - 1)
  >     k = r.below(6)
  >     if k == 0: return ('tup', (sub(), sub()))
  >     if k == 1: return ('tup', (sub(),))
  >     if k == 2: return ('rec', (('a', sub()), ('b', sub())))
  >     if k == 3: return opt(sub())
  >     if k == 4: return W
  >     return ('var', (('A', sub()), ('B', None)))
  > 
  > # ---- パターン ----
  > # パターンは '_'、('lit', 表記)、('tup'|'rec'|'con', …) のどれかである
  > # 先頭の 8 個は、値が 0 か 1 になる表記である(-0xFFFFFFFF は Int32 では 1、Int64 では -4294967295)
  > INTS = ['0', '0b0', '0o0', '-0', '1', '0b1', '-0xFFFFFFFF', '0x1', '0x0', '-0b0', '0o1', '01', '2', '0b1_0', '3', '0o3']
  > NEAR = ['0xFFFFFFFF', '-1', '-0b11111111111111111111111111111110', '0x7FFFFFFF', '0x80000000']
  > LITS = {
  >     'i32': INTS + ['1i32', '0b0i32'] + NEAR + ['-2147483648', '0o37777777777'],
  >     'i64': INTS + ['1i64', '0o0i64', '0x1f64', '8036'] + NEAR
  >            + ['4294967295', '0xFFFFFFFFFFFFFFFF', '-0xFFFFFFFFFFFFFFFF', '0x7FFFFFFFFFFFFFFF',
  >               '9007199254740992', '9007199254740993'],
  >     'f64': ['0.0', '-0.0', '0f64', '-0f64', '0.', '0e0', '1.0', '1f64', '1.', '10e-1', '1.f64', '2.0', '2f64',
  >             '0.1', '0.10000000000000002', '9007199254740993f64', '9007199254740992f64', '1_0f64', '10.0'],
  >     'str': ['""', '"a"', '"aa"', '"b"', '"あ"'], 'bool': ['true', 'false'],
  > }
  > 
  > def rand_pat(r, t):
  >     if r.below(5) == 0 or t == NEVER: return '_'
  >     k = t[0]
  >     if k == 'row': return ('con', 'MkV', (rand_pat(r, t[1]),))
  >     # 注釈がなければ、接尾辞のない整数のリテラルは Int32 になる
  >     if FREE and k == 'i64': k = 'i32'
  >     if k in LITS:
  >         # 同じ値の別の表記が重なりやすいように、半分は最初の 8 個から選ぶ
  >         ls = LITS[k]
  >         return ('lit', r.pick(ls[:8] if r.below(2) else ls))
  >     if k == 'tup': return ('tup', tuple(rand_pat(r, u) for u in t[1]))
  >     if k in ('rec', 'orec'): return ('rec', tuple((l, rand_pat(r, u)) for l, u in t[1]))
  >     if k == 'data':
  >         c, us = r.pick(t[2])
  >         return ('con', c, tuple(rand_pat(r, u) for u in us))
  >     l, u = r.pick(t[1])
  >     return ('con', '#' + l, (rand_pat(r, u),) if u else ())
  > 
  > def commas(xs): return ', '.join(xs) + (',)' if len(xs) == 1 else ')')
  > 
  > def show_pat(p):
  >     if p == '_': return '_'
  >     if p[0] == 'lit': return p[1]
  >     if p[0] == 'tup': return '(' + commas([show_pat(q) for q in p[1]])
  >     if p[0] == 'rec': return '{' + ', '.join(f'{l} = {show_pat(q)}' for l, q in p[1]) + '}'
  >     return p[1] + ('(' + ', '.join(map(show_pat, p[2])) + ')' if p[2] else '')
  > 
  > def cases(seed, n):
  >     r = Rng(seed)
  >     out = []
  >     for _ in range(n):
  >         t = rand_case_ty(r)
  >         out.append((t, [(rand_pat(r, t), r.below(6) == 0) for _ in range(1 if EMPTY and r.below(2) else 1 + r.below(5))]))
  >     return out
  > 
  > # 操作節の組。never の組と同じ型から、節が 1 つの match を作る。
  > # 行の引数を持つ newtype は、型に書けないので作らない
  > def op_cases(seed, n):
  >     r = Rng(seed)
  >     out = []
  >     while len(out) < n:
  >         t = rand_case_ty(r)
  >         if t[0] == 'row' or t[0] == 'tup' and any(u[0] == 'row' for u in t[1]): continue
  >         out.append((t, [(rand_pat(r, t), r.below(6) == 0)]))
  >     return out
  > 
  > # 型 t の値を引数に取る操作と、節 c だけを操作節に持つハンドラ
  > def op_program(i, t, c):
  >     p, g = c[0]
  >     return (f'{DECLS}effect E{i} = {{ o{i}: ({show_ty(t)}) => Unit }}\n'
  >             f'let h{i}(b: Boolean): Unit = () handle {{ case E{i}.o{i}({show_pat(p)}){" if b" if g else ""} => () }}\n')
  > 
  > # 操作節の受理を確かめる(LangSpec §13.4)。操作節が条件を満たすかどうかは、その節だけを持つ match が
  > # 網羅的かどうかで決まり、ガードのある節は条件を満たさない。
  > # 値を持たない型と、値を持たない部分のない型では、受理するかどうかを、値の集まりからも計算する。
  > # 値を持つ型に値を持たない部分があるときは、match の反例に当てはまる値がなくてもよい(§11.2)ので、
  > # どの値にも一致する節を受理するかどうかは問わない。一致しない値のある節は、この型でも拒否である
  > NOCLAUSE = '型エラー: 操作 o{} には、ガードがなく、どんな引数にも一致する節がありません'
  > def judge_op(i, t, c, cx, code, out):
  >     p, g = c[0]
  >     dom = domain(t, [p])
  >     if code == 0: ok = True
  >     elif code == 1 and NOCLAUSE.format(i) in out.split('\n')[0]: ok = False
  >     else: return 'ほか', [f'受理でも、節の条件の型エラーでもない(終了コード {code})']
  >     err = []
  >     if g:
  >         if ok: err.append('ガードのある節だけのハンドラを受理した')
  >         return 'ガード', err
  >     if ok != (cx is None): err.append(f'操作節は{"受理" if ok else "拒否"}だが、同じ節の match は{"網羅的" if cx is None else "網羅漏れ"}')
  >     if not dom:
  >         if not ok: err.append('引数の型が値を持たないのに、ガードのない節を拒否した')
  >         return '値を持たない型', err
  >     want, part = all(matches(p, v, t) for v in dom), has_empty(t)
  >     if ok and not want: err.append('一致しない値のある節を受理した')
  >     if want and not ok and not part: err.append('どの値にも一致する節を拒否した')
  >     return ('値を持たない部分のある型' if part else '値を持たない部分のない型'), err
  > 
  > # 関数の先頭。型パラメータは、引数の型を書いた後で決まる
  > def head(i, t):
  >     if FREE: return f'let f{i}(x, b: Boolean): Int32 = x match {{'
  >     ROWS.clear()
  >     ty = show_ty(t)
  >     return f'let f{i}{tparams()}(x: {ty}, b: Boolean): Int32 = {subject(t)} match {{'
  > 
  > def clauses(cs): return '\n'.join(f'  case {show_pat(p)}{" if b" if g else ""} => {i}' for i, (p, g) in enumerate(cs))
  > 
  > # 照合対象の式。newtype V の部分は、引数で受け取ったヴァリアントを MkV で包む
  > def subject(t):
  >     if t[0] == 'row': return 'MkV(x)'
  >     if t[0] == 'tup' and any(u[0] == 'row' for u in t[1]):
  >         return '(' + commas([f'MkV(x._{i})' if u[0] == 'row' else f'x._{i}' for i, u in enumerate(t[1])])
  >     return 'x'
  > 
  > # ---- 値と照合(LangSpec §4.2、§4.3、§11.1)----
  > def read_int(s, bits):
  >     s = s.replace('_', '')
  >     for suf in ('i32', 'i64'):
  >         if s.endswith(suf): s = s[:-3]
  >     neg, s = s.startswith('-'), s.lstrip('-')
  >     base = {'0x': 16, '0o': 8, '0b': 2}.get(s[:2], 10)
  >     v = int(s[2:] if base != 10 else s, base)
  >     # 10 進のほかは、型のビット幅の並びとして読み、最上位のビットを符号とみなす
  >     if base != 10: v = wrap(v, bits)
  >     return wrap(-v if neg else v, bits)
  > 
  > def wrap(v, bits): return (v + 2**(bits - 1)) % 2**bits - 2**(bits - 1)
  > 
  > def read_lit(s, t):
  >     if t == I32: return read_int(s, 32)
  >     if t == I64: return read_int(s, 64)
  >     if t == F64: return float(s.replace('_', '').removesuffix('f64'))
  >     return s == 'true' if t == BOOL else s[1:-1]
  > 
  > def matches(p, v, t):
  >     if p == '_': return True
  >     k = t[0]
  >     if k == 'row': return matches(p[2][0], v, t[1])
  >     if p[0] == 'lit': return read_lit(p[1], t) == v
  >     if k == 'tup': return all(matches(q, x, u) for q, x, u in zip(p[1], v, t[1]))
  >     if k == 'rec': return all(matches(q, x, u) for (_, q), x, (_, u) in zip(p[1], v, t[1]))
  >     c, us = field_tys(t, v[0])
  >     return p[1] == c and all(matches(q, x, u) for q, x, u in zip(p[2], v[1], us))
  > 
  > def field_tys(t, c):
  >     if t[0] == 'data': return c, dict(t[2])[c]
  >     u = dict(t[1])[c[1:]]
  >     return c, (u,) if u else ()
  > 
  > def chosen(cs, v, b, t): return next((i for i, (p, g) in enumerate(cs) if (b or not g) and matches(p, v, t)), -1)
  > 
  > def show_val(v, t):
  >     k = t[0]
  >     if k == 'row': return show_val(v, t[1])
  >     if k in ('i32', 'i64'): return f'{v}{k}'
  >     if k == 'f64': return '(0.0 / 0.0)' if math.isnan(v) else repr(v)
  >     if k == 'str': return f'"{v}"'
  >     if k == 'bool': return str(v).lower()
  >     if k == 'tup': return '(' + commas([show_val(x, u) for x, u in zip(v, t[1])])
  >     if k == 'rec': return '{' + ', '.join(f'{l} = {show_val(x, u)}' for x, (l, u) in zip(v, t[1])) + '}'
  >     c, us = field_tys(t, v[0])
  >     return c + ('(' + ', '.join(show_val(x, u) for x, u in zip(v[1], us)) + ')' if us else '')
  > 
  > # 位置ごとに、どのリテラルの組み合わせも区別できるだけの値を集める。
  > # その位置に現れるリテラルの値と、どれとも違う値 1 つである。
  > # Float64 では NaN を足し、String では空文字列を足す
  > # never の値は 1 つもない。DUMMY に仮の値を入れると、値が 1 つある型として扱う
  > DUMMY = []
  > def domain(t, ps):
  >     k = t[0]
  >     ps = [p for p in ps if p != '_']
  >     if k in LITS:
  >         vs = [read_lit(p[1], t) for p in ps]
  >         if k == 'bool': return [False, True]
  >         if k == 'str': return uniq(vs + ['', 'zz'])
  >         if k == 'f64': return uniq(vs + [777.25, 0.0, -0.0, math.nan])
  >         return uniq(vs + [0, 777])
  >     if k == 'never': return DUMMY
  >     if k == 'row': return domain(t[1], [p[2][0] for p in ps])
  >     if k == 'tup': return list(product(*[domain(u, [p[1][i] for p in ps]) for i, u in enumerate(t[1])]))
  >     if k == 'rec': return list(product(*[domain(u, [p[1][i][1] for p in ps]) for i, (_, u) in enumerate(t[1])]))
  >     out = []
  >     for c in ([c for c, _ in t[2]] if k == 'data' else ['#' + l for l, _ in t[1]]):
  >         us = field_tys(t, c)[1]
  >         subs = [domain(u, [p[2][i] for p in ps if p[1] == c]) for i, u in enumerate(us)]
  >         out += [(c, x) for x in product(*subs)]
  >     return out
  > 
  > def uniq(xs): return list({repr(x): x for x in xs}.values())
  > 
  > # ---- 反例を値に直す ----
  > # 反例の表記を型に従って読み、`_` を、その位置の値の集まり(domain)のすべてに置き換える。
  > # `_` は「ここはどの値でも漏れる」という意味なので、どれに置き換えても、どの節にも一致してはならない
  > def concretize(s, t, ps):
  >     vals, rest = parse_cx(s, t, ps)
  >     assert rest == '', f'反例を最後まで読めない: {s!r} の {rest!r}'
  >     return vals
  > 
  > def parse_cx(s, t, ps):
  >     ps = [p for p in ps if p != '_']
  >     k = t[0]
  >     if s.startswith('_'): return domain(t, ps), s[1:]
  >     if k == 'str':
  >         e = s.index('"', 1)
  >         return [s[1:e]], s[e + 1:]
  >     if k in LITS:
  >         e = next((i for i, c in enumerate(s) if c in ',)}'), len(s))
  >         return [read_lit(s[:e], t)], s[e:]
  >     if k == 'tup':
  >         parts, s = parse_list(s[1:], [(u, [p[1][i] for p in ps]) for i, u in enumerate(t[1])])
  >         return list(product(*parts)), s.removeprefix(',').removeprefix(')')
  >     if k == 'rec':
  >         parts, s = [], s[1:]
  >         for i, (l, u) in enumerate(t[1]):
  >             s = s.removeprefix(', ')
  >             assert s.startswith(l + ' = '), s
  >             vs, s = parse_cx(s[len(l) + 3:], u, [p[1][i][1] for p in ps])
  >             parts.append(vs)
  >         return list(product(*parts)), s.removeprefix('}')
  >     e = next((i for i, c in enumerate(s) if c in '(,)}'), len(s))
  >     c, s = s[:e], s[e:]
  >     if k == 'row':
  >         assert c == 'MkV', c
  >         vs, s = parse_cx(s[1:], t[1], [p[2][0] for p in ps])
  >         return vs, s.removeprefix(')')
  >     us = field_tys(t, c)[1]
  >     # ペイロードのないヴァリアントは空のレコードを持つので、反例は #B とも #B(_) とも出る
  >     if not us: return [(c, ())], s.removeprefix('(_)')
  >     parts, s = parse_list(s[1:], [(u, [p[2][i] for p in ps if p[1] == c]) for i, u in enumerate(us)])
  >     return [(c, x) for x in product(*parts)], s.removeprefix(')')
  > 
  > def parse_list(s, items):
  >     parts = []
  >     for u, ps in items:
  >         vs, s = parse_cx(s.removeprefix(', '), u, ps)
  >         parts.append(vs)
  >     return parts, s
  > 
  > # ---- 報告を確かめる ----
  > CX, UNREACH = 'match が非網羅的です。たとえば ', ' 節は到達不能です(冗長)'
  > 
  > def read_report(text, n):
  >     cur, rep = None, [[None, set()] for _ in range(n)]
  >     for line in text.splitlines():
  >         if line.startswith('f') and ' : ' in line: cur = int(line[1:line.index(' ')])
  >         elif line.startswith('⚠ ' + CX): rep[cur][0] = line[len('⚠ ' + CX):-len(' が漏れています')]
  >         elif line.startswith('⚠ 第 ') and line.endswith(UNREACH): rep[cur][1].add(int(line[4:-len(UNREACH)]) - 1)
  >         elif line == '⚠ このパターンには一致する値がありません': rep[cur][1].add(0)
  >         elif line.startswith(('⚠', '!')): sys.exit('予期しない行: ' + line)
  >     return rep
  > 
  > # 見逃してよい冗長な節。LangSpec の範囲で同じ値でも、Int32 と Int64 の片方でしか同じにならない
  > # 整数の表記の組があるときだけ、報告がなくてもよい
  > def has_empty(t):
  >     if t == NEVER: return True
  >     if t[0] in ('tup',): return any(map(has_empty, t[1]))
  >     if t[0] in ('rec', 'var'): return any(u and has_empty(u) for _, u in t[1])
  >     if t[0] == 'data': return any(has_empty(u) for _, us in t[2] for u in us)
  >     return t[0] == 'row'
  > 
  > def may_miss(t, ps):
  >     ps = [p for p in ps if p != '_']
  >     k = t[0]
  >     if k == 'never': return False
  >     if k == 'row': return may_miss(t[1], [p[2][0] for p in ps])
  >     if k in ('i32', 'i64'):
  >         bits, other = (32, 64) if k == 'i32' else (64, 32)
  >         def rd(s, b):
  >             body = s.removesuffix('i32').removesuffix('i64').replace('_', '')
  >             neg, u = body.startswith('-'), body.lstrip('-')
  >             if u[:2] in ('0x', '0o', '0b'): return read_int(s, b) if int(u, 0) < 2**b else None
  >             return int(body) if -2**(b - 1) <= int(body) < 2**(b - 1) else None
  >         lits = uniq([p[1] for p in ps])
  >         return any(rd(a, bits) == rd(b, bits) and rd(a, other) != rd(b, other) for a in lits for b in lits)
  >     if k in LITS: return False
  >     if k == 'tup': return any(may_miss(u, [p[1][i] for p in ps]) for i, u in enumerate(t[1]))
  >     if k == 'rec': return any(may_miss(u, [p[1][i][1] for p in ps]) for i, (_, u) in enumerate(t[1]))
  >     for c in ([c for c, _ in t[2]] if k == 'data' else ['#' + l for l, _ in t[1]]):
  >         for i, u in enumerate(field_tys(t, c)[1]):
  >             if may_miss(u, [p[2][i] for p in ps if p[1] == c]): return True
  >     return False
  > 
  > # 1 つの match の報告 (反例, 到達不能の節) を調べ、誤りの説明の並びと、照合し直す値の並びを返す
  > def judge(t, cs, cx, dead):
  >     ps = [p for p, _ in cs]
  >     dom = domain(t, ps)
  >     err = []
  >     uncovered = [v for v in dom if chosen(cs, v, False, t) < 0]
  >     # ガードは節ごとに独立とみなす。前の節のうち、覆うのはガードのないものだけである
  >     reached = {i for i, p in enumerate(ps) for v in dom
  >                if matches(p, v, t) and not any(not g and matches(q, v, t) for q, g in cs[:i])}
  >     # 値を持たない部分に仮の値が 1 つあるとしても、到達できない節。値を持たない部分のために
  >     # 到達できない節は報告しなくてもよい(§11.2)ので、こちらの節だけ、報告を求める
  >     must = set(range(len(cs))) - reached
  >     if has_empty(t):
  >         DUMMY.append(None)
  >         must -= {i for i, p in enumerate(ps) for v in domain(t, ps)
  >                  if matches(p, v, t) and not any(not g and matches(q, v, t) for q, g in cs[:i])}
  >         DUMMY.clear()
  >     probe = []
  >     if cx is None:
  >         if uncovered: err.append(f'網羅的とみなしたが {show_val(uncovered[0], t)} が漏れる')
  >     else:
  >         probe = concretize(cx, t, ps)
  >         for v in probe:
  >             i = chosen(cs, v, False, t)
  >             if i >= 0:
  >                 err.append(f'反例 {cx} の値 {show_val(v, t)} は第 {i + 1} 節に一致する')
  >                 break
  >     # パターンが 1 つの項目には、節の番号の付いた報告がない
  >     for i in range(len(cs)):
  >         if i in dead and i in reached: err.append(f'第 {i + 1} 節には到達できるのに、到達不能と報告した')
  >         if i not in dead and i in must and len(cs) > 1 and not may_miss(t, ps):
  >             err.append(f'第 {i + 1} 節の冗長を見逃した')
  >     # 節が 1 つの match で、照合する型が値を持たなければ、何も報告しない。
  >     # ほかの場合は、値を持たない部分があれば、反例に当てはまる値がなくてもよい(§11.2)
  >     if len(cs) == 1 and not dom and (cx is not None or dead): err.append('値を持たない型を受ける 1 つの節に、警告を出した')
  >     if cx is not None and not probe and not has_empty(t): err.append(f'反例 {cx} に当てはまる値がない')
  >     step = max(1, len(probe) // 3)
  >     step2 = max(1, len(dom) // 4)
  >     return err, uniq(probe[::step][:3] + dom[::step2][:4])
  > 
  > def main(argv):
  >     cmd, seed, n = argv[0], int(argv[1]), int(argv[2])
  >     if cmd in ('ops', 'opcheck'):
  >         cs = op_cases(seed, n)
  >         if cmd == 'ops':
  >             with open('opm.kel', 'w') as f:
  >                 f.write(DECLS)
  >                 for i, (t, c) in enumerate(cs): f.write(f'{head(i, t)}\n{clauses(c)}\n}}\n')
  >             for i, (t, c) in enumerate(cs): open(f'op{i}.kel', 'w').write(op_program(i, t, c))
  >             return
  >         rep = read_report(open(argv[3]).read(), n)
  >         bad, kinds = 0, {}
  >         for i, (t, c) in enumerate(cs):
  >             kind, err = judge_op(i, t, c, rep[i][0], int(open(f'op{i}.code').read()), open(f'op{i}.out').read())
  >             kinds[kind] = kinds.get(kind, 0) + 1
  >             for e in err: print(f'誤り op{i}.kel: {e}\n{open(f"op{i}.kel").read()}', file=sys.stderr)
  >             bad += len(err)
  >         print(f'操作節の誤り {bad} 件(' + '、'.join(f'{k} {v}' for k, v in sorted(kinds.items())) + ')')
  >         return
  >     cs = cases(seed, n)
  >     if cmd == 'gen':
  >         print(DECLS, end='')
  >         for i, (t, c) in enumerate(cs): print(f'{head(i, t)}\n{clauses(c)}\n}}')
  >         return
  >     rep = read_report(open(argv[3]).read(), n)
  >     if cmd == 'same':
  >         # 反例の節を足した関数の型が、足す前と同じであることと、足した節に到達できることを確かめる。
  >         # 反例はどの節にも一致しない値を表すので、足した節は冗長にならない。
  >         # 値を持たない部分のある型では、反例に当てはまる値がないことがあるので、到達は確かめない
  >         text = open(argv[4]).read()
  >         for line in text.splitlines():
  >             if line.startswith('!'): sys.exit('予期しない行: ' + line)
  >         after = read_report(text, n)
  >         tys = [{l[:l.index(' : ')]: l for l in s.splitlines() if l.startswith('f') and ' : ' in l} for s in (open(argv[3]).read(), text)]
  >         bad = 0
  >         for i, (t, c) in enumerate(cs):
  >             if rep[i][0] is None: continue
  >             if tys[0].get(f'f{i}') != tys[1].get(f'f{i}'):
  >                 bad += 1
  >                 print(f'誤り f{i}: 反例 {rep[i][0]} を節に足すと型が変わる\n{tys[0].get(f"f{i}")}\n{tys[1].get(f"f{i}")}', file=sys.stderr)
  >             if not EMPTY and len(c) in after[i][1]:
  >                 bad += 1
  >                 print(f'誤り f{i}: 反例 {rep[i][0]} を足した節に到達できない\n{clauses(c)}', file=sys.stderr)
  >         print(f'書き戻しの誤り {bad} 件')
  >         return
  >     probes = []
  >     bad = 0
  >     for i, (t, c) in enumerate([] if cmd == 'cx' else cs):
  >         err, vs = judge(t, c, rep[i][0], rep[i][1])
  >         for e in err: print(f'誤り f{i}: {e}\n{clauses(c)}', file=sys.stderr)
  >         bad += len(err)
  >         probes += [(i, v, b, chosen(c, v, b, t)) for v in vs for b in (False, True)]
  >     if cmd == 'cx':
  >         print(DECLS, end='')
  >         for i, (t, c) in enumerate(cs):
  >             if rep[i][0] is not None: print(f'{head(i, t)}\n{clauses(c)}\n  case {rep[i][0]} => {len(c)}\n}}')
  >         return
  >     if cmd == 'plan':
  >         # 最後に、どの値も受け取る節 -1 を足して、どの節にも一致しないことを値で表す
  >         print(DECLS, end='')
  >         for i, (t, c) in enumerate(cs):
  >             print(f'{head(i, t)}\n{clauses(c)}\n  case _ => -1\n}}')
  >         for i, v, b, _ in probes: print(f'echoln(show(f{i}({show_val(v, cs[i][0])}, {str(b).lower()})))')
  >         return
  >     got = [l for l in open(argv[4]).read().split('\n') if l and not l.startswith('⚠')]
  >     if len(got) != len(probes): sys.exit(f'出力は {len(probes)} 行のはずが {len(got)} 行')
  >     for (i, v, b, want), g in zip(probes, got):
  >         if int(g) != want:
  >             bad += 1
  >             print(f'誤り f{i}: {show_val(v, cs[i][0])} は節 {want} のはずが {g}', file=sys.stderr)
  >     print(f'警告の誤り {bad} 件')
  > 
  > main(sys.argv[1:])
  > PY
  $ python3 oracle.py gen 7 60 > warn.kel
  $ diktor --type-check warn.kel > warn.out
  $ python3 oracle.py plan 7 60 warn.out > run.kel
  $ diktor run.kel > run.out 2> /dev/null
  $ python3 oracle.py check 7 60 warn.out run.out
  警告の誤り 0 件

反例を最後の節として足したプログラムも、型検査に通る。
節を足しても関数の型は変わらず、足した節は到達不能と報告されない:

  $ python3 oracle.py cx 7 60 warn.out > cx.kel
  $ diktor --type-check cx.kel > cx.out
  $ grep -c '^let' cx.kel
  33
  $ python3 oracle.py same 7 60 warn.out cx.out
  書き戻しの誤り 0 件

Never を含む型、1 引数の newtype の入れ子、行の引数を持つ newtype でも、同じことを確かめる。
節が 1 つの match では、照合する型が値を持たなければ、警告が 1 つも出ないことも確かめる。
ほかの場合は、値を持たない部分があれば、反例に当てはまる値がなくてもよく、
値を持たない部分のために到達できない節は、報告しなくてもよい(§11.2)とする:

  $ python3 oracle.py gen 2 80 never > warn.kel
  $ diktor --type-check warn.kel > warn.out
  $ python3 oracle.py plan 2 80 warn.out never > run.kel
  $ diktor run.kel > run.out 2> /dev/null
  $ python3 oracle.py check 2 80 warn.out run.out never
  警告の誤り 0 件
  $ python3 oracle.py cx 2 80 warn.out never > cx.kel
  $ diktor --type-check cx.kel > cx.out
  $ grep -c '^let' cx.kel
  25
  $ python3 oracle.py same 2 80 warn.out cx.out never
  書き戻しの誤り 0 件

行の末尾が開いたレコードを、最上位、タプルの要素、ヴァリアントのペイロードの位置に含む型でも、
示された反例を節として足した関数が型検査に通り、元の型を保つ。
行変数は注釈で固定してあるので、反例がタプルの記法で行を閉じれば、型エラーになる:

  $ python3 oracle.py gen 5 80 open > warn.kel
  $ diktor --type-check warn.kel > warn.out
  $ python3 oracle.py cx 5 80 warn.out open > cx.kel
  $ diktor --type-check cx.kel > cx.out
  $ grep -c '^let' cx.kel
  35
  $ python3 oracle.py same 5 80 warn.out cx.out open
  書き戻しの誤り 0 件

同じ形の型で、関数の引数に型の注釈を書かない。
引数の型は節のパターンから決まり、レコードのパターンを書いた位置の行は開いている。
反例がタプルの記法で行を閉じれば、節を足した関数は型検査に通ったまま、型が狭まる。
示された反例を節として足しても、関数の型は変わらない:

  $ python3 oracle.py gen 5 80 free > warn.kel
  $ diktor --type-check warn.kel > warn.out
  $ python3 oracle.py cx 5 80 warn.out free > cx.kel
  $ diktor --type-check cx.kel > cx.out
  $ grep -c '^let' cx.kel
  36
  $ python3 oracle.py same 5 80 warn.out cx.out free
  書き戻しの誤り 0 件

操作節が、ガードがなく、どんな引数にも一致する節かどうかは、その節だけを持つ match が網羅的かどうかで決まる(§13.4)。
Never を含む型と 1 引数の newtype の入れ子から、節が 1 つの match と、
同じ型を引数に取る操作に同じパターンの操作節を 1 つ書いたハンドラを作る。ハンドラは 1 つずつ別のファイルに書く。
ガードのない操作節では、ハンドラが受理されることと、同じ節の match に網羅漏れの警告がないことが、合うことを確かめる。
ガードのある節だけのハンドラは、拒否される。
引数の型が値を持たなければ受理され、値を持たない部分のない型では、節がどの値にも一致するときだけ受理されることも、
値の集まりから確かめる。
値を持つ型に値を持たない部分があるときは、match の反例に当てはまる値がなくてもよい(§11.2)ので、
どの値にも一致する節が受理されるかどうかは問わず、一致しない値のある節が拒否されることと、警告と合うことを見る:

  $ python3 oracle.py ops 2 80 never
  $ diktor --type-check opm.kel > opm.out
  $ for f in op[0-9]*.kel; do
  >   diktor --type-check $f > ${f%.kel}.out 2>&1
  >   echo $? > ${f%.kel}.code
  > done
  $ python3 oracle.py opcheck 2 80 opm.out never
  操作節の誤り 0 件(ガード 12、値を持たない型 30、値を持たない部分のある型 19、値を持たない部分のない型 19)
