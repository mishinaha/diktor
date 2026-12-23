型検査器が束縛の型として表示した型は、注釈に書き戻せる。書き戻した注釈は受理され、同じ型として表示される。

back.py は、決まった乱数の種から型を作り、それを引数の注釈に書いたプログラムと、期待する表示を書く。
続けて、型検査器の表示から型を取り出し、その型を注釈に書いたプログラムを作る。
作る型には、RecordRow、VariantRow、EffectRow のパラメータへの型引数、型エイリアス、タプル型、矢印、
module の中の型、相互再帰の newtype が入る。
宣言には、型変数の名前の候補と同じ綴りの型(A、A1、F、module Mo の中の C)、型エイリアス(B)、
エフェクト(R1)も入れる。型変数の表示名はこれらの綴りを避けるので(LangSpec §3.2)、
表示に現れる A は newtype の A を指す。

次の型は書き戻せないか、書き戻すと別の表示になるので、作らない:

- 弱い型変数やスコーレム定数を含む型と、空のヴァリアント型。どれもソースに書けない。
- 宣言の位置から見えない型と、宣言したファイルを添えて表示する型。
- 1 回しか現れない行変数を @ の右に持つ矢印。表示は @ を省き、注釈で省いた @ は {} と読まれる(§13.1)。
- 型引数を付けない型構成子の名前を含む型。ソースの型引数に書けない(§3.2)。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > back.py <<'PY'
  > # 型を注釈に書き、表示を注釈に書き戻すプログラムを作る。
  > #   back.py write SEED N   N 個の型を引数の注釈に書いた write.kel と、期待する表示 want.txt を書く
  > #   back.py back FILE      FILE にある表示から型を取り出し、それを引数の注釈に書いた back.kel を書く
  > #   back.py same           write.kel の関数と back.kel の関数が互いを呼ぶプログラム same.kel を書く
  > # write は、作った型の数と、空でない行の型引数を含む型の数を表示する。
  > # 同じ SEED と N からは、いつも同じプログラムができる(乱数は自前の線形合同法)。
  > import re, sys
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  > 
  > DECLS = '''newtype Nr[R: RecordRow] = MkNr({k: Int32 extends R})
  > newtype Vr[Q: VariantRow] = MkVr(#K | Q)
  > newtype Cb[E: EffectRow] = MkCb(() => Int32 @ E)
  > newtype Mix[X, R: RecordRow, Q: VariantRow, E: EffectRow] = MkMix(X, {k: X extends R}, #K(X) | Q, () => X @ E)
  > newtype Ma[R: RecordRow] = MaNil | MkMa({a: Int32 extends R}, Mb[R])
  > newtype Mb[R: RecordRow] = MkMb(Ma[R], Nr[R])
  > module Mo {
  >   pub newtype In[R: RecordRow, Q: VariantRow] = MkIn({k: Int32 extends R}, #K | Q)
  >   pub type Al[R: RecordRow] = In[{m: Int32 extends R}, #M]
  >   pub newtype C = MkC
  > }
  > effect Tick = { tick: () => Int32 }
  > type ANr[R: RecordRow] = Nr[R]
  > type AANr[R: RecordRow] = ANr[R]
  > type AVr[Q: VariantRow] = Vr[Q]
  > type Ext[X, R: RecordRow] = {x: X extends R}
  > type Var[X, Q: VariantRow] = #X(X) | Q
  > type Pre[X, R: RecordRow] = Nr[{t: X, u: String extends R}]
  > type Pt = {x: Int32, y: Int32}
  > type Ab = #A | #B(Int32)
  > type Pair[X] = (X, String)
  > type Emp = {}
  > newtype A = MkA
  > type B = Int32
  > newtype A1 = MkA1
  > newtype F[X] = MkF(X)
  > effect R1 = { r1: () => Int32 }
  > '''
  > # newtype のパラメータのカインド。DECLS の宣言から読む
  > WORDS = {'RecordRow': 'P', 'VariantRow': 'Q', 'EffectRow': 'E', '': 'T'}
  > KINDS = {('Mo.' if m[1] else '') + m[2]: [WORDS[(p.split(': ') + [''])[1]] for p in m[3].split(', ')]
  >          for m in re.finditer(r'^( *)(?:pub )?newtype (\w+)\[([^\]]*)\]', DECLS, re.M)}
  > # 型変数の名前に使わない綴り。DECLS が宣言する型、型エイリアス、エフェクトの名前と、型を持つ module の名前である
  > TAKEN = set(re.findall(r'^ *(?:pub )?(?:newtype|type|effect|module) (\w+)', DECLS, re.M))
  > 
  > # 型変数の i 番目の候補。q は T が Type、F が型構成子、R が行、H がリージョンである
  > def candidate(q, i):
  >     if q == 'R': return f'R{i + 1}'
  >     pool = {'T': 'ABCDE', 'F': 'FGH', 'H': 'h'}[q]
  >     return pool[i % len(pool)] + (str(i // len(pool)) if i >= len(pool) else '')
  > 
  > # 型は、(書く形, 期待する表示) の組である。型変数は、カインドの文字と番号で @T0@ のように書き、make が名前を付ける。
  > # 文字は T が Type、P が RecordRow、Q が VariantRow、E が EffectRow、H が Region、F が型構成子である
  > class Gen:
  >     def __init__(self, r): self.r = r
  >     def chance(self, k): return self.r.below(100) < k
  >     def join(self, fmt, *xs): return fmt.format(*(x[0] for x in xs)), fmt.format(*(x[1] for x in xs))
  >     def fresh(self, k):
  >         v = f'@{k}{self.r.below(3)}@'
  >         return v, v
  > 
  >     def ty(self, d):
  >         if d <= 0 or self.chance(12):
  >             return self.r.pick([('Int32',) * 2, ('String',) * 2, ('{}',) * 2, ('Unit', '{}'), self.fresh('T'), self.fresh('T'),
  >                                 self.fresh('T'), ('A',) * 2, ('B', 'Int32'), ('A1',) * 2, ('Mo.C',) * 2])
  >         return self.r.pick([self.con] * 7 + [self.arrow, self.arrow, self.rec, self.var, self.tup, self.alias, self.std])(d - 1)
  >     def fields(self, d):
  >         xs = [self.join(self.r.pick('abxt') + ': {0}', self.ty(d)) for _ in range(1 + self.r.below(3))]
  >         return ', '.join(x[0] for x in xs), ', '.join(x[1] for x in xs)
  >     # 引数が {} のケースは、引数のないケースと同じ型である
  >     def case(self, l, x): return self.join(l + '({0})', x) if x[1] != '{}' else (f'{l}({x[0]})', l)
  >     def cases(self, d):
  >         xs = []
  >         for _ in range(1 + self.r.below(3)):
  >             l = self.r.pick(['#A', '#B', '#Heap', '#Print'])
  >             xs.append(self.case(l, self.ty(d)) if self.chance(50) else (l, l))
  >         return ' | '.join(x[0] for x in xs), ' | '.join(x[1] for x in xs)
  >     def rec(self, d):
  >         if self.chance(10): return self.join('{{extends {0}}}', self.fresh('P'))
  >         return self.fielded(d)
  >     def fielded(self, d):
  >         return self.join('{{{0} extends {1}}}', self.fields(d), self.fresh('P')) if self.chance(50) else self.join('{{{0}}}', self.fields(d))
  >     def var(self, d): return self.join('{0} | {1}', self.cases(d), self.fresh('Q')) if self.chance(50) else self.cases(d)
  >     def tup(self, d):
  >         if self.chance(33): return self.join('({0},)', self.ty(d))
  >         return self.join(self.r.pick(['({0}, {1})', '({0}, {1}, {0})']), self.ty(d), self.ty(d))
  >     def std(self, d):
  >         return self.join(self.r.pick(['Option[{0}]', 'List[{0}]', 'Ref[{1}, {0}]', '{2}[{0}]']), self.ty(d), self.fresh('H'), self.fresh('F'))
  >     def arrow(self, d):
  >         ps = [self.ty(d) for _ in range(self.r.below(3))]
  >         r, e = self.ty(d), self.arg('E', d)
  >         # 返り値の矢印は、@ を外側の矢印に付けるために括弧で囲む
  >         if self.top_arrow(r[1]): r = self.join('({0})', r)
  >         return tuple(f'({", ".join(p[i] for p in ps)}) => {r[i]} @ {e[i]}' for i in (0, 1))
  >     def top_arrow(self, t):
  >         d = 0
  >         for k, c in enumerate(t):
  >             d += (c in '([{') - (c in ')]}')
  >             if d == 0 and t.startswith(' => ', k + 1): return True
  >         return False
  > 
  >     # カインド k のパラメータへの型引数
  >     def arg(self, k, d):
  >         n = self.r.below(100)
  >         if k == 'T': return self.ty(d)
  >         if n < 15: return self.fresh(k)
  >         if k == 'P':
  >             if n < 25: return self.r.pick(['{}', 'Emp', '()', 'Unit', '{extends {}}']), '{}'
  >             if n < 30:
  >                 v = self.fresh('P')
  >                 return '{extends ' + v[0] + '}', v[1]
  >             if n < 45: return self.tup(d)
  >             if n < 52: return self.r.pick(['Pt', '{extends Pt}']), '{x: Int32, y: Int32}'
  >             if n < 60:
  >                 x, p = self.ty(d), self.fresh('P')
  >                 return f'Ext[{x[0]}, {p[0]}]', f'{{x: {x[1]} extends {p[1]}}}'
  >             if n < 66:
  >                 x = self.ty(d)
  >                 return f'Pair[{x[0]}]', f'({x[1]}, String)'
  >             return self.fielded(d)
  >         if k == 'Q':
  >             if n < 25: return self.r.pick(['{}', '()']), '{}'
  >             if n < 35: return 'Ab', '#A | #B(Int32)'
  >             if n < 45:
  >                 x, q = self.ty(d), self.fresh('Q')
  >                 return f'Var[{x[0]}, {q[0]}]', f'{self.case("#X", x)[1]} | {q[1]}'
  >             return self.var(d)
  >         if n < 40: return self.fresh('E')
  >         return self.r.pick([('{}',) * 2, ('{Tick}',) * 2, self.join('{{Print, Tick extends {0}}}', self.fresh('E')),
  >                             self.join('{{Heap[{0}]}}', self.fresh('H')), ('{R1}',) * 2,
  >                             self.join('{{R1, Tick extends {0}}}', self.fresh('E'))])
  >     def con(self, d):
  >         c = self.r.pick(list(KINDS) + ['Nr', 'Vr'])
  >         xs = [self.arg(k, d) for k in KINDS[c]]
  >         # データの行のパラメータに、空でも行変数だけでもない行を渡したことを記録する
  >         self.rows |= any(k in 'PQ' and x[1] != '{}' and x[1][0] != '@' for k, x in zip(KINDS[c], xs))
  >         return tuple(c + '[' + ', '.join(x[i] for x in xs) + ']' for i in (0, 1))
  >     def alias(self, d):
  >         c = self.r.pick(['ANr', 'AANr', 'AVr', 'Pre', 'Mo.Al'])
  >         if c in ('ANr', 'AANr', 'AVr'):
  >             k = 'Q' if c == 'AVr' else 'P'
  >             a = self.arg(k, d)
  >             self.rows |= a[1] != '{}' and a[1][0] != '@'
  >             return f'{c}[{a[0]}]', f'{"Vr" if k == "Q" else "Nr"}[{a[1]}]'
  >         self.rows = True
  >         p = self.fresh('P')
  >         if c == 'Mo.Al': return f'Mo.Al[{p[0]}]', f'Mo.In[{{m: Int32 extends {p[1]}}}, #M]'
  >         x = self.ty(d)
  >         return f'Pre[{x[0]}, {p[0]}]', f'Nr[{{t: {x[1]}, u: String extends {p[1]}}}]'
  > 
  >     # 型を 1 つ作り、(型パラメータの並び, 書く形, 期待する表示, 空でない行の型引数を含むか) を返す
  >     def make(self):
  >         self.rows = False
  >         w, s = self.ty(2 + self.r.below(3))
  >         # @ の右に 1 回だけ現れる行変数は {} に替える
  >         for v in set(re.findall(r'@E\d@', s)):
  >             if s.count(v) == 1: w, s = w.replace(f'@ {v}', '@ {}'), s.replace(f'@ {v}', '@ {}')
  >         n, names = {}, {}
  >         for v in re.findall(r'@[TPQEHF]\d@', s):
  >             if v in names: continue
  >             q = 'R' if v[1] in 'PQE' else v[1]
  >             # 候補を前から見て、宣言された綴りを飛ばす。飛ばした番号は使わない
  >             while True:
  >                 i = n[q] = n.get(q, -1) + 1
  >                 if candidate(q, i) not in TAKEN: break
  >             names[v] = candidate(q, i)
  >         put = lambda t: re.sub(r'@[TPQEHF]\d@', lambda m: names[m[0]], t)
  >         return binders(names.values()), put(w), put(s), self.rows
  > 
  > def binders(vs):
  >     vs = [v + '[_]' if v[0] in 'FGH' else v for v in vs]
  >     return '[' + ', '.join(vs) + ']' if vs else ''
  > 
  > # 表示した型 t に現れる型変数の名前を、現れた順に返す。ラベルと、module の中の名前と、宣言された名前は除く
  > def tyvars(t):
  >     return dict.fromkeys(v for v in re.findall(r'(?<![#.\w])(?:[A-H]\d*|R\d+|h\d*)(?![\w.]|: )', t) if v not in TAKEN)
  > 
  > def program(name, xs):
  >     with open(name, 'w') as f:
  >         f.write(DECLS + ''.join(f'let q{i}{v}(q: {t}): Int32 = 1\n' for i, (v, t) in enumerate(xs)))
  > 
  > if sys.argv[1] == 'write':
  >     g, seen, xs = Gen(Rng(int(sys.argv[2]))), set(), []
  >     while len(xs) < int(sys.argv[3]):
  >         x = g.make()
  >         if x[1] not in seen and len(x[1]) < 400:
  >             seen.add(x[1])
  >             xs.append(x)
  >     program('write.kel', [x[:2] for x in xs])
  >     with open('want.txt', 'w') as f: f.write(''.join(f'q{i} : ({x[2]}) => Int32\n' for i, x in enumerate(xs)))
  >     print(f'型 {len(xs)} 個、空でない行の型引数を含む型 {sum(x[3] for x in xs)} 個')
  > elif sys.argv[1] == 'back':
  >     ts = [re.fullmatch(r'q\d+ : \((.*)\) => Int32', l)[1] for l in open(sys.argv[2]).read().splitlines()]
  >     program('back.kel', [(binders(tyvars(t)), t) for t in ts])
  > else:
  >     # 元の関数 w_i と書き戻した関数 b_i を並べ、元の型の引数で b_i を呼ぶ s_i と、書き戻した型の引数で w_i を呼ぶ t_i を足す。
  >     # 束縛子の型変数は本体の中で固定されるので、2 つの型が同じ引数を受け取れなければ、どちらかが型エラーになる
  >     pat = re.compile(r'let q(\d+)(\[.*?\])?\(q: (.*)\): Int32 = 1')
  >     qs = [[pat.fullmatch(l) for l in open(name).read().splitlines() if l.startswith('let q')] for name in ('write.kel', 'back.kel')]
  >     assert len(qs[0]) == len(qs[1])
  >     with open('same.kel', 'w') as f:
  >         f.write(DECLS)
  >         for x, y in zip(*qs):
  >             i, xv, yv = x[1], x[2] or '', y[2] or ''
  >             f.write(f'let w{i}{xv}(q: {x[3]}): Int32 = 1\nlet b{i}{yv}(q: {y[3]}): Int32 = 1\n')
  >             f.write(f'let s{i}{xv}(q: {x[3]}): Int32 = b{i}(q)\nlet t{i}{yv}(q: {y[3]}): Int32 = w{i}(q)\n')
  > PY

書いた型の表示は期待と一致し(want.txt)、表示を書き戻したプログラムの表示は、元の表示と一致する。
書き戻した型は、元の型と同じ引数を受け取る。元の関数と書き戻した関数が互いを呼ぶプログラム(same.kel)が受理される:

  $ for s in 1 2 3 4; do
  >   echo "種 $s: $(python3 back.py write $s 700)"
  >   diktor --type-check write.kel > shown.txt 2>&1 || { echo "作った型が拒否された"; grep 型エラー shown.txt; }
  >   diff want.txt shown.txt
  >   python3 back.py back shown.txt
  >   diktor --type-check back.kel > again.txt 2>&1 || { echo "書き戻した型が拒否された"; grep 型エラー again.txt; }
  >   diff shown.txt again.txt
  >   python3 back.py same
  >   diktor --type-check same.kel > same.txt 2>&1 || { echo "元の型と書き戻した型が、同じ引数を受け取らない"; grep 型エラー same.txt; }
  >   echo "互いを呼ぶ関数 $(grep -c '^[st][0-9]* : ' same.txt) 個"
  > done
  種 1: 型 700 個、空でない行の型引数を含む型 515 個
  互いを呼ぶ関数 1400 個
  種 2: 型 700 個、空でない行の型引数を含む型 490 個
  互いを呼ぶ関数 1400 個
  種 3: 型 700 個、空でない行の型引数を含む型 500 個
  互いを呼ぶ関数 1400 個
  種 4: 型 700 個、空でない行の型引数を含む型 500 個
  互いを呼ぶ関数 1400 個
