型の式を、同じ型に展開される型エイリアスの使用に置き換えても、同じ結果になる(LangSpec §18.4)。

alias.py は、決まった乱数の種から例を作り、型を展開した形で書いたプログラムと、エイリアスを使うプログラムの組を書く。
置き換えるのは、引数、返り値、newtype のフィールド、値束縛の注釈の型、エフェクト行、Heap と Ref、
型宣言の中でヴァリアントとレコードに渡す行、型構成子と型エイリアスへの行の型引数である。
エイリアスのパラメータのうち、エフェクト行、リージョン、データの行を受けるものには、カインドの注釈を書く。
リージョンに展開されるエイリアスは書けないので、Heap と Ref の第 1 引数は、エイリアスのパラメータで渡す。
§18.4 が除く位置は使わず、矢印の @ はすべて書く。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > alias.py <<'PY'
  > # 型の部分式を型エイリアスに置き換えたプログラムと、展開した形で書いたプログラムの組を作る。
  > #   alias.py same SEED N   N 個の例を持つ組 full.kel と alias.kel を書く。どちらも受理される
  > #   alias.py deny SEED N   1 個の誤りを持つ組 N 個を、deny0f.kel、deny0a.kel、… に書く。どれも拒否される
  > # 同じ SEED と N からは、いつも同じプログラムができる(乱数は自前の線形合同法)。
  > import sys
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  > 
  > # 宣言したエイリアスを貯める。full.kel にも同じ宣言を書き、使わないまま残す
  > class Decls:
  >     def __init__(self): self.out, self.n = [], 0
  >     def add(self, params, body, kind=''):
  >         self.n += 1
  >         name = f'T{self.n}'
  >         self.out.append(f'type {name}{params}{kind} = {body}')
  >         return name
  > 
  > # 型を、(展開した形, エイリアスを使う形, 値, 値の表示を作る式) の組で返す
  > def ty(r, d, depth):
  >     k = r.below(8) if depth else r.below(3)
  >     if k == 0: f, a, v, s = 'Int32', 'Int32', str(r.below(90)), 'show(@)'
  >     elif k == 1: f, a, v, s = 'String', 'String', f'"s{r.below(90)}"', '@'
  >     elif k == 2: f, a, v, s = 'Boolean', 'Boolean', r.pick(['true', 'false']), 'show(@)'
  >     else:
  >         f1, a1, v1, s1 = ty(r, d, depth - 1)
  >         f2, a2, v2, s2 = ty(r, d, depth - 1)
  >         p1, p2 = s1.replace('@', 'x'), s2.replace('@', 'y')
  >         if k == 3: f, a, v, s = f'({f1}, {f2})', f'({a1}, {a2})', f'({v1}, {v2})', f'(@ match {{ case (x, y) => {p1} + {p2} }})'
  >         elif k == 4:
  >             f, a, v = f'{{a: {f1}, b: {f2}}}', f'{{a: {a1}, b: {a2}}}', f'{{a = {v1}, b = {v2}}}'
  >             s = f'(@ match {{ case {{a = x, b = y}} => {p1} + {p2} }})'
  >         elif k == 5:
  >             f, a, v = f'Option[{f1}]', f'Option[{a1}]', r.pick([f'Some({v1})', 'None'])
  >             s = f'(@ match {{ case Some(x) => {p1} case None => "n" }})'
  >         elif k == 6:
  >             f, a, v = f'#A({f1}) | #B', f'#A({a1}) | #B', r.pick([f'#A({v1})', '#B'])
  >             s = f'(@ match {{ case #A(x) => {p1} case #B => "b" }})'
  >         else: f, a, v, s = f'(({f1}) => {f1} @ {{}})', f'(({a1}) => {a1} @ {{}})', 'fn(z) => z', f'({{ let x = @({v1}); {p1} }})'
  >     c = r.below(5)
  >     if c == 0: a = d.add('', a)
  >     elif c == 1: a = f'Id[{a}]'
  >     elif c == 2 and f.startswith('Option['): a = f'Op[{a[7:-1]}]'
  >     elif c == 3 and not f.startswith('#A'): a = d.add('[X]', 'X') + f'[{a}]'
  >     # ヴァリアントを、区切りのある位置にだけ置けるように、括弧で包む
  >     if a.startswith('#A'): a = f'({a})'
  >     if f.startswith('#A'): f = f'({f})'
  >     return f, a, v, s
  > 
  > PRE = '''type Id[A] = A
  > type Op[A] = Option[A]
  > effect E = { e: () => Int32 }
  > effect F = { f: () => Int32 }
  > '''
  > 
  > # 値の型: 引数、返り値、newtype のフィールド、値束縛とブロックの中の注釈
  > def values(r, d, i):
  >     f, a, v, s = ty(r, d, 3)
  >     g, b, w, t = ty(r, d, 2)
  >     put = lambda x, y: (f'newtype N{i} = N{i}({x}, {y})\n'
  >                         f'let f{i}(p: {x}, q: {y}): ({y}, {x}) = {{ let z: {x} = p; (q, z) }}\n'
  >                         f'let v{i}: {x} = {v}\n'
  >                         f'let u{i} = f{i}(v{i}, {w}) match {{ case (y, x) => N{i}(x, y) }}\n'
  >                         f'echoln(u{i} match {{ case N{i}(x, y) => {s.replace("@", "x")} + " " + {t.replace("@", "y")} }})\n')
  >     return put(f, g), put(a, b)
  > 
  > # エフェクト行: 閉じた行、行を受け取るエイリアス、矢印の @ の右
  > def rows(r, d, i):
  >     es = r.pick([['E'], ['F'], ['E', 'F']])
  >     row = '{' + ', '.join(es) + '}'
  >     o = d.add('', row, ': EffectRow')
  >     w = d.add('[R: EffectRow]', '{' + ', '.join(es) + ' extends R}', ': EffectRow')
  >     fn = d.add('[R: EffectRow]', '() => Int32 @ R')
  >     call = ' + '.join(f'perform {e}.{e.lower()}()' for e in es)
  >     def handled(x):
  >         for k, e in enumerate(es): x = f'({x} handle {{ case {e}.{e.lower()}() => resume({i + k + 1}) }})'
  >         return x
  >     put = lambda closed, opened, arrow: (
  >         f'newtype Cb{i}[R: EffectRow] = Cb{i}({arrow})\n'
  >         f'let h{i}(): Int32 @ {closed} = {call}\n'
  >         f'let k{i}[R](g: () => Int32 @ {opened}): Int32 @ R = {handled("g()")}\n'
  >         f'let m{i}[R](c: Cb{i}[R]): Int32 @ R = c match {{ case Cb{i}(g) => g() }}\n'
  >         f'echoln(show(k{i}(h{i}) + {handled(f"m{i}(Cb{i}(h{i}))")}))\n')
  >     return (put(row, '{' + ', '.join(es) + ' extends R}', '() => Int32 @ R'),
  >             put(o, f'{w}[R]', f'{fn}[R]'))
  > 
  > # Heap と Ref のリージョン
  > def heaps(r, d, i):
  >     hp = d.add('[H: Region]', 'Heap[H]', ': EffectRow')
  >     rf = d.add('[H: Region, A]', 'Ref[H, A]')
  >     n = r.below(50)
  >     put = lambda ref, heap: (
  >         f'let rd{i}[h](c: {ref}): Int32 @ {heap} = {{ Ref.set(c, Ref.get(c) + 1); Ref.get(c) }}\n'
  >         f'echoln(show(run h {{ rd{i}(Ref.new({n})) }}))\n')
  >     return put('Ref[h, Int32]', r.pick(['Heap[h]', '{Heap[h]}'])), put(*r.pick(
  >         [(f'{rf}[h, Int32]', f'{hp}[h]'), ('Ref[h, Id[Int32]]', f'{hp}[h]'), (f'{rf}[h, Int32]', '{Heap[h]}')]))
  > 
  > # レコードの行とヴァリアントの行。extends の右、ヴァリアント型の末尾、行のパラメータへの型引数に、エイリアスを書く。
  > # newtype の NR と NV は、行のパラメータへの型引数を取る。AR と AV は、それを包む型エイリアスである
  > def opens(r, d, i):
  >     rec, var = d.add('[R: RecordRow]', '{extends R}'), d.add('[Q: VariantRow]', '#B | Q')
  >     crec, cvar = d.add('', '{x: Int32, y: String}'), d.add('', '#C | #D(Int32)')
  >     prec = d.add('[A, R: RecordRow]', '{x: A, y: String extends R}')
  >     put = lambda x, y, cr, cv, pr: (
  >                      f'type V{i}[Q: VariantRow] = #A | {y}\ntype S{i}[R: RecordRow] = {{a: Int32 extends {x}}}\n'
  >                      f'newtype NR{i}[R: RecordRow] = NR{i}({{a: Int32 extends R}})\nnewtype NV{i}[Q: VariantRow] = NV{i}(#A | Q)\n'
  >                      f'type AR{i}[R: RecordRow] = NR{i}[R]\ntype AV{i}[Q: VariantRow] = NV{i}[Q]\n'
  >                      f'let o{i}[Q, R](v: V{i}[Q], s: S{i}[R]): Int32 = s.a\n'
  >                      f'let c{i}(v: V{i}[{{}}], s: S{i}[{{}}]): Int32 = s.a + (v match {{ case #A => {i}\n case #B => 0 }})\n'
  >                      f'let n{i}(r: AR{i}[{cr}], v: AV{i}[{cv}]): String = (r match {{ case NR{i}(p) => p.y }}) + show(v match {{ case NV{i}(#A) => 1\n case NV{i}(#C) => 2\n case NV{i}(#D(k)) => k }})\n'
  >                      f'let m{i}[Q, R](r: NR{i}[{pr}], v: NV{i}[{y}], w: AR{i}[{x}]): Int32 = r match {{ case NR{i}(p) => p.x }}\n'
  >                      f'echoln(show(c{i}(#A, {{a = 1}}) + m{i}(NR{i}({{a = 1, x = 2, y = "s", z = 3}}), NV{i}(#A), NR{i}({{a = 1, z = 2}}))) + n{i}(NR{i}({{a = 1, x = 2, y = "s"}}), NV{i}(#D({i}))))\n')
  >     return (put('R', '#B | Q', '{x: Int32, y: String}', '#C | #D(Int32)', '{x: Int32, y: String extends R}'),
  >             put(f'{rec}[R]', f'{var}[Q]', crec, cvar, f'{prec}[Int32, R]'))
  > 
  > def deny(r, i):
  >     e = r.pick(['Print', 'Console', 'E', 'E, Print'])
  >     al = r.pick([('type O: EffectRow = {%s}\n' % e, 'O'), ('type O[R: EffectRow]: EffectRow = {%s extends R}\n' % e, 'O[{}]'),
  >                  ('module M { pub type O: EffectRow = {%s} }\n' % e, 'M.O')])
  >     x = r.pick(['let f(x: #A | ROW): Int32 = 1', 'let f(x: {a: Int32 extends ROW}): Int32 = x.a', 'type V = #A | #B(Int32) | ROW',
  >                 'newtype N = N({a: Int32, b: Int32 extends ROW})', 'let f(g: () => Unit @ Heap[ROW]): Int32 = 1',
  >                 'let f(x: Option[{a: Int32 extends ROW}]): Int32 = 1'])
  >     # 展開した形にも同じ宣言を書く
  >     return al[0] + x.replace('ROW', '{%s}' % e) + '\n', al[0] + x.replace('ROW', al[1]) + '\n'
  > 
  > mode, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
  > r = Rng(seed)
  > if mode == 'same':
  >     d = Decls()
  >     cs = [r.pick([values, values, values, rows, heaps, opens])(r, d, i) for i in range(n)]
  >     for name, k in (('full.kel', 0), ('alias.kel', 1)):
  >         open(name, 'w').write(PRE + '\n'.join(d.out) + '\n' + ''.join(c[k] for c in cs))
  > else:
  >     for i in range(n):
  >         f, a = deny(r, i)
  >         open(f'deny{i}f.kel', 'w').write('effect E = { e: () => Int32 }\n' + f)
  >         open(f'deny{i}a.kel', 'w').write('effect E = { e: () => Int32 }\n' + a)
  > PY

どちらのプログラムも受理され、同じ出力になる:

  $ for s in 1 2 3 4; do
  >   python3 alias.py same $s 40
  >   for f in full alias; do diktor $f.kel > $f.out 2>&1 || { echo "種 $s: $f.kel で失敗した"; cat $f.out; }; done
  >   cmp full.out alias.out
  >   echo "種 $s: $(grep -c . full.out) 行"
  > done
  種 1: 40 行
  種 2: 40 行
  種 3: 40 行
  種 4: 40 行

ヴァリアント型の要素、レコード型の extends の右、Heap の引数に、空でないエフェクト行は書けない。
エイリアスで書いても、展開した形で書いても、型エラーになる(§3.3、§14.1)。
この位置は §18.4 から除かれていて、診断の文言は 2 つの形で違う:

  $ python3 alias.py deny 1 16
  $ for i in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
  >   for k in f a; do diktor --type-check deny$i$k.kel > deny.out 2>&1; echo "$k: 終了コード $?、型エラー $(grep -c 型エラー deny.out) 件"; done
  > done | sort | uniq -c | sed 's/^ *//'
  16 a: 終了コード 1、型エラー 1 件
  16 f: 終了コード 1、型エラー 1 件
