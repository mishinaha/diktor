型注釈のラベルの順序だけが違うプログラムは、同じ結果になる(LangSpec §18.3)。

labels.py は、決まった乱数の種から例を作り、それぞれについて、型注釈、宣言、パターンのラベルの順序を変えたプログラムを書く。
例には、型変数を 2 つ以上のフィールドで共有する型を返す関数の結果を、Eq か Show の制約の付いた関数に渡すもの、
型注釈の付いた値と式の値との比較、エフェクト行を書いたハンドラと newtype、
型構成子と型エイリアスへの、フィールドやケースを並べた型引数がある。
どの例も受理される形に作るので、すべて拒否する誤りも見つかる。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > labels.py <<'PY'
  > # 型注釈のラベルの順序だけが違うプログラムの組を作る。
  > #   labels.py SEED N K   N 個の例を持つプログラムを K 本、lab0.kel から書く
  > #   labels.py SEED N K refine   値を持たない型を絞り込むパターンの例を N 個持つプログラムを K 本、ref0.kel から書く。
  > #                               例ごとの出力の行を、台本が決めた数から計算して ref.exp に書く
  > # 同じ SEED と N からは、いつも同じプログラムができる(乱数は自前の線形合同法)。
  > import sys
  > 
  > class Rng:
  >     def __init__(self, seed): self.s = seed * 2654435761 + 1
  >     def below(self, n):
  >         self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
  >         return (self.s >> 33) % n
  >     def pick(self, xs): return xs[self.below(len(xs))]
  >     def shuffle(self, xs):
  >         xs = list(xs)
  >         for i in range(len(xs) - 1, 0, -1):
  >             j = self.below(i + 1)
  >             xs[i], xs[j] = xs[j], xs[i]
  >         return xs
  > 
  > # 共有する型変数の入る型(T を型変数に置き換える)と、その型の値(V を値に置き換える)
  > WRAP = [('T', 'V'), ('T', 'V'), ('Option[T]', 'Some(V)'), ('List[T]', 'Cons(V, Nil)'),
  >         ('(T, Int32)', '(V, 1)'), ('{q: T}', '{q = V}'), ('#P(T) | #Q', '#P(V)')]
  > # 型変数を決める型、その型にする前の値、その型の別の値、使うクラス
  > BASE = [('#A', '#A', '#A', 'Eq'), ('#A | #B', '#A', '#B', 'Eq'), ('{a: Int32}', '{a = 1}', '{a = 2}', 'Eq'),
  >         ('Option[#A]', 'Some(#A)', 'None', 'Eq'), ('Option[Int32]', 'pu(1)', 'None', 'Eq'),
  >         ('Option[Int32]', 'pu(1)', 'None', 'Show'), ('Boolean', 'true', 'false', 'Show')]
  > PRE = '''type class Pur[F[_]] { val pu[A]: (A) => F[A] }
  > type instance Pur[Option[_]] { let pu(x) = Some(x) }
  > effect A = { a: () => Int32 }
  > effect B = { b: () => Int32 }
  > effect C = { c: () => Int32 }
  > let id[T](x: T): T = x
  > '''
  > 
  > def record(fs): return '{' + ', '.join(f'{l}: {t}' for l, t in fs) + '}'
  > def variant(cs): return ' | '.join(f'#{l}({t})' for l, t in cs)
  > 
  > # dup の返り値の型は、型変数を 2 つ以上のフィールドで共有する。
  > # use の引数の型は、1 つのフィールドだけが具体的な型で、残りのフィールドが型変数を含む。
  > # dup の型変数は、その具体的な型との単一化で決まる
  > def shared(r, i):
  >     base, first, other, cls = r.pick(BASE)
  >     n = 2 + r.below(3)
  >     ls = r.shuffle('abcdxyz')[:n]
  >     # レコードとヴァリアントには Show のインスタンスがない
  >     ws = [r.pick(WRAP if cls == 'Eq' else WRAP[:4]) for _ in ls]
  >     fixed = r.below(n)
  >     put = lambda w, t: w[0].replace('T', t)
  >     dup = [(l, put(w, 'T')) for l, w in zip(ls, ws)]
  >     use = [(l, put(w, base if j == fixed else 'X')) for j, (l, w) in enumerate(zip(ls, ws))]
  >     o = ls[(fixed + 1) % n]
  >     if r.below(3) == 0:
  >         # ヴァリアント。値は最初のラベルで作る
  >         row = lambda p, fs: variant([(l.upper(), t) for l, t in p(fs)])
  >         v = '#' + ls[0].upper() + '(' + ws[0][1].replace('V', 'v') + ')'
  >         body = ' '.join(f'case #{l.upper()}(_) => "{l}"' for l in ls)
  >         return lambda p: (f'let use{i}[X: {cls}](p: {row(p, use)}): String = p match {{ {body} }}\n'
  >                           f'let dup{i}[T](v: T): {row(p, dup)} = {v}\n'
  >                           f'echoln(use{i}(dup{i}({first})))\n')
  >     vs = ', '.join(f'{l} = {w[1].replace("V", "v")}' for l, w in zip(ls, ws))
  >     body = f'show(p.{o} == q.{o})' if cls == 'Eq' else f'show(p.{o})'
  >     return lambda p: (f'let use{i}[X: {cls}](p: {record(p(use))}, q: {record(p(use))}): String = {body}\n'
  >                       f'let dup{i}[T](v: T): {record(p(dup))} = {{{vs}}}\n'
  >                       f'echoln(use{i}(dup{i}({first}), dup{i}({first})))\n'
  >                       f'echoln(use{i}(dup{i}({first}), dup{i}({other})))\n')
  > 
  > # 比較の相手の型注釈、レコードのパターン、値束縛の注釈
  > def compare(r, i):
  >     ls = r.shuffle('abcd')[:2 + r.below(3)]
  >     ts = [(l, r.pick([('Int32', '1', '2'), ('#A | #B', '#A', '#B'), ('String', '"s"', '"t"')])) for l in ls]
  >     val = lambda k: '{' + ', '.join(f'{l} = {t[k]}' for l, t in ts) + '}'
  >     return lambda p: (f'let eq{i}(p: {record(p([(l, t[0]) for l, t in ts]))}): Boolean = {val(1)} == p\n'
  >                       f'let u{i}: {record(p([(l, t[0]) for l, t in ts]))} = {val(1)}\n'
  >                       f'let w{i} = {{ let u = id({val(2)}); let e = u == u; let t: {record(p([(l, t[0]) for l, t in ts]))} = u; e }}\n'
  >                       f'let m{i} = u{i} match {{ case {{{", ".join(f"{l} = _{l}" for l, _ in p(ts))}}} => _{ls[0]} }}\n'
  >                       f'echoln(show(eq{i}(u{i})) + show(eq{i}({val(2)})) + show(w{i}) + show(m{i} == u{i}.{ls[0]}))\n')
  > 
  > # エフェクト行のラベル
  > def effects(r, i):
  >     es = r.shuffle('ABC')[:2 + r.below(2)]
  >     body = ' * 10 + '.join(f'perform {e}.{e.lower()}()' for e in es)
  >     hs = ''.join(f' handle {{ case {e}.{e.lower()}() => resume({k + 1}) }}' for k, e in enumerate(es))
  >     return lambda p: (f'newtype Cb{i}[E: EffectRow] = Cb{i}(() => Int32 @ {{{", ".join(p(es))} extends E}})\n'
  >                       f'let f{i}(): Int32 @ {{{", ".join(p(es))}}} = {body}\n'
  >                       f'let g{i}[E](h: () => Int32 @ {{{", ".join(p(es))} extends E}}): Int32 @ E = {"(" * (len(es) - 1)}h(){hs.replace(" }} handle", " }}) handle").replace("} handle", "}) handle")}\n'
  >                       f'let k{i} = Cb{i}(f{i}) match {{ case Cb{i}(h) => g{i}(h) }}\n'
  >                       f'echoln(show(k{i}))\n')
  > 
  > # 型構成子と型エイリアスへの、行の型引数。関数 mr と mv が値を作り、sr と sv が、違う順序で書いた型の間を渡す
  > def rowargs(r, i):
  >     ls = r.shuffle('abcd')[:2 + r.below(3)]
  >     ts = [(l, r.pick([('Int32', '1'), ('#A | #B', '#A'), ('String', '"s"'), ('T', 'v')])) for l in ls]
  >     fs = [(l, t[0]) for l, t in ts]
  >     vs = ', '.join(f'{l} = {t[1]}' for l, t in ts)
  >     up = [(l.upper(), t) for l, t in fs]
  >     o = ls[0]
  >     return lambda p: (f'newtype NR{i}[R: RecordRow] = NR{i}({{k: Int32 extends R}})\n'
  >                       f'newtype NV{i}[Q: VariantRow] = NV{i}(#K | Q)\n'
  >                       f'type AR{i}[R: RecordRow] = NR{i}[{record(p([("m", "Int32"), ("n", "String")]))[:-1]} extends R}}]\n'
  >                       f'type AV{i}[Q: VariantRow] = NV{i}[Q]\n'
  >                       f'let mr{i}[T](v: T): NR{i}[{record(p(fs))}] = NR{i}({{k = 1, {vs}}})\n'
  >                       f'let sr{i}[T](x: NR{i}[{record(p(fs))}]): NR{i}[{record(p(fs))}] = x\n'
  >                       f'let mv{i}[T](v: T): NV{i}[{variant(p(up))}] = NV{i}(#{o.upper()}({ts[0][1][1]}))\n'
  >                       f'let sv{i}[T](x: AV{i}[{variant(p(up))}]): NV{i}[{variant(p(up))}] = x\n'
  >                       f'let ar{i}[R](x: AR{i}[R]): Int32 = x match {{ case NR{i}(y) => y.k + y.m }}\n'
  >                       f'echoln(show(sr{i}(mr{i}(7)) match {{ case NR{i}(y) => y.k }}) + (sv{i}(mv{i}(7)) match {{ case NV{i}(#K) => "k"\n case NV{i}(#{o.upper()}(_)) => "{o}"\n case _ => "z" }}) + show(ar{i}(NR{i}({{k = 1, n = "n", z = 0, m = 2}}))))\n')
  > 
  > # 値を持たない型を絞り込むパターン。レコード型のフィールドの 1 つは型が値を持たないので、レコード型も値を持たない。
  > # ほかのフィールドをリテラルかケースで絞り込むパターンを、操作節、return 節、節が 1 つの match、関数の引数に書く。
  > # パターンが 1 つだけの位置では、受け取る型が値を持たなければ、網羅漏れを報告せず(§11.2)、
  > # 操作節は、ガードがなく、どんな引数にも一致する節になる(§13.4)。
  > # op は起こせないので、ハンドラは、同じエフェクトの ask と stop を起こして動かす。
  > # h は ask の節が再開に渡す k + 1 を、g は stop の節の k + 3 を返す。この 2 つを並べた行を EXPECT に足す
  > VOID = [('Never', '_'), ('Never', 'n'), ('Void', 'MkVoid(_)'), ('Void', '_'), ('#V(Never)', '#V(_)'), ('(Never,)', '(_,)')]
  > NARROW = [('Int32', ['0', '1', '7']), ('Boolean', ['true', 'false']), ('String', ['"s"', '""']),
  >           ('#A | #B(Int32)', ['#A', '#B(_)', '#B(3)']), ('Option[Boolean]', ['None', 'Some(_)', 'Some(true)'])]
  > REF_PRE = 'newtype Void = MkVoid(Never)\n'
  > EXPECT = []
  > 
  > def refine(r, i):
  >     n = 2 + r.below(3)
  >     ls = r.shuffle('abcdxyz')[:n]
  >     void = r.below(n)
  >     fs = [r.pick(VOID) if j == void else (lambda t: (t[0], r.pick(t[1])))(r.pick(NARROW)) for j in range(n)]
  >     ty = lambda p: record(p([(l, f[0]) for l, f in zip(ls, fs)]))
  >     pat = lambda p: '{' + ', '.join(f'{l} = {q}' for l, q in p([(l, f[1]) for l, f in zip(ls, fs)])) + '}'
  >     k = r.below(90)
  >     e = f'Q{i}'
  >     EXPECT.append(f'{k + 1} {k + 3}\n')
  >     return lambda p: (f'effect {e} = {{ op: ({ty(p)}) => Unit, ask: (Int32) => Int32, stop: () => Never }}\n'
  >                       f'let h{i}(): Int32 = (perform {e}.ask({k})) handle {{\n'
  >                       f'  case {e}.op({pat(p)}) => 0\n  case {e}.ask(v) => resume(v + 1)\n  case {e}.stop() => -1\n}}\n'
  >                       f'let g{i}(k: () => {ty(p)} @ {e}): Int32 = k() handle {{\n'
  >                       f'  case return({pat(p)}) => 1\n  case {e}.op(_) => 2\n'
  >                       f'  case {e}.ask(v) => resume(v)\n  case {e}.stop() => {k + 3}\n}}\n'
  >                       f'let m{i}(x: {ty(p)}): Int32 = x match {{ case {pat(p)} => 4 }}\n'
  >                       f'let a{i}({pat(p)}: {ty(p)}): Int32 = 5\n'
  >                       f'echoln(show(h{i}()) + " " + show(g{i}(fn() => perform {e}.stop())))\n')
  > 
  > seed, n, k = map(int, sys.argv[1:4])
  > if sys.argv[4:] == ['refine']:
  >     # ほかの例と別の乱数の列から作る
  >     r = Rng(seed + 1000000)
  >     cases = [refine(r, i) for i in range(n)]
  >     pre, name = REF_PRE, 'ref'
  >     open('ref.exp', 'w').write(''.join(EXPECT))
  > else:
  >     r = Rng(seed)
  >     cases = [r.pick([shared, shared, shared, compare, effects, rowargs, rowargs])(r, i) for i in range(n)]
  >     pre, name = PRE, 'lab'
  > for j in range(k):
  >     q = Rng(seed * 1000 + j)
  >     # 1 本目は、作ったときの順序のままにする
  >     p = (lambda xs: list(xs)) if j == 0 else q.shuffle
  >     open(f'{name}{j}.kel', 'w').write(pre + ''.join(c(p) for c in cases))
  > PY

順序を変えた 5 本のプログラムが、どれも受理され、同じ出力になることを、種ごとに確かめる:

  $ for s in 1 2 3 4; do
  >   python3 labels.py $s 40 5
  >   for j in 0 1 2 3 4; do
  >     diktor lab$j.kel > lab$j.out 2>&1 || { echo "種 $s: $j 番目の順序で失敗した"; cat lab$j.out; }
  >     cmp lab0.out lab$j.out
  >   done
  >   echo "種 $s: $(grep -c . lab0.out) 行"
  > done
  種 1: 59 行
  種 2: 47 行
  種 3: 49 行
  種 4: 45 行

型宣言のパラメータのカインドは、書いた形で決まる(§3.2)。型宣言を使う型の中のラベルの順序は、受理にも結果にも影響しない。

perms.py は、カインドが EffectRow のパラメータを持つ型宣言 Tag を、4 つのラベルのレコード型かヴァリアント型の中で 2 回使い、
ラベルの 24 通りの順序のプログラムを書く。Tag の型引数は、片方が {}、もう片方がエフェクト行である。

  $ cat > perms.py <<'PY'
  > # 型宣言 Tag を使う型を、4 つのラベルのレコード型かヴァリアント型に並べ、ラベルの 24 通りの順序のプログラムを作る。
  > #   perms.py HOST FORM DECL [bare]   p0.kel から p23.kel を書く
  > # HOST は型を書く場所で、class(型クラスのメソッドの型)か effect(エフェクトの操作の型)である。
  > # FORM は record か variant である。DECL は Tag の宣言の形で、phantom はパラメータを使わない newtype、
  > # alias はパラメータを使わない型エイリアス、fixed は phantom に、パラメータをエフェクト行の位置に使う newtype を足す。
  > # Tag の型引数は、1 つのラベルでは {}、もう 1 つのラベルではメソッドの型パラメータか EffectRow のエイリアスである。
  > # bare を付けると、型宣言のパラメータからカインドの注釈を外す。
  > import itertools, sys
  > host, form, decl = sys.argv[1:4]
  > p = 'E' if sys.argv[4:] == ['bare'] else 'E: EffectRow'
  > arg = 'E' if host == 'class' else 'Out'
  > tag = f'type Tag[{p}] = Int32\n' if decl == 'alias' else f'newtype Tag[{p}] = Tag\n'
  > if decl == 'fixed': tag += f'newtype Force[{p}] = Force(Tag[E], () => Unit @ E)\n'
  > ty = ['Tag[{}]', f'Tag[{arg}]', 'String', 'Boolean']
  > for i, order in enumerate(itertools.permutations(range(4))):
  >     if form == 'record': r = '{' + ', '.join(f'{"abcd"[k]}: {ty[k]}' for k in order) + '}'
  >     else: r = ' | '.join(f'#{"ABCD"[k]}({ty[k]})' for k in order)
  >     if host == 'class': body = f'type class Reader[A] {{ val readTag[E]: (() => A @ E, {r}) => A }}\n'
  >     else: body = f'type Out: EffectRow = {{Console}}\neffect Test = {{ op: ({r}) => Unit }}\n'
  >     open(f'p{i}.kel', 'w').write(tag + body + 'echoln("ok")\n')
  > PY

perms は、HOST、FORM、DECL の 12 通りの群ごとに、24 本のうち受理された数と拒否された数を書く。
受理された出力が群の中で違えば、cmp が知らせる。拒否されたプログラムの診断は、位置を除いて errs に集める:

  $ perms() {
  >   rm -f errs
  >   for k in class effect; do for f in record variant; do for d in phantom alias fixed; do
  >     python3 perms.py $k $f $d $1
  >     yes=0 no=0
  >     for p in p*.kel; do
  >       if diktor $p > out 2> err; then
  >         yes=$((yes + 1))
  >         [ $yes = 1 ] && cp out first
  >         cmp first out
  >       else
  >         grep -q 型エラー err || cat err
  >         sed -n '1s/^[^ ]* [^ ]* //p' err >> errs
  >         no=$((no + 1))
  >       fi
  >     done
  >     echo "$k $f $d: 受理 $yes、拒否 $no"
  >   done; done; done
  > }

Tag のパラメータに EffectRow の注釈があれば、どの群も、24 本すべてが受理され、同じ出力になる:

  $ perms
  class record phantom: 受理 24、拒否 0
  class record alias: 受理 24、拒否 0
  class record fixed: 受理 24、拒否 0
  class variant phantom: 受理 24、拒否 0
  class variant alias: 受理 24、拒否 0
  class variant fixed: 受理 24、拒否 0
  effect record phantom: 受理 24、拒否 0
  effect record alias: 受理 24、拒否 0
  effect record fixed: 受理 24、拒否 0
  effect variant phantom: 受理 24、拒否 0
  effect variant alias: 受理 24、拒否 0
  effect variant fixed: 受理 24、拒否 0

注釈を外すと、Tag のパラメータのカインドは Type に決まり、型引数に行を書いたところが型エラーになる。
fixed では、パラメータをエフェクト行の位置に使う宣言が先に型エラーになる。どの群も、ラベルの順序によらず、24 本すべてが拒否される:

  $ perms bare
  class record phantom: 受理 0、拒否 24
  class record alias: 受理 0、拒否 24
  class record fixed: 受理 0、拒否 24
  class variant phantom: 受理 0、拒否 24
  class variant alias: 受理 0、拒否 24
  class variant fixed: 受理 0、拒否 24
  effect record phantom: 受理 0、拒否 24
  effect record alias: 受理 0、拒否 24
  effect record fixed: 受理 0、拒否 24
  effect variant phantom: 受理 0、拒否 24
  effect variant alias: 受理 0、拒否 24
  effect variant fixed: 受理 0、拒否 24
  $ LC_ALL=C sort errs | uniq -c | sed 's/^ *//'
  48 型エラー: 型エイリアス Tag の型引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  48 型エラー: 型エイリアス Tag の型引数のカインドが一致しません: Type を期待しましたが {Console} は EffectRow です
  96 型エラー: 型パラメータ E のカインドは Type なので、エフェクト行の位置には書けません(エフェクト行のパラメータは、束縛子に E: EffectRow と書いてください)
  48 型エラー: 型構成子 Tag の第1引数のカインドが一致しません: Type を期待しましたが R1 は EffectRow です
  48 型エラー: 型構成子 Tag の第1引数のカインドが一致しません: Type を期待しましたが {Console} は EffectRow です

値を持たない型を受け取る位置でも、ラベルの順序は結果に影響しない(§11.2、§13.4)。
labels.py に refine を付けると、フィールドの 1 つの型が値を持たないレコード型(Never、Never を包んだ newtype、
#V(Never)、(Never,) のどれかをフィールドに持つ)と、ほかのフィールドをリテラルかケースで絞り込むパターンを、
操作節、return 節、節が 1 つの match、関数の引数に書いた例を作る。
レコード型は値を持たないので、絞り込む操作節も、ガードがなく、どんな引数にも一致する節であり、どの位置にも警告は出ない。
順序を変えた 5 本のプログラムが、どれも受理され、警告のない同じ出力(例ごとに 1 行)になることを、種ごとに確かめる。
出力は、台本が例ごとに決めた数から計算した行(ref.exp)とも比べる:

  $ for s in 1 2 3 4; do
  >   python3 labels.py $s 10 5 refine
  >   for j in 0 1 2 3 4; do
  >     diktor ref$j.kel > ref$j.out 2>&1 || { echo "種 $s: $j 番目の順序で失敗した"; cat ref$j.out; }
  >     cmp ref0.out ref$j.out
  >   done
  >   cmp ref.exp ref0.out
  >   echo "種 $s: $(grep -c . ref0.out) 行"
  > done
  種 1: 10 行
  種 2: 10 行
  種 3: 10 行
  種 4: 10 行
