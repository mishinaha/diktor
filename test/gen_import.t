宣言の一部を別のファイルに移して import しても、同じ結果になる。

これは §18 の変換ではなく、名前の規則(LangSpec §15.4)から期待される性質の検査である。
import.py は、決まった乱数の種から例を作り、1 ファイルのプログラムと、それを 2 つのファイルに分けたプログラムを書く。
import する宣言はすべて pub にし、値と関数には型注釈を完全に書き、入れ子の矢印の @ を省略しない。
インスタンスと、module の中の公開しない値も移す。
型の決まらない束縛、標準環境と同じ名前の宣言、エフェクトと同じ綴りのラベルは作らない。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > import.py <<'PY'
  > # 1 ファイルのプログラムと、その宣言の一部を別のファイルに移して import するプログラムの組を作る。
  > #   import.py SEED N   N 個の例を持つ one.kel と、それを分けた lib.kel と two.kel を書く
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
  > # 例は (移す宣言, import する名前, 残す宣言と式文) の組である
  > def data(r, i):
  >     n = r.below(90)
  >     return (f'pub newtype D{i}[A] = D{i}a(A, Int32) | D{i}b\n'
  >             f'pub type S{i}[A] = {{v: D{i}[A], w: Option[A]}}\n'
  >             f'pub let d{i}[A](x: A): S{i}[A] = {{v = D{i}a(x, {n}), w = Some(x)}}\n',
  >             [f'D{i}', f'S{i}', f'd{i}'],
  >             f'let g{i}[A: Show](s: S{i}[A]): String = s.v match {{ case D{i}a(a, n) => show(a) + show(n) case D{i}b => "none" }}\n'
  >             f'echoln(g{i}(d{i}({r.pick(["true", "7", chr(34) + "s" + chr(34) + " == " + chr(34) + "t" + chr(34)])})) + g{i}({{v = D{i}b, w = Some(1)}}))\n')
  > 
  > # インスタンスは、クラスか対象の型を宣言したファイルにだけ書ける(§12.2)ので、残す側では、残す型を対象にする
  > def klass(r, i):
  >     n = r.below(90)
  >     return (f'pub type class C{i}[A] {{ val m{i}: (A) => Int32 }}\n'
  >             f'type instance C{i}[Int32] {{ let m{i}(x) = x + {n} }}\n'
  >             f'type instance[A: C{i}] C{i}[Option[_]] {{ let m{i}(x) = x match {{ case Some(a) => m{i}(a) case None => 0 }} }}\n'
  >             f'pub let t{i}[A: C{i}](x: A, y: A): Int32 = m{i}(x) * 10 + m{i}(y)\n',
  >             [f'C{i}', f't{i}'],
  >             f'newtype L{i} = L{i}(Int32)\ntype instance C{i}[L{i}] {{ let m{i}(x) = x match {{ case L{i}(k) => k * {r.below(9)} }} }}\n'
  >             f'echoln(show(t{i}(1, 2) + t{i}(L{i}(3), L{i}(4)) + t{i}(Some(L{i}(1)), None) + m{i}(5)))\n')
  > 
  > def effect(r, i):
  >     n = r.below(90)
  >     op = r.pick([f'G{i}.ask{i}', f'ask{i}'])
  >     return (f'pub effect G{i} = {{ ask{i}: (Int32) => Int32, quit{i}: () => Never }}\n'
  >             f'pub let run{i}[R](f: () => Int32 @ {{G{i} extends R}}): Int32 @ R = f() handle {{\n'
  >             f'  case G{i}.ask{i}(x) => resume(x + {n})\n  case G{i}.quit{i}() => {n}\n}}\n'
  >             f'pub type R{i}: EffectRow = {{G{i}}}\n',
  >             [f'G{i}', f'run{i}', f'R{i}'],
  >             f'let b{i}(x: Int32): Int32 @ R{i} = if x == 0 then perform G{i}.quit{i}() else perform {op}(x) + 1\n'
  >             f'echoln(show(run{i}(fn() => b{i}(0)) + run{i}(fn() => b{i}(3))))\n')
  > 
  > def module(r, i):
  >     n = r.below(90)
  >     return (f'pub newtype Q{i} = Q{i}(Int32)\n'
  >             f'pub module M{i} {{\n  let hid = {n}\n  pub let mk(x: Int32): Q{i} = Q{i}(x + hid)\n'
  >             f'  pub newtype In = In{i}(String)\n  pub let get(q: Q{i}): Int32 = q match {{ case Q{i}(x) => x }}\n}}\n',
  >             [f'Q{i}', f'M{i}'],
  >             f'let h{i}(x: M{i}.In): String = x match {{ case M{i}.In{i}(s) => s }}\n'
  >             f'echoln(h{i}(M{i}.In{i}("in")) + show(M{i}.get(M{i}.mk(1)) + (Q{i}(5) match {{ case Q{i}(x) => x }})))\n')
  > 
  > # 構造的な型。ラベルの順序を、移す側と残す側で変える
  > def struct(r, i):
  >     n = r.below(90)
  >     return (f'pub let v{i}: #A{i}(Int32) | #B{i} = {r.pick([f"#A{i}({n})", f"#B{i}"])}\n'
  >             f'pub let e{i}(x: #A{i}(Int32) | #B{i}, y: {{p: Int32, q: String}}): Boolean = x == v{i} && y == {{p = 1, q = "a"}}\n'
  >             f'pub let ap{i}[E](f: (Int32) => Int32 @ E, x: Int32): Int32 @ E = f(x)\n',
  >             [f'v{i}', f'e{i}', f'ap{i}'],
  >             f'let w{i}: #B{i} | #A{i}(Int32) = #A{i}({n})\n'
  >             f'let k{i}(y: {{q: String, p: Int32}}): Boolean = e{i}(w{i}, y)\n'
  >             f'echoln(show(k{i}({{q = "a", p = 1}})) + show(v{i} == w{i}) + show(ap{i}(fn(x) => x + {n}, 2)))\n'
  >             f'ap{i}(fn(x) => {{ echoln("e{i}"); x }}, 1)\n')
  > 
  > seed, n = int(sys.argv[1]), int(sys.argv[2])
  > r = Rng(seed)
  > cs = [r.pick([data, klass, effect, module, struct])(r, i) for i in range(n)]
  > moved, rest = ''.join(c[0] for c in cs), ''.join(c[2] for c in cs)
  > names = [x for c in cs for x in c[1]]
  > open('one.kel', 'w').write(moved + rest)
  > open('lib.kel', 'w').write(moved)
  > # 波括弧にまとめる書き方と、1 個ずつ書く書き方を混ぜる
  > half = len(names) // 2
  > imp = ''.join(f'from "./lib" import {x}\n' for x in names[:half]) + 'from "./lib" import {' + ', '.join(names[half:]) + '}\n'
  > open('two.kel', 'w').write(imp + rest)
  > PY

どちらも受理され、同じ出力になる:

  $ for s in 1 2 3 4; do
  >   python3 import.py $s 25
  >   for f in one two; do diktor $f.kel > $f.out 2>&1 || { echo "種 $s: $f.kel で失敗した"; cat $f.out; }; done
  >   cmp one.out two.out
  >   echo "種 $s: $(grep -c . one.out) 行"
  > done
  種 1: 29 行
  種 2: 30 行
  種 3: 29 行
  種 4: 29 行
