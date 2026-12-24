網羅性と到達不能の検査の時間

同じ部分行列を何度も調べる形の match が、短い時間で検査できることを確かめる。
どのプログラムも Python で生成し、timeout を付けて型検査だけを行い、警告の行を固定する。

真偽値のフィールド 24 個とタグを持つレコードを、タグごとに 1 個のフィールドの true と false で分ける。
タグの列は、レコードの型で最後のラベルである。前の列から順に枝分かれすると、
タグに届くまでに同じ部分行列が 2 の 24 乗回現れるので、調べた結果を覚えていなければ終わらない。
f は網羅的な match、g は最後の節を除いたもの、h は第 4 節の写しを末尾に足したものである:

  $ python3 - > tag_last.kel <<'PY'
  > n = 24
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n)))
  > ty = '{' + ', '.join([f'b{i}: Boolean' for i in range(n)] + ['tag: Tag']) + '}'
  > cs = [f'  case {{tag = A{i}, b{i} = {b}}} => {i}' for i in range(n) for b in ('true', 'false')]
  > for name, body in [('f', cs), ('g', cs[:-1]), ('h', cs + cs[3:4])]:
  >     print(f'let {name}(t: {ty}): Int32 = t match {{')
  >     print('\n'.join(body))
  >     print('}')
  > PY
  $ timeout 20 diktor --type-check tag_last.kel > tag_last.out; echo "exit: $?"; grep '⚠' tag_last.out
  exit: 0
  ⚠ match が非網羅的です。たとえば {b0 = true, b1 = true, b2 = true, b3 = true, b4 = true, b5 = true, b6 = true, b7 = true, b8 = true, b9 = true, b10 = true, b11 = true, b12 = true, b13 = true, b14 = true, b15 = true, b16 = true, b17 = true, b18 = true, b19 = true, b20 = true, b21 = true, b22 = true, b23 = false, tag = A23} が漏れています
  ⚠ 第 49 節は到達不能です(冗長)

同じ形(フィールドは 20 個)の末尾に case _ を足す。
前の節が網羅的なので、case _ は到達不能である。
ワイルドカードだけの行は、どの列で枝分かれしても残るので、その行を含む部分行列は、列を進めずに答えが決まる:

  $ python3 - > tag_wild.kel <<'PY'
  > n = 20
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n)))
  > ty = '{' + ', '.join([f'b{i}: Boolean' for i in range(n)] + ['tag: Tag']) + '}'
  > print(f'let f(t: {ty}): Int32 = t match {{')
  > for i in range(n):
  >     for b in ('true', 'false'): print(f'  case {{tag = A{i}, b{i} = {b}}} => {i}')
  > print('  case _ => 0')
  > print('}')
  > PY
  $ timeout 20 diktor --type-check tag_wild.kel > tag_wild.out; echo "exit: $?"; grep '⚠' tag_wild.out
  exit: 0
  ⚠ 第 41 節は到達不能です(冗長)

タグを 1 個増やし、そのタグの節を b0 = true だけにすると、match は網羅的でない。
最後の節 {b0 = true} は、前の節がすべて覆うので到達不能である:

  $ python3 - > tag_open.kel <<'PY'
  > n = 20
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n + 1)))
  > ty = '{' + ', '.join([f'b{i}: Boolean' for i in range(n)] + ['tag: Tag']) + '}'
  > print(f'let f(t: {ty}): Int32 = t match {{')
  > for i in range(n):
  >     for b in ('true', 'false'): print(f'  case {{tag = A{i}, b{i} = {b}}} => {i}')
  > print(f'  case {{tag = A{n}, b0 = true}} => 0')
  > print('  case {b0 = true} => 0')
  > print('}')
  > PY
  $ timeout 20 diktor --type-check tag_open.kel > tag_open.out; echo "exit: $?"; grep '⚠' tag_open.out
  exit: 0
  ⚠ match が非網羅的です。たとえば {b0 = false, b1 = true, b2 = true, b3 = true, b4 = true, b5 = true, b6 = true, b7 = true, b8 = true, b9 = true, b10 = true, b11 = true, b12 = true, b13 = true, b14 = true, b15 = true, b16 = true, b17 = true, b18 = true, b19 = true, tag = A20} が漏れています
  ⚠ 第 42 節は到達不能です(冗長)

タプルでも同じである。真偽値 20 個の後にタグを置き、最後の節を除く:

  $ python3 - > tag_tuple.kel <<'PY'
  > n = 20
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n)))
  > print('let f(t: (' + ', '.join(['Boolean'] * n + ['Tag']) + ')): Int32 = t match {')
  > for i in range(n):
  >     for b in ('true', 'false'):
  >         cols = ['_'] * n
  >         cols[i] = b
  >         if (i, b) != (n - 1, 'false'): print('  case (' + ', '.join(cols + [f'A{i}']) + f') => {i}')
  > print('}')
  > PY
  $ timeout 20 diktor --type-check tag_tuple.kel > tag_tuple.out; echo "exit: $?"; grep '⚠' tag_tuple.out
  exit: 0
  ⚠ match が非網羅的です。たとえば (true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, A19) が漏れています

型引数を持つ newtype のフィールドでも同じである。
W[Boolean] のフィールドを開くたびに、フィールドの型は型引数を置き換えて作り直される。
作り直した型も、同じ構造なら同じ列の型として扱う:

  $ python3 - > tag_wrap.kel <<'PY'
  > n = 20
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n)))
  > print('newtype W[A] = W(A)')
  > print('newtype R[A] = R(' + ', '.join([f'b{i}: W[A]' for i in range(n)] + ['tag: Tag']) + ')')
  > print('let f(t: R[Boolean]): Int32 = t match {')
  > for i in range(n):
  >     for b in ('true', 'false'): print(f'  case R(tag = A{i}, b{i} = W({b})) => {i}')
  > print('  case R(tag = A0) => 0')
  > print('}')
  > PY
  $ timeout 20 diktor --type-check tag_wrap.kel > tag_wrap.out; echo "exit: $?"; grep '⚠' tag_wrap.out
  exit: 0
  ⚠ 第 41 節は到達不能です(冗長)

はじめの形のフィールドを 64 個にする。
覚えた結果に当たるたびに、省いた仕事の量を数える。
その量は 2 の 64 乗を超えるので、数が上限で止まることを確かめる:

  $ python3 - > tag_many.kel <<'PY'
  > n = 64
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n)))
  > ty = '{' + ', '.join([f'b{i}: Boolean' for i in range(n)] + ['tag: Tag']) + '}'
  > cs = [f'  case {{tag = A{i}, b{i} = {b}}} => {i}' for i in range(n) for b in ('true', 'false')]
  > for name, body in [('f', cs), ('h', cs + cs[3:4])]:
  >     print(f'let {name}(t: {ty}): Int32 = t match {{')
  >     print('\n'.join(body))
  >     print('}')
  > PY
  $ timeout 20 diktor --type-check tag_many.kel > tag_many.out; echo "exit: $?"; grep '⚠' tag_many.out
  exit: 0
  ⚠ 第 129 節は到達不能です(冗長)

コンストラクタが 3 個の型のフィールド 30 個とタグを持つレコードで、第 1 節を除き、case _ を足し、
その後に、タグと 2 個のフィールドを書いた節を置く。
最後の節を調べるとき、case _ の行は、どの列で枝分かれしても部分行列に残る。
その行がワイルドカードだけになった部分行列では、列を進めずに答えが決まる:

  $ python3 - > tag_after.kel <<'PY'
  > n = 30
  > vals = ['C0', 'C1', 'C2']
  > print('newtype T3 = C0 | C1 | C2')
  > print('newtype Tag = ' + ' | '.join(f'A{i}' for i in range(n)))
  > ty = '{' + ', '.join([f'b{i}: T3' for i in range(n)] + ['tag: Tag']) + '}'
  > cs = [f'  case {{tag = A{i}, b{i} = {b}}} => {i}' for i in range(n) for b in vals]
  > print(f'let f(t: {ty}): Int32 = t match {{')
  > print('\n'.join(cs[1:]))
  > print('  case _ => 0')
  > print('  case {tag = A0, b1 = C0, b2 = C2} => 0')
  > print('}')
  > PY
  $ timeout 20 diktor --type-check tag_after.kel > tag_after.out; echo "exit: $?"; grep '⚠' tag_after.out
  exit: 0
  ⚠ 第 91 節は到達不能です(冗長)
