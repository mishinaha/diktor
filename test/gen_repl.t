対話的な実行で受理されなかった入力は、後に続く入力の結果を変えない(LangSpec §18.5)。

repl.py は、前置きの 5 個の入力、受理されない入力をいくつか、後続の 19 個の入力を、この順に並べた入力の列を書く。
受理されない入力は 8 個: 字句エラー、構文エラー、型とモジュールの宣言の後ろの型エラー、
エフェクトの宣言と出力の後ろの実行時エラー、結果の表示の途中の実行時エラー、後始末を実行した後の実行時エラー、
2 回目の resume、型クラスとインスタンスの宣言の後ろの実行時エラー。
3 つ目からは、失敗する前に、前置きの束縛の型変数を決め、名前を束縛し直し、後続の入力が宣言する名前を先に宣言する。
列は、受理されない入力が 1 個の 8 列、2 個の順列の 56 列、8 個すべての 1 列の 65 列である。乱数は使わない。

列ごとに、後続の入力を足さない実行と、足した実行を行い、次の 3 つを確かめる。

- 受理されない入力を足した出力が、前置きだけの出力で始まる。
- 後続の入力の表示が、受理されない入力を足さないときと同じバイト列である。
- 受理されない入力ごとの診断の行が、挟んだ回数だけ現れる。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

  $ cat > repl.py <<'PY'
  > # 対話的な実行で、受理されなかった入力が、後ろの入力の結果を変えないことを確かめる。
  > #   repl.py gen     入力の列を q-NAME.in と q-NAME-s.in に書く(-s は、後続の入力を足した列)
  > #   repl.py check   それぞれの出力(.out)、標準エラー(.err)、終了コード(.code)を読んで比べる
  > # 列は、前置きの入力、受理されない入力をいくつか、後続の入力の順に並べる。
  > # 受理されない入力の選び方は、なし(base)、1 個(8 列)、2 個の順列(56 列)、8 個すべて(1 列)である。
  > import itertools, sys
  > 
  > # 前置き。keep の型は、型変数が決まっていない。後続の入力が、その型変数、anchor の値、Box の表示、Ask の操作を使う
  > PREFIX = '''let id[T](x: T): T = x
  > let keep = id(fn(z) => z)
  > let anchor = 73
  > newtype Box = Box(Int32)
  > effect Ask = { ask: () => Int32 }
  > '''
  > # 受理されない入力と、その入力が出す行。3 つ目からは、keep の型変数を Boolean に決め、anchor を束縛し直し、
  > # 後続の入力が宣言する名前を先に宣言してから、失敗する
  > BIND = 'let seen = keep(true); let anchor = 4; '
  > REJECT = [
  >     # 字句エラー
  >     ('let bad = $', '字句エラー:'),
  >     # 構文エラー
  >     ('let = 91', '構文エラー:'),
  >     # 型とモジュールの宣言の後ろの型エラー
  >     (BIND + 'newtype A = MkA; module X { pub let m: Int32 = 1 }; let bad: Int32 = "wrong"', '型エラー:'),
  >     # エフェクトの宣言と出力の後ろの実行時エラー
  >     (BIND + 'effect Nope = { ask: () => Int32 }; let q = {alpha = 4, zeta = 2}; echoln("partial"); 1 / 0',
  >      'partial\n実行時エラー: ゼロ除算です'),
  >     # 結果の表示の途中の実行時エラー。前の束縛は表示した後である
  >     (BIND + 'type instance Show[Box] { let show(b) = __panic("fail at display") }; let b = Box(2)',
  >      'anchor : Int32 = 4\n実行時エラー: panic: fail at display'),
  >     # 後始末を実行した後の実行時エラー
  >     (BIND + 'let bad = finally_(fn() => echoln("cleanup"), fn() => 1 / 0)', 'cleanup\n実行時エラー: ゼロ除算です'),
  >     # 2 回目の resume
  >     (BIND + 'let bad = (perform ask()) handle { case ask() => { let n = resume(1); resume(n) } }',
  >      '実行時エラー: resume は高々1回'),
  >     # 型クラスとインスタンスの宣言と、メソッドの呼び出しの後ろの実行時エラー
  >     (BIND + 'type class Tagged[T] { val tag: (T) => Int32 }; type instance Tagged[Int32] { let tag(x) = 7 }; '
  >      'echoln(show(tag(4))); 1 / 0', '7\n実行時エラー: ゼロ除算です'),
  > ]
  > # 後続の入力。受理されない入力が束縛や宣言を残していれば、結果か表示が変わる
  > SUFFIX = '''let t = keep("ok")
  > anchor
  > Box(10)
  > type instance Show[Box] { let show(b) = "replacement" }
  > Box(11)
  > let pair(a, b) = (a, b)
  > let r = {zeta = 7, alpha = 5}
  > perform ask() handle { case ask() => resume(12) }
  > newtype A = MkA
  > MkA
  > module X { pub let m: Int32 = 17 }
  > X.m
  > effect Nope = { nop: () => Int32 }
  > perform nop() handle { case nop() => resume(18) }
  > type class Tagged[T] { val tag: (T) => Int32 }
  > type instance Tagged[Int32] { let tag(x) = 21 }
  > tag(1)
  > echoln("! observable")
  > echoln("実行時エラー: observable")
  > '''
  > 
  > IDX = range(len(REJECT))
  > COLUMNS = [(i,) for i in IDX] + list(itertools.permutations(IDX, 2)) + [tuple(IDX)]
  > def name(c): return 'q-' + ''.join(map(str, c))
  > 
  > def gen():
  >     for c in [()] + COLUMNS:
  >         mid = ''.join(REJECT[i][0] + '\n' for i in c)
  >         open(name(c) + '.in', 'w', encoding='utf-8').write(PREFIX + mid)
  >         open(name(c) + '-s.in', 'w', encoding='utf-8').write(PREFIX + mid + SUFFIX)
  > 
  > # 出力を読む。対話的な実行は、入力を受理しなくても終了コード 0 で終わり、標準エラーには何も書かない
  > def out(n):
  >     code, err = open(n + '.code').read().strip(), open(n + '.err', 'rb').read()
  >     if code != '0' or err: sys.exit(f'{n}.in: 終了コード {code}、標準エラー {err[:300]!r}')
  >     return open(n + '.out', encoding='utf-8').read()
  > 
  > def check():
  >     base = out(name(()))
  >     full = out(name(()) + '-s')
  >     if not full.startswith(base) or len(full) == len(base): sys.exit('前置きだけの出力が、後続の入力を足した出力の先頭にない')
  >     want = full[len(base):]
  >     bad = 0
  >     for c in COLUMNS:
  >         head, whole = out(name(c)), out(name(c) + '-s')
  >         err = []
  >         # 受理されない入力を足した出力は、前置きだけの出力で始まる
  >         if not head.startswith(base): err.append('前置きの表示が変わった')
  >         # 後続の入力の表示は、受理されない入力を足さないときと同じである
  >         if not whole.startswith(head) or whole[len(head):] != want: err.append('後続の入力の表示が変わった')
  >         # 受理されない入力ごとの行が、挟んだ回数だけ現れる
  >         for i in IDX:
  >             if head.count(REJECT[i][1]) != c.count(i): err.append(f'{i} 番目の受理されない入力の行が {head.count(REJECT[i][1])} 回現れた')
  >         for e in err: print(f'違い {name(c)}.in: {e}', file=sys.stderr)
  >         bad += bool(err)
  >     print(f'{len(COLUMNS)} 列: 違い {bad}')
  > 
  > gen() if sys.argv[1] == 'gen' else check()
  > PY

  $ python3 repl.py gen
  $ for f in q-*.in; do
  >   diktor --repl < $f > ${f%.in}.out 2> ${f%.in}.err
  >   echo $? > ${f%.in}.code
  > done
  $ python3 repl.py check
  65 列: 違い 0
