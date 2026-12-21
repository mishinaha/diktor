実行時エラーの診断に書く値の表記を、32,768 バイトで打ち切ることの検査である(LangSpec §15.5、IRSpec 付録 B)。
打ち切った表記の末尾には、17 バイトの印 …(以下省略) が付く。

長い行を期待出力に書かないように、show_value は、診断から値の表記だけを取り出し、バイト数、先頭、末尾を書く。
show_value で実行するプログラムは、どれも照合に失敗し、後始末(cleanup)を実行してから、終了コード 3 で終わる。
表記は \ を含むので、echo ではなく printf で書く(echo が \ を解釈するシェルがある):

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"
  $ show_value() { diktor "$1.kel" 2> "$1.err"; echo "exit: $?"; sed -n 's/^実行時エラー: \(match のどの節にも\|パターンに値が\)一致しません: //p' "$1.err" | tr -d '\n' > "$1.val"; printf '%s %s .. %s\n' "$(wc -c < "$1.val")" "$(head -c 24 "$1.val")" "$(tail -c 35 "$1.val")"; }

可変配列を通して自分を含む値の表記には、終わりがない。
打ち切らなければ、診断を書き終えられず、後始末も実行できない。match と let のパターンのどちらでも打ち切る。
freeze した配列を通して循環する値でも同じである:

  $ cat > cyc.kel <<'KEL'
  > newtype Node[h: Region] = End | Link(MutableArray[h, Node[h]])
  > let go(): Int32 = run h {
  >   finally_(fn() => echoln("cleanup"), fn() => {
  >     let a = MutableArray.new(1, End)
  >     let n = Link(a)
  >     MutableArray.set(a, 0, n)
  >     n match { case End => 1 }
  >   })
  > }
  > echoln(show(go()))
  > KEL
  $ show_value cyc
  cleanup
  exit: 3
  32782 Link(<mutable [Link(<mut .. nk(<mutable [Link(…(以下省略)
  $ cat > letpat.kel <<'KEL'
  > newtype Node[h: Region] = End | Link(MutableArray[h, Node[h]])
  > let go(): Int32 = run h {
  >   finally_(fn() => echoln("cleanup"), fn() => {
  >     let a = MutableArray.new(1, End)
  >     let n = Link(a)
  >     MutableArray.set(a, 0, n)
  >     let End = n
  >     1
  >   })
  > }
  > echoln(show(go()))
  > KEL
  $ show_value letpat
  cleanup
  exit: 3
  32782 Link(<mutable [Link(<mut .. nk(<mutable [Link(…(以下省略)
  $ cat > freeze.kel <<'KEL'
  > newtype Node[h: Region] = End | Link(MutableArray[h, Node[h]])
  > let go(): Int32 = run h {
  >   finally_(fn() => echoln("cleanup"), fn() => {
  >     let a = MutableArray.new(1, End)
  >     MutableArray.set(a, 0, Link(a))
  >     let f = MutableArray.freeze(a)
  >     (f, 1) match { case (_, 2) => 1 }
  >   })
  > }
  > echoln(show(go()))
  > KEL
  $ show_value freeze
  cleanup
  exit: 3
  32784 ([Link(<mutable [Link(<m .. nk(<mutable [Link(…(以下省略)

cancel 節の中の照合の失敗は、抑制の記録になる。その中の値も打ち切る。続けて外側の後始末を実行し、最初のエラーで終わる:

  $ cat > supp.kel <<'KEL'
  > newtype Node[h: Region] = End | Link(MutableArray[h, Node[h]])
  > let go(): Int32 = run h {
  >   let a = MutableArray.new(1, End)
  >   let n = Link(a)
  >   MutableArray.set(a, 0, n)
  >   finally_(fn() => echoln("outer"), fn() =>
  >     finally_(fn() => { echoln("cleanup"); n match { case End => () } }, fn() => 1 / 0))
  > }
  > echoln(show(go()))
  > KEL
  $ diktor supp.kel 2> supp.err; echo "exit: $?"
  cleanup
  outer
  exit: 3
  $ sed -n 's/^cancel 節で例外が抑制されました: match のどの節にも一致しません: //p' supp.err | tr -d '\n' > supp.val; printf '%s %s .. %s\n' "$(wc -c < supp.val)" "$(head -c 24 supp.val)" "$(tail -c 35 supp.val)"
  32782 Link(<mutable [Link(<mut .. nk(<mutable [Link(…(以下省略)
  $ tail -n 1 supp.err
  実行時エラー: ゼロ除算です

循環がなくても、同じ値の共有を 30 段重ねた値の表記は 2^30 個の葉を持つ。深い値と長いリストも打ち切る:

  $ cat > dag30.kel <<'KEL'
  > newtype T = L | N(T, T)
  > let rec mk(n: Int32, t: T): T = if n == 0 then t else mk(n - 1, N(t, t))
  > let go(): Int32 =
  >   finally_(fn() => echoln("cleanup"), fn() => mk(30, L) match { case L => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value dag30
  cleanup
  exit: 3
  32785 N(N(N(N(N(N(N(N(N(N(N(N( .. N(N(L, L), N(L, L)…(以下省略)
  $ cat > succ.kel <<'KEL'
  > newtype A = Z | S(A)
  > let rec mk(n: Int32, t: A): A = if n == 0 then t else mk(n - 1, S(t))
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => mk(40000, Z) match { case Z => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value succ
  cleanup
  exit: 3
  32785 S(S(S(S(S(S(S(S(S(S(S(S( .. S(S(S(S(S(S(S(S(S(…(以下省略)
  $ cat > lin40000.kel <<'KEL'
  > let rec mk(n: Int32, t: List[Int32]): List[Int32] = if n == 0 then t else mk(n - 1, Cons(n, t))
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => mk(40000, Nil) match { case Nil => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value lin40000
  cleanup
  exit: 3
  32784 Cons(1, Cons(2, Cons(3,  .. , Cons(3079, Cons(…(以下省略)

100 万要素の配列:

  $ cat > arr1m.kel <<'KEL'
  > let go(): Int32 = run h { finally_(fn() => echoln("cleanup"), fn() => { let a = MutableArray.freeze(MutableArray.new(1000000, 1)); (a, 1) match { case (_, 2) => 1 } }) }
  > echoln(show(go()))
  > KEL
  $ show_value arr1m
  cleanup
  exit: 3
  32785 ([1, 1, 1, 1, 1, 1, 1, 1 .. 1, 1, 1, 1, 1, 1, …(以下省略)

上限ちょうどの 32,768 バイトは打ち切らず(strfit)、1 バイトでも超えれば打ち切る(strover):

  $ cat > strfit.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => __string_sub(dbl(15, "a"), 0, 32766) match { case "x" => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value strfit
  cleanup
  exit: 3
  32768 "aaaaaaaaaaaaaaaaaaaaaaa .. aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  $ cat > strover.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => __string_sub(dbl(15, "a"), 0, 32767) match { case "x" => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value strover
  cleanup
  exit: 3
  32785 "aaaaaaaaaaaaaaaaaaaaaaa .. aaaaaaaaaaaaaaaaaa…(以下省略)

字句の途中では切らない。
文字列のエスケープは 1 つで 1 字句なので、残りが 1 バイトのとき \n は書かない(esc2 と esc2b)。\195 の途中でも切らない(esc4)。
数値も 1 字句なので、12345 の途中で切って別の数に見せることはない(intmid):

  $ cat > esc2.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => "a" + dbl(15, "\n") match { case "x" => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value esc2
  cleanup
  exit: 3
  32785 "a\n\n\n\n\n\n\n\n\n\n\n .. \n\n\n\n\n\n\n\n\n…(以下省略)
  $ cat > esc2b.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => dbl(15, "\n") match { case "x" => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value esc2b
  cleanup
  exit: 3
  32784 "\n\n\n\n\n\n\n\n\n\n\n\ .. \n\n\n\n\n\n\n\n\n…(以下省略)
  $ cat > esc4.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => dbl(14, "é") match { case "x" => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value esc4
  cleanup
  exit: 3
  32782 "\195\169\195\169\195\16 .. 95\169\195\169\195…(以下省略)
  $ cat > intmid.kel <<'KEL'
  > let go(): Int32 = run h { finally_(fn() => echoln("cleanup"), fn() => { let a = MutableArray.freeze(MutableArray.new(10000, 12345)); (a, 1) match { case (_, 2) => 1 } }) }
  > echoln(show(go()))
  > KEL
  $ show_value intmid
  cleanup
  exit: 3
  32784 ([12345, 12345, 12345, 1 .. 2345, 12345, 12345…(以下省略)

レコードのラベルの違うフィールドを書く順序は処理系が決めるので、打ち切った後に残る部分は処理系によって違う。
ここでは終了コードと末尾の印だけを見る:

  $ cat > rec.kel <<'KEL'
  > newtype Node[h: Region] = End | Link({next: MutableArray[h, Node[h]], tag: #A(Node[h]) | #B})
  > let go(): Int32 = run h {
  >   finally_(fn() => echoln("cleanup"), fn() => {
  >     let a = MutableArray.new(1, End)
  >     let n = Link({next = a, tag = #A(End)})
  >     MutableArray.set(a, 0, n)
  >     n match { case End => 1 }
  >   })
  > }
  > echoln(show(go()))
  > KEL
  $ diktor rec.kel 2> rec.err; echo "exit: $?"; tail -c 18 rec.err
  cleanup
  exit: 3
  …(以下省略)
  $ cat > recorder.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let z = {a = 0, b = 0}
  > let go(): Int32 = {
  >   let r = {b = dbl(15, "b"), a = dbl(15, "a")}
  >   finally_(fn() => echoln("cleanup"), fn() => (r, 1) match { case (_, 2) => 1 })
  > }
  > echoln(show(go()))
  > KEL
  $ diktor recorder.kel 2> recorder.err; echo "exit: $?"; tail -c 18 recorder.err
  cleanup
  exit: 3
  …(以下省略)

上限に届かない値は変わらない。関数と Ref の中身はたどらない:

  $ cat > lin1000.kel <<'KEL'
  > let rec mk(n: Int32, t: List[Int32]): List[Int32] = if n == 0 then t else mk(n - 1, Cons(n, t))
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => mk(1000, Nil) match { case Nil => 1 })
  > echoln(show(go()))
  > KEL
  $ show_value lin1000
  cleanup
  exit: 3
  10896 Cons(1, Cons(2, Cons(3,  .. )))))))))))))))))))))))))))))))))))
  $ cat > ref.kel <<'KEL'
  > newtype Node[h: Region] = End | Link(Ref[h, Node[h]])
  > let go(): Int32 = run h {
  >   finally_(fn() => echoln("cleanup"), fn() => {
  >     let a = Ref.new(End)
  >     let n = Link(a)
  >     Ref.set(a, n)
  >     n match { case End => 1 }
  >   })
  > }
  > echoln(show(go()))
  > KEL
  $ show_value ref
  cleanup
  exit: 3
  11 Link(<ref>) .. Link(<ref>)
  $ cat > clo.kel <<'KEL'
  > newtype Node[h: Region] = End | Link(MutableArray[h, () => Node[h]])
  > let go(): Int32 = run h {
  >   finally_(fn() => echoln("cleanup"), fn() => {
  >     let a = MutableArray.new(1, fn() => End)
  >     let n = Link(a)
  >     MutableArray.set(a, 0, fn() => n)
  >     n match { case End => 1 }
  >   })
  > }
  > echoln(show(go()))
  > KEL
  $ show_value clo
  cleanup
  exit: 3
  22 Link(<mutable [<fn>]>) .. Link(<mutable [<fn>]>)
  $ cat > marr.kel <<'KEL'
  > let go(): Int32 = run h { finally_(fn() => echoln("cleanup"), fn() => { let a = MutableArray.new(3, 1); (a, 1) match { case (_, 2) => 1 } }) }
  > echoln(show(go()))
  > KEL
  $ show_value marr
  cleanup
  exit: 3
  24 (<mutable [1, 1, 1]>, 1) .. (<mutable [1, 1, 1]>, 1)

打ち切るのは値の表記だけである。panic の文字列は、プログラムが渡したまますべて書く:

  $ cat > paniclong.kel <<'KEL'
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let go(): Int32 = finally_(fn() => echoln("cleanup"), fn() => { __panic(dbl(16, "p")); 1 })
  > echoln(show(go()))
  > KEL
  $ diktor paniclong.kel 2> paniclong.err; echo "exit: $?"; wc -c < paniclong.err; tail -c 10 paniclong.err
  cleanup
  exit: 3
  65564
  ppppppppp

長い診断も、それより前にプログラムが書いた内容の後ろに現れる(LangSpec §15.5)。標準出力と標準エラーを同じ出力先にまとめても、cleanup が先に出る:

  $ diktor paniclong.kel 2>&1 | head -c 40; echo
  cleanup
  実行時エラー: panic: ppppp

対話的な実行が値の構造から作る表示も、同じ上限で打ち切る(x と s)。照合の失敗の後も、次の入力を受け付ける。
Show のインスタンスが返した文字列は、プログラムの作った文字列なので打ち切らない(l):

  $ cat > repl.txt <<'TXT'
  > newtype T = L | N(T, T)
  > let rec mk(n: Int32, t: T): T = if n == 0 then t else mk(n - 1, N(t, t))
  > mk(3, L)
  > let x = mk(30, L)
  > 1 + 1
  > newtype Node[h: Region] = End | Link(MutableArray[h, Node[h]])
  > let go(): Int32 = run h { let a = MutableArray.new(1, End); let n = Link(a); MutableArray.set(a, 0, n); n match { case End => 1 } }
  > go()
  > 2 + 2
  > let rec dbl(n: Int32, s: String): String = if n == 0 then s else dbl(n - 1, s + s)
  > let s = dbl(16, "s")
  > let rec li(n: Int32, t: List[Int32]): List[Int32] = if n == 0 then t else li(n - 1, Cons(n, t))
  > let l = li(20000, Nil)
  > 3 + 3
  > TXT
  $ diktor --repl < repl.txt > repl.out 2>&1; echo "exit: $?"
  exit: 0
  $ while IFS= read -r line; do n=$(printf '%s' "$line" | wc -c); if [ "$n" -lt 200 ]; then printf '%s\n' "$line"; else printf '%s %s .. %s\n' "$n" "$(printf '%s' "$line" | head -c 24)" "$(printf '%s' "$line" | tail -c 35)"; fi; done < repl.out
  mk : (Int32, T) => T = <fn>
  _ : T = N(N(N(L, L), N(L, L)), N(N(L, L), N(L, L)))
  32793 x : T = N(N(N(N(N(N(N(N( .. N(N(L, L), N(L, L)…(以下省略)
  _ : Int32 = 2
  ⚠ match が非網羅的です。たとえば Link(_) が漏れています
  go : () => Int32 = <fn>
  32846 実行時エラー: matc .. nk(<mutable [Link(…(以下省略)
  _ : Int32 = 4
  dbl : (Int32, String) => String = <fn>
  32798 s : String = "ssssssssss .. ssssssssssssssssss…(以下省略)
  li : (Int32, List[Int32]) => List[Int32] = <fn>
  128912 l : List[Int32] = [1, 2, ..  19996, 19997, 19998, 19999, 20000]
  _ : Int32 = 6
