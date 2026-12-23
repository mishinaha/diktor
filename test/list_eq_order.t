標準環境の List の比較は、先頭から、同じ位置の要素を Eq.eq で比べて進める。左のリストの要素が第 1 引数になる。
等しくない要素が見つかった時点か、一方のリストが先に終わった時点で結果は false になり、残りの要素は比較しない。長さを先に調べることはしない。
この順序は、要素の型の Eq のインスタンスが実行時エラーになるときに観測できる。
Key の eq は、第 1 引数が Key(9) なら left 9、第 2 引数が Key(9) なら right 9 で止まる:

  $ cat > eqorder.kel <<'KEL'
  > newtype Key(Int32)
  > type instance Eq[Key] {
  >   let eq(x, y): Boolean = x match {
  >     case Key(a) => y match {
  >       case Key(b) => if a == 9 then __panic("left 9") else if b == 9 then __panic("right 9") else a == b
  >     }
  >   }
  > }
  > // 先頭が等しくないので、2 番目の要素は比べない
  > echoln(show(Cons(Key(1), Cons(Key(9), Nil)) == Cons(Key(2), Cons(Key(9), Nil))))
  > // 左が先に終わるので、右の残りは比べない
  > echoln(show(Cons(Key(1), Nil) == Cons(Key(1), Cons(Key(9), Nil))))
  > // 右が先に終わる
  > echoln(show(Cons(Key(1), Cons(Key(9), Nil)) == Cons(Key(1), Nil)))
  > // != も同じ順序で比べる
  > echoln(show(Cons(Key(1), Cons(Key(9), Nil)) != Cons(Key(2), Cons(Key(9), Nil))))
  > // 長さが違っても、先頭から比べる。左の要素が第 1 引数になる
  > echoln(show(Cons(Key(9), Nil) == Cons(Key(1), Cons(Key(2), Nil))))
  > KEL
  $ diktor eqorder.kel; echo "exit: $?"
  false
  false
  false
  true
  実行時エラー: panic: left 9
  exit: 3

2 番目の要素で右が Key(9) になる。先頭の要素は等しいので 2 番目まで進み、3 番目があることは調べない:

  $ cat > eqright.kel <<'KEL'
  > newtype Key(Int32)
  > type instance Eq[Key] {
  >   let eq(x, y): Boolean = x match {
  >     case Key(a) => y match {
  >       case Key(b) => if a == 9 then __panic("left 9") else if b == 9 then __panic("right 9") else a == b
  >     }
  >   }
  > }
  > echoln(show(Cons(Key(1), Cons(Key(8), Nil)) == Cons(Key(1), Cons(Key(9), Cons(Key(3), Nil)))))
  > KEL
  $ diktor eqright.kel; echo "exit: $?"
  実行時エラー: panic: right 9
  exit: 3

List の文字列化は、要素を先頭から順に文字列にする。K の show は、正の値で止まる。
2 番目の K(2) で止まり、3 番目の K(1) には進まない:

  $ cat > showorder.kel <<'KEL'
  > newtype K(Int32)
  > type instance Show[K] {
  >   let show(k) = k match { case K(n) => if n > 0 then __panic("show " + Show.show(n)) else "k" }
  > }
  > echoln(show(Cons(K(0), Cons(K(2), Cons(K(1), Nil)))))
  > KEL
  $ diktor showorder.kel; echo "exit: $?"
  実行時エラー: panic: show 2
  exit: 3
