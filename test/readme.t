親リポジトリの README.md に載せた例である。局所状態、エフェクトの宣言、操作の処理、再開を 1 つのファイルで使う。
README.md の例を変えるときは、この試験も同じ内容に変える。

  $ cat > skip.kel <<'KEL'
  > effect Skip = { skipped: (Int32) => Unit }
  > 
  > // 正の数だけを足し、ほかの数は Skip の操作で呼び出し元に知らせる
  > let sum_positive(xs: List[Int32]): Int32 @ Skip = run h {
  >   let total = Ref.new(0)
  >   let rec loop(ys) = ys match {
  >     case Nil => ()
  >     case Cons(x, rest) => {
  >       if x > 0 then Ref.set(total, Ref.get(total) + x) else perform Skip.skipped(x)
  >       loop(rest)
  >     }
  >   }
  >   loop(xs)
  >   Ref.get(total)
  > }
  > 
  > let numbers = Cons(3, Cons(-1, Cons(4, Nil)))
  > 
  > // 知らせを受けたら表示し、resume() で中断した計算を続ける
  > let total = sum_positive(numbers) handle {
  >   case Skip.skipped(n) => {
  >     echoln("skipped " + show(n))
  >     resume()
  >   }
  > }
  > 
  > echoln("total " + show(total))
  > KEL
  $ diktor skip.kel
  skipped -1
  total 7
