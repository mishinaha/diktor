pub のエイリアスで newtype の表現を隠すテストである。
型名だけを公開する専用の構文はない(sample.kel §13)。
pub でない newtype を指す pub のエイリアスは、型を module の外へ見せるが、コンストラクタは見せない。

  $ export PATH="$TESTDIR/../_build/install/default/bin:$PATH"

module の外では、エイリアスの名前を注釈に書き、module の pub の関数で値を作って使う:

  $ cat > va1.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   pub type Pub = Priv
  >   pub let make(): Pub = P(42)
  >   pub let get(x: Pub): Int32 = x match { case P(n) => n }
  > }
  > let f(x: M.Pub): Int32 = M.get(x)
  > echoln(show(f(M.make())))
  > KEL
  $ diktor va1.kel
  42

module の外では、コンストラクタを式に書けない:

  $ cat > va2.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   pub type Pub = Priv
  >   pub let make(): Pub = P(42)
  > }
  > let y = P(0)
  > KEL
  $ diktor va2.kel
  ! va2.kel:6:9: 型エラー: コンストラクタ P は module M の外からは参照できません(newtype M.Priv に pub を付けてください)
  [1]

パターンにも書けないので、外からは値の中身を取り出せない:

  $ cat > va3.kel <<'KEL'
  > module M {
  >   newtype Priv = P(Int32)
  >   pub type Pub = Priv
  >   pub let make(): Pub = P(42)
  > }
  > let g(x: M.Pub): Int32 = x match { case P(n) => n }
  > KEL
  $ diktor va3.kel
  ! va3.kel:6:41: 型エラー: コンストラクタ P は module M の外からは参照できません(newtype M.Priv に pub を付けてください)
  [1]
