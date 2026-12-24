(* Copyright (C) 2019 Takezoe,Tomoaki <tomoaki3478@res.ac>
   SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception *)

(* # 第10章 網羅性検査

   本章は、`match` の節がすべての値を網羅しているかと、どの節にも到達できるかを調べる。
   アルゴリズムは Luc Maranget の Warnings for pattern matching(JFP 2007)に従う。
   基本になるのは、specialize と default という 2 つの行列操作と、
   そこから導く、網羅漏れ(診断では `非網羅的`)を検出するアルゴリズム I と、
   冗長な節を検出するアルゴリズム U である。

   ## 前の章から受け取るもの

   - 第5章(tree.ml)の精緻化木。
     木だけでは、コンストラクタがどの型に属するかが分からない。
     `PCtor` は、第11章(elab.ml)が木に書き込んだ `RCtorPat` を `Tree.get_resolved` で読んで展開する。
     そのため、この検査は第11章がパターンを精緻化した後でしか実行できない。
   - 第6章(decls.ml)の宣言表。
     「この型のコンストラクタはこれですべて」という完全シグネチャは、
     `Decls.datas` と `Decls.ctor_owner` から作る。
   - 第8章(unify.ml)。
     本章が `unify` を呼ぶのは、ヴァリアントの行を閉じる箇所(§10.9)と、
     節のない `match` の照合対象の型変数を `Never` に決める箇所(§10.13)の 2 か所である。
     本章が型を書き換えるのはその 2 か所だけで、それ以外は型を読むだけである。

   ## 次の章へ渡すもの

   - 第11章(elab.ml)は、`match` を見つけるたびに、その `match` を `queue` で検査キューに追加する。
     関数の引数、`let` のパターン束縛、`return` 節のパターンも同じキューに追加する。
     束縛の一般化の直前に `drain` を呼んで、警告の文字列のリストを受け取る。
     `drain` には、束縛のレベル、束縛の型(式文では式の型)、束縛を一般化するかどうかを渡す。
     節のない `match` の照合対象の型変数を `Never` に決めるかどうかを、これらで判定する(§10.13)。
   - 第16章(driver.ml)は、そのリストを警告として出力する。
     網羅漏れも到達不能も既定では警告にとどまり、`--strict-exhaustive` を指定するとエラーになる。

   ## この章の構成

   | 節 | 内容 |
   |---|---|
   | §10.1 | usefulness と、そこから導く 2 つの検査 |
   | §10.2-10.3 | 内部パターン `ipat` と、木からの変換 |
   | §10.4-10.6 | コンストラクタ、レコードの整列、`specialize` / `default` |
   | §10.7-10.8 | 完全シグネチャと反例の組み立て |
   | §10.9 | 構造的ヴァリアントの行を閉じる |
   | §10.10-10.11 | アルゴリズム I(網羅漏れ)と U(冗長) |
   | §10.12 | 反例の表示 |
   | §10.13 | 検査キュー、`match` の時点で検査しない理由、節のない `match` の照合対象を `Never` に決める規則 | *)

(* ## 10.1 usefulness と 2 つの検査

   Maranget のアルゴリズムは、usefulness という述語を使う。

   **useful**：パターン行列 `P` に対してベクトル `q` が useful であるとは、
   `P` のどの行にも一致しないが `q` には一致する値が存在することをいう。

   この述語を 2 通りに使うと、必要な検査が両方得られる。

   - **網羅性**：ワイルドカードだけからなるベクトルが useful なら、`match` は網羅的でない。
     このとき、どの節にも一致しない値を作れるので、警告に反例を示せる。
   - **到達可能性**：i 番目の節が、それより前の節からなる行列に対して useful でなければ、
     その節に一致する値は、どれもそれより前の節に先に一致する。
     つまり、その節には到達できず、冗長である。

   実装は、行列に対する次の 2 つの操作を使う。

   - `specialize c P` は、先頭列がコンストラクタ `c` に一致する可能性のある行だけを残し、
     `c` の引数を先頭に展開する。
   - `default_matrix P` は、先頭列がワイルドカードの行だけを残し、先頭列を取り除く。

   この検査は、`List` のようにいくらでも深い値を持つ再帰型に対しても停止する。
   行列の先頭列に実際に現れたコンストラクタの集合を roots と呼ぶ。
   `close_variant_rows` は roots のコンストラクタで再帰する。
   `useful` は、`q` の先頭がコンストラクタなら、そのコンストラクタで再帰する。
   `missing` と、`q` の先頭がワイルドカードのときの `useful` は、
   シグネチャのコンストラクタを並べて再帰する。
   ただし、それはシグネチャのすべてのコンストラクタが roots にあるとき(シグネチャが完全なとき)に限られる。
   どの場合も、再帰に使うのはパターンに現れたコンストラクタなので、
   再帰の深さはパターンの深さを超えない。 *)

open Aux
open Syntax
open Type
module T = Tree.Tree

(* ## 10.2 内部パターン `ipat`

   Keleut の `match` は後置で、照合対象を 1 つだけ取る(`v match { ... }`)。
   そのため、検査を始めるときの行列は常に 1 列である。
   1 列でも表現力は落ちない。
   タプルは `_item` ラベルのレコードの糖衣構文なので、`(a, b) match { ... }` の 1 列は、
   先頭で `CRecord [_item; _item]` に specialize したときに 2 列になる。
   複数の列を持つ行列は、この展開の途中で内部的に現れるだけである。

   精緻化木のパターン `T.pat` はそのままパターン行列に入れず、ここで内部表現 `ipat` に変換する。
   この変換で区別がなくなるものが 3 つある。

   | `T.pat` | `ipat` | 区別しない理由 |
   |---|---|---|
   | `PVar x` / `PWildcard` | `IWild` | 束縛名は網羅性に関係しない |
   | `PAnnot (p, ty)` | `p` の変換結果 | 注釈は第11章が処理済み |
   | `PCtor` のラベル指定と省略 | 宣言順に整列した `ipat list` | §10.3 で述べる |

   `PVar` を `IWild` にまとめておくと、これより後の処理は `IWild` の分岐を 1 つ書くだけで済む。

   `ipat` について、次の 2 つが成り立つ。
   `ICtor` の第 2 引数は、フィールドの宣言順に並んでいる。
   `IRecord` の第 2 引数は閉じたパターンかどうかを表し、反例の表示にだけ使う。
   反例では、その位置の型の行の末尾が空の行のときに真にする(§10.8)。 *)

(* 数値リテラルの比較に使うキー(§10.3)。
   整数の形は、Int32 と Int64 のそれぞれで読んだ値を持つ。
   浮動小数の形は、Float64 で読んだ値を持つ。読めなければ None にする *)
type num_key = KInt of int32 option * int64 option | KFloat of float option

(* LNum はパターンの数値リテラルのキーである。
   LShown は、反例として表示する数値の表記で、§10.10 だけが作る。パターンの変換からは作らない *)
type lit = LBool of bool | LText of string | LNum of num_key | LShown of string

type ipat =
  | IWild
  | ILit of lit
  | IVariant of oid * ipat
  | ICtor of oid * ipat list (* コンストラクタ名と、フィールドの宣言順に並べた引数 *)
  | IRecord of (oid * ipat) list * bool (* フィールドの並びと、閉じたパターンかどうか *)

(* ## 10.3 数値の正規化とフィールドの整列

   ### 数値は表記でなく値で比較する

   `case 1` と `case 0x1` は同じ値である。
   リテラルの表記をそのまま `ILit` に入れると、後者が別のコンストラクタに見え、
   冗長な節を検出できない。

   ここでの同じ値とは、実行時の照合で一致することをいう。
   第14章のパターン照合は、値の型に従ってリテラルの表記を読み直す。
   `VInt32` なら `Int32.of_string`、`VInt64` なら `Int64.of_string`、
   `VFloat64` なら `float_of_string` で読み、その値が等しければ一致する。
   一方、網羅性検査の正規化は列の型を知らない。

   正規化は、数値リテラルの表記を、比較に使うキーに変換する。
   このとき、同じ値を同じキーにするだけでなく、違う値を違うキーにしなければならない。
   列の型を知らないまま 1 通りの読み取り方でキーを作ると、どの読み取り方を選んでも、
   違う値が同じキーになる場合が生じる。
   たとえば OCaml の `int`(63 ビット)で読むと、
   `0x7FFFFFFFFFFFFFFF` が折り返して(2 の補数で下位のビットだけが残って)-1 になり、
   `case -1` と同じキーになる。
   その結果、検査は到達できる節に到達不能の警告を出す。
   `Int64` で読むと、`Int32` の列で `4294967295` と `0xFFFFFFFF` が同じキーになる。
   前者は `Int32` では読めず、どの値にも一致しないが、後者は折り返して -1 になり、-1 に一致する。
   この場合も、検査は到達できる節に到達不能の警告を出す。

   そこでキーは、リテラルの形で 2 つに分ける。
   整数の形のキーは、表記を `Int32` と `Int64` のそれぞれで読んだ値の組である。
   浮動小数の形(小数点か指数があるか、接尾辞が `f64` の形)のキーは、`Float64` で読んだ値である。
   どちらの形かは、字句解析が決めた `n_is_float` で選ぶ。
   `0x1f64` は 16 進の整数 8036 なので、綴りの末尾の文字で選んではならない。
   列の型は、整数の形なら `Int32` か `Int64` に、浮動小数の形なら `Float64` に決まる。
   2 つの形が同じ列に並べば型エラーになるので、形の違うキーを比べる必要はない。
   整数の形を `Float64` で読んだ値や、`0f64` を `Int32` で読んだ値をキーに入れると、
   照合に使わない読み方の違いで、同じ値が別のキーになる。
   たとえば OCaml の `float_of_string` は `0b0` を読めない。

   読めなかった成分は `None` にする。
   整数の形では、2 つの成分がどちらも等しい表記だけが同じキーになる。
   そのため、列の型がどちらであっても、違う値が同じキーになることはない。
   `1` と `0x1` はどちらの型で読んでも 1 なので、同じパターンになる。

   `Float64` の値は、多相の比較で比べる。
   この比較は、実行時の照合が使う IEEE の `=` と同じく ±0.0 を等しいとみなす。
   `1e999` と `1e1000` は、どちらも無限大に読めるので同じキーになる。
   どちらも第11章 §11.2 が宣言の終わりに型エラーにするので、受理されるプログラムには現れない。
   NaN はリテラルとして書けないので考えない。

   読めない成分を例外にせず `None` にするのは、ここで行うのが評価ではなく検査だからである。
   網羅性検査は値を作る必要がないので、読めない成分は `None` のままキーに使えば足りる。
   網羅性検査の時点では、オーバーフローする数値リテラルのパターンはまだエラーになっていない。
   第11章(elab.ml)の `number_ty` は接尾辞と浮動小数かどうかだけを見て、`n_text` の内容は読まない。
   パターンのリテラルを型に従って読み、読めなければ型エラーにするのは、
   第11章 §11.2 の `check_number_ranges` である。
   `check_number_ranges` は、宣言の終わりの既定化(defaulting)の後に実行される。
   網羅性検査は束縛の一般化の直前に実行されるので、それより先になる。
   ここで例外を投げると、ユーザには網羅性検査の内部エラーが表示され、
   その後に出るはずの第11章の型エラーが表示されなくなる。

   残る不完全性は、どれも冗長な節を見逃す方向のものである。
   整数の形のキーは、列の型で読んだキーより細かい。
   そのため、実行時には同じ値になる 2 つの表記を別のキーにし、実際には冗長な節を見逃すことがある。
   たとえば `Int32` の列では、`case 0xFFFFFFFF` と `case -1` はどちらも `-1l` と一致する。
   しかし、`Int64` で読んだ値が違うので、この 2 つは別のキーになる。
   `Int64` の列の `4294967295` と `0xFFFFFFFF` も、`Int32` で読んだ結果が違うので別のキーになる。
   この見逃しをなくすには、列の型で読んだキーが必要である。
   しかし検査の時点では、列の型が、まだ組み込みの制約 `Integral` の付いた型変数のことがあり、
   その変数は後で `Int32` にも `Int64` にも決まることがある。
   そのため、Diktor は 2 つの読み方の組を使う。
   一方、列の型で読めない表記(`Int32` の列の `case 4294967295`)は、
   第11章 §11.2 が宣言の終わりに型エラーにする。
   そのため、受理されるプログラムでは、整数の列のリテラルはどれも列の型で読める。
   2 つの読み方の組はこの性質に頼らずに正しいので、検査の順序が変わっても誤った警告を出さない。

   ### `PCtor` は解決結果を読んで宣言順に並べ替える

   Keleut のコンストラクタパターンでは、フィールドをラベルで指定でき、フィールドを省略できる。
   たとえば `case Cons(tail = t)` と書ける(sample.kel §6)。
   省略したフィールドは `_` とみなす。
   第11章は、パターンの引数とフィールドの対応を `RCtorPat (data, ctor, field_to_arg)` として木に書き込む。
   `field_to_arg` は、フィールドの宣言位置を添字とし、実引数の位置を要素とする配列で、
   `None` が省略を表す。

   ここで宣言順に並べ直しておくと、これより後の `arity`、`sub_types`、`rebuild` は、
   引数が宣言順に並んでいることを前提にして書ける。
   `ICtor` の引数の並びと `ctor_fields` の並びは、常に同じ順序である。
   そのため、`specialize` が展開する列と `sub_types` が返す型は、同じ位置どうしが対応する。

   `PCtor` に解決結果が書かれていなければ、`convert` は `bug` で内部エラーにする。
   これはユーザのプログラムの誤りではなく第11章の実装のバグなので、
   型エラーではなく内部エラーとして報告する。 *)

(* 数値リテラルのキーを作る(§10.3)。
   整数の形か浮動小数の形かは、字句解析が決めた n_is_float で選ぶ。本文の文字からは決めない。
   0x1f64 は 16 進の整数 8036 であり、f64 は接尾辞ではないからである。
   多相の比較は ±0.0 を等しいとみなすので、Float64 の値はそのまま持てばよい *)
let norm_num (n : number) =
  if n.n_is_float then KFloat (float_of_string_opt n.n_text)
  else KInt (Int32.of_string_opt n.n_text, Int64.of_string_opt n.n_text)

(* 反例の候補 i の値が、キーの集まり keys のどれかに一致しうるなら真を返す(§10.10)。
   整数の形では、Int32 と Int64 のどちらかの読みが i に等しければ、一致しうるとみなす。
   キー全体の等しさで比べると、Int32 の列の -0xFFFFFFFF(値は 1)に対して、
   候補 1 を反例に選んでしまう *)
let may_match i keys =
  List.exists
    (function
      | KInt (a, b) -> a = Some (Int32.of_int i) || b = Some (Int64.of_int i)
      | KFloat f -> f = Some (float_of_int i))
    keys

let rec convert ((_, p) as node : T.pat) : ipat =
  match p with
  | T.PWildcard | T.PVar _ -> IWild
  | T.PBool b -> ILit (LBool b)
  | T.PText s -> ILit (LText s)
  | T.PNumber n -> ILit (LNum (norm_num n))
  | T.PAnnot (sub, _) -> convert sub
  | T.PVariant (s, sub) -> IVariant (intern s, convert sub)
  | T.PRecord (fields, rest) ->
      IRecord (List.map (fun (l, sub) -> (intern l, convert sub)) fields, rest = None)
  | T.PCtor (_, args) -> (
      (* 引数の並びは外側のパターンで束縛する。内側でもう一度分解して、
         到達しないはずの分岐に assert false を書くと、その例外には bug の [BUG] という
         接頭辞が付かず、§16.8 の最上位の例外ハンドラが、最後の節で「内部エラー」として処理する。
         そうなると、到達しないはずの場合に備えたほかの分岐と、分類もメッセージもそろわない *)
      match Tree.get_resolved node with
      | Some (Tree.RCtorPat (_, ctor, field_to_arg)) ->
          let subs =
            Array.to_list
              (Array.map
                 (fun ai -> match ai with Some i -> convert (List.nth args i).T.cap_pat | None -> IWild)
                 field_to_arg)
          in
          ICtor (ctor, subs)
      | _ -> bug "PCtor が解決されていません(elab_pat が resolved を書いていない)")

(* ## 10.4 コンストラクタ、arity、引数の型

   行列を先頭列で分割するときの単位が `ctor` である。

   | コンストラクタ | arity | 引数の型の求め方 |
   |---|---|---|
   | `CVariant l` | 1 | ヴァリアント行の `l` フィールド |
   | `CData c` | フィールド数 | 宣言表と、型引数の代入 |
   | `CLit _` | 0 | なし |
   | `CRecord ls` | ラベル数 | レコード行のフィールド型 |

   Keleut の `newtype` のコンストラクタは複数のフィールドを持てるので、
   `CData` の arity は宣言表を引いて決める。
   コンストラクタ名はグローバルに一意(第6章(decls.ml)の §6.6)なので、
   名前からコンストラクタの属するデータ型が分かる。
   `data_of_ctor` が `ctor_owner` を引いてそのデータ型を求め、
   `ctor_fields` がフィールド宣言のリストを返す。
   このように表を 2 回引けば済むので、`CData` はコンストラクタ名だけを持てばよい。

   `ctor_of` で注意が必要なのは `IRecord` だけである。
   返す `CRecord` のラベルの並びは、パターンではなく型の行から取る。
   開いたレコードパターン `{x, ...}` は型より少ないフィールドしか書かないので、
   パターンを基準にすると列数が行ごとに変わってしまう。
   行列のすべての行に共通する基準は、型の行だけである。

   `sub_types` は、`CData` のときだけ型引数を代入する。
   宣言表のフィールド型は型パラメータを `Generic` として持っているので、
   列の型の型引数を代入してから返す(`Unify.subst_params`)。
   `List[Int32]` の列を `Cons` で分割したら、
   引数の型は `Int32` と `List[Int32]` でなければならない。
   `A` と `List[A]` のままでは、入れ子のリテラルパターンと型が合わない。

   `field_type_of` と `sub_types` が作る `new_var 0` は、
   行列の列数を合わせるための仮の型変数である。
   引数の個数が宣言と食い違うなど、型検査がすでに別のエラーを出しているはずの場合にしか現れない。
   仮の型変数は `TVar` のまま残る。
   §10.9 の `close_row` が `unify` を呼ぶのは、
   `repr` の結果が `TVariant` である型の、行の末尾の行変数に対してだけである。
   そのため、仮の型変数が単一化されることはない。 *)

type ctor = CVariant of oid | CData of oid (* コンストラクタ名 *) | CLit of lit | CRecord of oid list

let data_of_ctor c = Hashtbl.find Decls.datas (Hashtbl.find Decls.ctor_owner c)

let ctor_fields c = (List.find (fun ct -> ct.Decls.ct_name = c) (data_of_ctor c).Decls.dd_ctors).Decls.ct_fields

let arity = function
  | CVariant _ -> 1
  | CData c -> List.length (ctor_fields c)
  | CLit _ -> 0
  | CRecord ls -> List.length ls

let record_labels ty =
  match repr ty with TRecord row -> List.map fst (fst (row_fields row)) | _ -> []

let ctor_of (p : ipat) ty =
  match p with
  | IWild -> None
  | ILit l -> Some (CLit l)
  | IVariant (l, _) -> Some (CVariant l)
  | ICtor (c, _) -> Some (CData c)
  | IRecord _ -> Some (CRecord (record_labels ty))

let field_type_of row label =
  match List.assoc_opt label (fst (row_fields row)) with Some t -> t | None -> new_var 0

let sub_types c ty =
  match (c, repr ty) with
  | CVariant l, TVariant row -> [ field_type_of row l ]
  | CData ctor, TCon (n, args) when Hashtbl.mem Decls.datas n ->
      let dd = Hashtbl.find Decls.datas n in
      let subst =
        try List.map2 (fun (i : var_info) a -> (i.vid, a)) dd.Decls.dd_params args with Invalid_argument _ -> []
      in
      List.map (fun f -> Unify.subst_params 0 subst f.Decls.fi_ty) (ctor_fields ctor)
  | CRecord _, TRecord row -> List.map snd (fst (row_fields row))
  | CLit _, _ -> []
  | _ -> List.init (arity c) (fun _ -> new_var 0)

(* ## 10.5 レコードの整列

   レコードパターンを行列の列に並べるときは、ラベルの重複に注意が必要である。
   レコードパターンをラベルからパターンへのマップ(`Map`)に変換し、
   型の行のラベル順に引き直す方法は、Keleut では使えない。
   タプルは `_item` ラベルの並びだからである。
   `(1, 2, 3)` のパターンは同じラベル `_item` を 3 つ持つので、
   マップにすると 3 つの要素が 1 つになってしまう。
   そうなると行列の列数が合わず、3 要素のタプルの網羅性検査を正しく行えない。

   正しい対応は、単一化の規則から決まる。
   行の中の重複ラベルは、左から順に対応させる(Scoped Labels)。
   つまり、型の k 番目の `_item` はパターンの k 番目の `_item` に対応する。
   違うラベルどうしの順序は意味を持たず、同じラベルどうしの相対的な順序だけが意味を持つ。

   そこで `align_record_pat` は、マップを使わず、同じラベルのフィールドを左から順に取り出す。
   型の行のフィールドを左から順に見て、各ラベルについて、
   パターンの側でまだ使っていない最も左の同名フィールドを取り出す。
   `used` 配列は、パターンのフィールドごとの使用済みのフラグである。
   パターンに書かれていないフィールドは `IWild` になるので、
   開いたレコードパターンも閉じたパターンと同じ列数にそろう。

   レコードは直積であって直和ではないので、
   パターンに書かれていないフィールドを `_` で埋めても場合分けは増えない。
   そのため、この整列は情報を失わずに列をそろえられる。 *)

let align_record_pat labels fields =
  let used = Array.make (List.length fields) false in
  List.map
    (fun l ->
      let rec find i = function
        | [] -> IWild
        | (l2, p) :: rest ->
            if l2 = l && not used.(i) then (
              used.(i) <- true;
              p)
            else find (i + 1) rest
      in
      find 0 fields)
    labels

(* ## 10.6 行列の操作 `specialize` と `default`

   アルゴリズム I と U は、どちらもこの 2 つの操作を使う。

   `specialize c rows` は、先頭列が `c` に一致する可能性のある行だけを残す。

   - `IWild` の行は、どのコンストラクタにも一致するので残す。
     先頭には `c` の arity の個数だけワイルドカードを並べ、列数を合わせる。
   - 同じコンストラクタの行は、引数を先頭に展開する。
     `ICtor` の引数はすでに宣言順なので、`subs @ rest` と連結するだけで済む(§10.3)。
   - 別のコンストラクタの行は取り除く。

   `default_matrix rows` は逆に、先頭列がワイルドカードの行だけを残して先頭列を取り除く。
   アルゴリズム I と、`q` の先頭がワイルドカードのときのアルゴリズム U は、
   シグネチャが完全でないとき、つまり先頭列に現れていないコンストラクタの値があるかもしれないときに、
   `default_matrix` で再帰する。
   まだ現れていないコンストラクタに一致する可能性のある行は、ワイルドカードの行だけだからである。
   §10.9 の `close_variant_rows` は `default_matrix` を使わない。
   ある列の行を閉じるかどうかを、ほかの列のパターンで絞り込まずに決めるからである。

   `specialize` は、型を受け取る第 2 引数 `_ty` を使わない。
   レコードのラベルの並びは、`CRecord ls` 自身が持っているからである。

   `default_matrix` には変数パターンの分岐がない。
   §10.2 で `PVar` を `IWild` に正規化したので、`IWild` の分岐 1 つで足りる。 *)

(* 行 row の先頭列がコンストラクタ c に一致すれば、その列を c の引数の列に置き換えた行を返す *)
let specialize_row c row =
  match row with
  | [] -> None
  | h :: rest -> (
      match (h, c) with
      | IWild, _ -> Some (List.init (arity c) (fun _ -> IWild) @ rest)
      | IVariant (l1, sub), CVariant l2 when l1 = l2 -> Some (sub :: rest)
      | ICtor (l1, subs), CData l2 when l1 = l2 -> Some (subs @ rest)
      | ILit a, CLit b when a = b -> Some rest
      | IRecord (fs, _), CRecord labels -> Some (align_record_pat labels fs @ rest)
      | _ -> None)

let specialize c _ty rows = List.filter_map (specialize_row c) rows

let default_matrix rows =
  List.concat_map (fun row -> match row with IWild :: rest -> [ rest ] | _ -> []) rows

(* ## 10.7 完全シグネチャ

   `complete_sig` は、「この型の値は、このコンストラクタのどれかで必ず始まる」と言い切れるときだけ、
   コンストラクタの一覧を返す。
   `None` は「言い切れない」という意味で、「コンストラクタがない」という意味ではない。

   | 型 | 返す値 | 理由 |
   |---|---|---|
   | 閉じたヴァリアント行 | すべてのラベル | 行の末尾が `TRowEmpty` なら、ラベルは増えない |
   | 開いたヴァリアント行 | `None` | 行変数が残るので、ラベルが増えることがある |
   | `newtype`(不透明でない) | 宣言表のすべてのコンストラクタ | 宣言が閉じている |
   | 組み込みの不透明型(`Ref` など) | `None` | コンストラクタを知らないので列挙できない |
   | `Never` | `Some []` | コンストラクタが 0 個 |
   | `Boolean` | true と false | 値は 2 つだけ |
   | レコード | 単一の `CRecord` | レコードは場合分けを作らない |
   | `Int32` / `String` など | `None` | 値を列挙しない |

   ### `Never` は節がなくても網羅的

   `Never` は値を持たない型である(sample.kel §6)。
   `dd_ctors = []` で登録されているので、`complete_sig` は `Some []` を返す。
   これは「この型の値は 0 通りのコンストラクタのどれかで始まる」、
   つまり値が存在しないという主張である。
   そのため、次の `match` は節が 0 個でも網羅的である。

   ```
   let absurd[A](n: Never): A = n match {}
   ```

   文法が空の `match` 本体を許すのも、同じ理由による。
   この `Some []` は §10.10 で使う。

   照合対象の型が未束縛の型変数のときは、`complete_sig` は `None` を返すので、
   この規則は適用されない。
   節のない `match` の照合対象がそのような型変数のときは、§10.13 の 4 つの条件を満たす場合に限り、
   検査の前にその変数と `Never` の単一化を試みる。

   ### 不透明な型は `None` を返す

   `Ref` や `Array` は、不透明なデータ型として宣言表に登録されている。
   コンストラクタを知らないので、どんな `match` を書いても、
   ワイルドカードなしでは網羅的だと判定できない。
   ここで `Some []` を返すと「`Ref` の値は存在しない」という誤った主張になり、
   網羅性の判定だけでなく、到達不能の警告も誤る。
   コンストラクタがないことと、コンストラクタを知らないことは別であり、
   `Some []` と `None` はこの 2 つを区別する。

   ### レコードの行が開いていても構わない

   レコード型の行の末尾が行変数のままでも、`Some [CRecord 既知のラベル]` を返す。
   レコードは場合分けを増やさないので、未知のフィールドが増えても、
   レコードの場合は 1 つだけだという主張は変わらない。
   ヴァリアントの開いた行が `None` になるのとは扱いが違う。
   ヴァリアントのラベルは場合を増やすが、レコードのフィールドは増やさないからである。

   `complete_sig` に `Unit` 専用の分岐がないのは、Keleut の `()` が空レコードだからである。
   `Unit` は `TRecord` の分岐で `CRecord []`(arity 0)になり、
   ほかのレコードと同じように処理される。 *)

(* Boolean の oid。intern は表を引くので、complete_sig を呼ぶたびに引かず、
   1 回だけ引く。Type.intern_map(第1章 §1.2)は消去されないので、
   モジュールの初期化時に求めてよい *)
let oid_boolean = intern "Boolean"

let complete_sig ty =
  match repr ty with
  | TVariant row -> (
      let fs, tail = row_fields row in
      match repr tail with
      | TRowEmpty -> Some (List.sort_uniq compare (List.map (fun (l, _) -> CVariant l) fs))
      | _ -> None (* 開いた行では、ラベルが増えることがある *))
  | TCon (n, _) when Hashtbl.mem Decls.datas n ->
      let dd = Hashtbl.find Decls.datas n in
      if dd.Decls.dd_opaque then None else Some (List.map (fun ct -> CData ct.Decls.ct_name) dd.Decls.dd_ctors)
  | TCon (n, []) when n = oid_boolean -> Some [ CLit (LBool true); CLit (LBool false) ]
  | TRecord row -> Some [ CRecord (List.map fst (fst (row_fields row))) ]
  | _ -> None

(* ## 10.8 `rebuild` による反例の組み立て直し

   アルゴリズム I は、行列を分割しながら再帰し、列がなくなったところで空のベクトルを反例として返す。
   再帰から戻る途中で、それを元の列数のパターンに組み立て直すのが `rebuild` である。
   `rebuild c ws` の `ws` は、コンストラクタ `c` の引数と残りの列を連結した 1 本のリストである。
   `rebuild` は、`ws` の先頭の arity 個を引数にして `c` のパターンを作り、残りの列の前に置く。

   `split_at` は、先頭の n 個とその残りを 1 回の走査で返す。
   OCaml の標準ライブラリにはなく、`List.filteri` などでは書きにくいので、ここで定義する。

   `split_at` は `ws` が短くても例外を投げないが、`rebuild` 全体が例外を投げないわけではない。
   `CRecord` の分岐の `List.combine ls fs` は長さが違えば `Invalid_argument` を投げ、
   `CVariant` の分岐の `List.hd ws` は空リストに対して `Failure` を投げる。
   `rebuild` は、行列とベクトルと型のリストの列数が常に等しいという §10.11 の不変条件に依存している。
   この不変条件が破れたら、内部エラーになる。
   反例の表示のためだけに、この場合に備えた分岐を追加することはしない。

   `IRecord` の第 2 引数には、呼び出し元が `~closed` で渡した値を置く。
   呼び出し元の `missing` は、その列の型を `record_closed` で調べて渡す。
   `record_closed` は、レコード型の行の末尾が空の行なら真を返す。
   末尾が行変数なら、注釈で固定された行変数、一般化された行変数、未束縛の単一化変数のどれでも偽を返す。
   閉じた行の反例は、すべてのフィールドを書いたレコードである。
   これが、§10.12 でレコードをタプルの形で表示する条件の 1 つを満たす。
   開いた行の反例は、検査の時点で分かっているフィールドだけを書いたレコードで、
   値はほかのフィールドを持っていてもよい。
   これをタプルの形で表示すると、ソースに書いたときに行を閉じるパターンになる。
   そのパターンは、注釈で固定された行変数とは型が合わず、
   注釈のない引数では関数の型を狭める。
   そこで、開いた行の反例はレコードの記法のまま表示する(§10.12)。

   行が開いているかどうかは、検査の時点の型で決める。
   未束縛の行変数は、検査の後で、同じ宣言の中の単一化によって空の行に決まることがある。
   そのときも、反例はレコードの記法のままである。
   レコードの記法のパターンは閉じた行のレコードにも書けるので、反例としては正しい。

   開閉を `CRecord` に持たせることはしない。
   `CRecord` は `ctor_of` と `complete_sig` の両方が作り、`List.mem` で比べるので、
   持たせた値が 2 か所でそろっていなければ、シグネチャが完全かどうかの判定が変わる。
   `rebuild` の引数にすれば、判定には関わらない。
   レコード以外のコンストラクタでは、`~closed` を使わない。 *)

(* 先頭の n 個とその残りに分ける。標準ライブラリにはなく、List.filteri などでは書きにくい。
   ws が n より短くても例外を投げない。§10.11 の不変条件が破れたときに、
   ここで別の例外を増やさないためである *)
let rec split_at n xs =
  if n = 0 then ([], xs)
  else
    match xs with
    | [] -> ([], [])
    | x :: tl ->
        let a, b = split_at (n - 1) tl in
        (x :: a, b)

(* レコード型の行の末尾が空の行なら真を返す。レコード型でなければ真を返す *)
let record_closed ty =
  match repr ty with
  | TRecord row -> ( match repr (snd (row_fields row)) with TRowEmpty -> true | _ -> false)
  | _ -> true

let rebuild ~closed c ws =
  match c with
  | CVariant l -> IVariant (l, List.hd ws) :: List.tl ws
  | CData l ->
      let args, rest = split_at (arity (CData l)) ws in
      ICtor (l, args) :: rest
  | CLit l -> ILit l :: ws
  | CRecord ls ->
      let fs, rest = split_at (List.length ls) ws in
      IRecord (List.combine ls fs, closed) :: rest

(* ## 10.9 構造的ヴァリアントの行を閉じる

   行多相のヴァリアントには固有の問題がある。
   `#Lft(n)` の型は `#Lft(τ) | R` と開いているので、
   `match` を書いた時点では、ほかにどんなラベルがあるかが分からない。
   開いたままだと `complete_sig` は常に `None` を返し、
   構造的ヴァリアントに対するどの `match` にもワイルドカードの節が必要になる。

   そこで、ある列にワイルドカードの節がなければ、その列の型の行を閉じる、という規則を置く。
   ユーザが `case _` を書かなかったことを、書いた節ですべての場合を挙げたという意思表示とみなし、
   行の末尾の行変数を `TRowEmpty` に単一化する。
   これにより、次の `t` の型は `#Lft(Int32) | #Rgt(A)` に決まり、ワイルドカードなしで網羅的になる。

   ```
   let closed = fn(t) => t match { case #Lft(n) => n + 0  case #Rgt(_) => 0 }
   ```

   逆に `case _` を書けば行は開いたまま(`#Lft(Int32) | R1`)で、
   その関数は、より多くのラベルを受け取れる多相な関数になる。
   ユーザは、どちらにするかをワイルドカードの有無で選べる。

   `close_variant_rows` がある列の型の行を閉じるのは、
   パターン行列に行が 1 つ以上あり(`rows <> []`)、
   その列がワイルドカードになっている行が 1 つもない(`has_default` が偽の)ときである。
   パターン行列に行が 1 つもないとき(節がすべてガード付きの `match` など)と、
   その列がワイルドカードになっている行が 1 つでもあるときは、型の行を閉じない。
   パターン行列に行がないときと、どの行でもその列がワイルドカードのときは、
   列にコンストラクタが 1 つも現れておらず、ユーザはその列について何も主張していない。
   ワイルドカードの行とコンストラクタの行が混ざっているときは、
   ワイルドカードの節があるので、上の規則のとおり閉じない。
   コードには `roots <> []` の条件もあるが、これは判定を変えない。
   `rows <> []` のときにその列がワイルドカードになっている行がなければ、
   どの行の先頭もコンストラクタなので、`roots` は空にならない。

   `close_variant_rows` は、列を 1 つずつ取り出して、その列だけで判定する。
   ほかの列のパターンで行を絞り込むことはしない。
   網羅性の判定(§10.10)のように左の列から順に絞り込むと、列の順序で型が変わる。
   たとえば `case (true, #A)` と `case (false, _)` では、
   1 番目の列の `true` で絞り込んだ行列に 2 番目の列のワイルドカードがなく、行を閉じることになる。
   2 つの列を入れ替えた `case (#A, true)` と `case (_, false)` では閉じない。
   レコードの列は型の行に並ぶフィールドの順なので、
   型に書いたフィールドの順序で、受理されるかどうかが変わってしまう(LangSpec §18.3 に反する)。

   1 つの列の中では、コンストラクタごとに specialize して、入れ子の位置の列をたどる。
   その位置に来る値は、同じコンストラクタを書いた行か、
   その位置を囲む位置がワイルドカードの行だけが受け取るからである。
   `specialize` は、囲む位置がワイルドカードの行を、中の位置もすべてワイルドカードの行に展開する。
   そのため、`case Some(#A)` と `case _` では、`Some` の中の行を閉じない。

   行を閉じる操作は型を書き換えるので、いつ実行するかで結果が変わる。
   そのため、§10.13 の検査キューが必要になる。

   宣言した `newtype` を使えば型は最初から閉じているので、行を閉じる操作も型注釈も不要である。
   構造的ヴァリアントは、宣言を書くほどでもない、その場限りの場合分けに使う型である。 *)

let close_row ty =
  match repr ty with
  | TVariant row -> ( match row_tail_var row with Some tv -> Unify.unify (TVar tv) TRowEmpty | None -> ())
  | _ -> ()

let rec close_variant_rows rows tys =
  match tys with
  | [] -> ()
  | ty :: tys_tail ->
      if rows <> [] then (
        close_column (List.map List.hd rows) ty;
        close_variant_rows (List.map List.tl rows) tys_tail)

and close_column col ty0 =
  let ty0 = repr ty0 in
  let has_default = List.mem IWild col in
  let roots = List.sort_uniq compare (List.filter_map (fun h -> ctor_of h ty0) col) in
  if (not has_default) && roots <> [] then close_row ty0;
  let ty = repr ty0 in
  List.iter (fun c -> close_variant_rows (specialize c ty (List.map (fun h -> [ h ]) col)) (sub_types c ty)) roots

(* ## 10.10 アルゴリズム I による反例の構成

   `missing rows tys` は、`rows` のどの行にも一致しない値を、パターンの形で 1 つ返す。
   返り値が `None` なら網羅的で、`Some w` なら `w` が反例である。

   再帰は、列がなくなったところで終わる。
   行が 1 つでも残っていれば、どの値もその行に一致するので `None` を返す。
   行が 1 つもなければ、空のベクトルが反例になる。

   列が残っているときの処理は、先頭の列のシグネチャが完全かどうかで分かれる。

   - 完全なら、コンストラクタごとに specialize した行列で再帰し、
     最初に見つかった反例を `rebuild` で元の列数のパターンに組み立て直す。
     すべてのコンストラクタで `None` なら網羅的である。
   - 完全でなければ、`default_matrix` で再帰する。
     反例が返ってきたら、その先頭に、
     シグネチャのうちまだパターンに現れていないコンストラクタを置く。
     シグネチャが `None` の型では、小節「整数、浮動小数、文字列の反例」で述べる値か、
     ワイルドカードを置く。

   ### 名前で書けないコンストラクタは置かない

   完全でない列に置くコンストラクタは、`match` の位置から名前で書けるとは限らない。
   module の非公開の `newtype` の値は、公開の型エイリアスや関数を通って module の外に出る。
   ほかの単位の `newtype` の値も、型を import していない単位に届く。
   そのコンストラクタを反例に示しても、ユーザは節に書けない。
   書けば、可視性のエラーか、未知のコンストラクタのエラーになる。

   そこで、置くコンストラクタが `newtype` のもので、
   どの節もその列にコンストラクタを書いておらず(`roots` が空)、
   `Decls.ctor_writable` が偽なら、コンストラクタの代わりにワイルドカードを置く。
   `roots` が空の列では、どの行もその列がワイルドカードである。
   `default_matrix` の反例 `w` は残りの列だけで決まっているので、
   その列の値が何であっても、`_ :: w` に当てはまる値はどの節にも一致しない。
   したがって、ワイルドカードを置いた反例は正しい。

   `roots` が空でなければ、`ctor_writable` が偽でもコンストラクタを置く。
   このときワイルドカードを置くと、節が覆っている値まで反例に含めてしまう。
   コンストラクタを名前で書けるかどうかは所有する型ごとに決まるので、
   節がその型のコンストラクタを書けたのなら、残りのコンストラクタも書ける。

   `ctor_writable` は、第6章の `current_module` と `current_unit` を読む。
   `missing` を呼ぶ側は、`match` を書いた位置の module と単位を、この 2 つに設定しておく。
   検査キューの項目は、追加した時点の値を持ち運ぶ(§10.13)。

   ### `Some []` を先に判定する

   シグネチャが完全かどうかは `sig_complete` が判定し、§10.11 の `useful` も同じ関数を使う。
   `sig_complete` は、コンストラクタが 0 個のシグネチャ `Some []` を先に判定して真を返す。
   コンストラクタが 0 個の型では、節が 0 個でもすべてのコンストラクタを覆っている。

   完全性の条件に `roots <> []` を加えると、コンストラクタが 0 個の型で答えが逆になる。
   `Never` に対する `n match {}` は `roots` も空なので、網羅的なのに、
   `_` が漏れているという網羅漏れの警告を出してしまう。
   一方、`Some s` の分岐に `roots <> []` の条件は不要である。
   この分岐に来る `s` は空でないので、`roots` が空なら `List.for_all` は必ず偽になる。

   ### 整数、浮動小数、文字列の反例

   シグネチャが `None` の型(`Int32` など)では、使われていないコンストラクタを一覧から選べない。
   そこで、まだパターンに現れていない値を候補の並びから探し、具体的な反例にする。
   `case 0 => ... case 1 => ...` に対しては、`_` が漏れていると示すより、
   `2` が漏れていると示すほうが役に立つ。
   候補の並びは 3 通りある。

   - 整数：0, 1, 2, …(`string_of_int`)
   - 浮動小数：0.0, 1.0, 2.0, …(表示は `%.1f`)
   - 文字列：空文字列, a, aa, …(`String.make i` による a の繰り返し)

   どの場合も `roots`(パターンに現れたリテラル)は有限なので、探索は必ず止まる。
   列のパターンに数値のリテラルも文字列のリテラルも現れていなければ、
   候補を探さずにワイルドカードを置く。

   整数の候補 `i` は、`Int32` と `Int64` のどちらかで読んだ値が `i` に等しいリテラルがあれば飛ばす。
   §10.3 のキー全体の等しさで比べてはならない。
   `Int32` の列の `-0xFFFFFFFF` は 1 に一致するが、`Int64` で読んだ値は -4294967295 なので、
   候補 `1` のキーとは一致しない。
   キー全体で比べると、すでに覆われている `1` を反例として示してしまう。
   どちらかの読み方で一致する候補を飛ばせば、列の型がどちらでも、残った候補はどの節にも一致しない。
   その代わり、正しい反例になる候補を飛ばすことがある。
   たとえば `Int64` の列の `case 0` と `case -0xFFFFFFFF` に対して、`1` でなく `2` を示す。
   浮動小数の候補は、`Float64` で読んだ値と比べる。
   1 つのリテラルが飛ばす候補は多くても 2 つなので、探索は必ず止まる。

   反例として表示するのは、キーではなく候補の表記である。
   キーは同値判定のための内部表現なので、表示用の `LShown` を別に設ける。

   整数と浮動小数のどちらの候補を使うかは、列に現れたリテラルの形で決める。
   `fn(x) => x match { ... }` のように、注釈のない引数を照合対象とする `match` では、
   網羅性検査が宣言の終わりの既定化より先に実行されるので、
   列の型がまだ決まっていないことがある。
   リテラルの形で決めれば、列の型を見なくても、その列に書ける表記の候補を選べる。 *)

let roots_of rows ty =
  List.sort_uniq compare (List.concat_map (fun r -> match r with h :: _ -> Option.to_list (ctor_of h ty) | [] -> []) rows)

(* シグネチャが完全なら真を返す。
   Some [] は、コンストラクタが 0 個の型(Never)のシグネチャで、節がなくても網羅的である。
   Some s の分岐に roots <> [] の条件は不要である。
   s は空でないので、roots が空なら List.for_all は必ず偽になる(§10.10) *)
let sig_complete sig_ roots =
  match sig_ with
  | Some [] -> true
  | Some s -> List.for_all (fun c -> List.mem c roots) s
  | None -> false

(* 検査中の項目で、missing と useful がした仕事の量と、結果の表を引くための費用。
   仕事の量は、呼び出しごとに行列の行の数に 1 を足した値を数え、表に当たったときは、
   覚えていた結果を求めたときの量を足す。表がなかったときの仕事の量を超えない。
   費用は、表のキーを作るために読んだパターンの数と、
   表の中の同じハッシュ値の項目とキーを比べるために読むパターンと型の数である *)
let memo_work = ref 0
let memo_cost = ref 0

(* 仕事の量の上限。当たったときに足す量は指数的に増えうるので、この値で止める *)
let memo_work_max = max_int / 2

(* 仕事の量に w を足す。和が上限を超えるときは、上限にする *)
let add_work w = memo_work := if w >= memo_work_max - !memo_work then memo_work_max else !memo_work + w

(* 費用の限度。
   表のキーを作るには、行列の全体を読む。
   行の末尾を共有する行列では、これは missing と useful の 1 回の呼び出しの仕事より大きく、
   表に当たらない形や小さい形では、費用が検査の時間より大きくなりうる。
   そこで、費用 memo_cost が、memo_free と仕事の量 memo_work の memo_share 分の 1 の和を
   超えている間は、表を引かない。引かなくても答えは変わらない。
   仕事の量は表がなかったときの量を超えないので、費用は、項目ごとに、
   表がなかったときの仕事の量の memo_share 分の 1 と、memo_free と、
   最後に引いた 1 回の分(キーを作る量と、項目を 1 つ比べる量)の和までである。
   表が効く形では、当たるたびに省いた仕事の量が足されるので、限度に掛からない *)
let memo_free = 262144
let memo_share = 4
let memo_over () = !memo_cost > memo_free + (!memo_work / memo_share)

(* 行がワイルドカードだけからなれば真を返す *)
let rec all_wild = function [] -> true | IWild :: rest -> all_wild rest | _ -> false

(* 行のどれかが、ワイルドカードだけからなれば真を返す。
   そのような行は specialize でも default_matrix でも残り、列がなくなったときに行列を空でなくする。
   したがって、この行列に対して missing は None を、useful は偽を返す。
   missing と useful は、そのような行のない行列だけを受け取る。
   はじめの行列は呼ぶ側がこの関数で調べ、再帰の先の行列は specialize_cut が調べる *)
let has_wild_row rows = List.exists all_wild rows

(* specialize c ty rows を求める。ただし、結果にワイルドカードだけの行ができるなら None を返す。
   rows にワイルドカードだけの行がないとき、結果のそのような行は、
   先頭列がワイルドカードでない行からしかできない。
   先頭列がワイルドカードの行は、残りの列にワイルドカードでないパターンを持ち、それは結果の行にも残る。
   そこで、先頭列がワイルドカードでない行の結果だけを調べる。
   default_matrix は先頭列がワイルドカードの行だけを残すので、その結果は調べなくてよい *)
let rec specialize_cut c acc = function
  | [] -> Some (List.rev acc)
  | ((IWild :: _) as row) :: rows -> (
      match specialize_row c row with Some r -> specialize_cut c (r :: acc) rows | None -> specialize_cut c acc rows)
  | row :: rows -> (
      match specialize_row c row with
      | Some r -> if all_wild r then None else specialize_cut c (r :: acc) rows
      | None -> specialize_cut c acc rows)

(* 2 つの型が同じ構造なら真を返す。型変数は、同じ変数のときだけ等しい。
   missing と useful が列の型から読むのは repr の後の構造だけなので、
   この意味で等しい型の列は、同じ行列に同じ答えを与える。
   比べた型の数を費用に足す *)
let rec same_ty a b =
  incr memo_cost;
  a == b
  ||
  let a = repr a and b = repr b in
  a == b
  ||
  match (a, b) with
  | TCon (n, xs), TCon (m, ys) -> n = m && same_tys xs ys
  | TApp (f, x), TApp (g, y) -> same_ty f g && same_ty x y
  | TArrow (a1, r1, e1), TArrow (a2, r2, e2) -> same_ty a1 a2 && same_ty r1 r2 && same_ty e1 e2
  | TRecord r, TRecord s | TVariant r, TVariant s -> same_ty r s
  | TRowEmpty, TRowEmpty -> true
  | TRowExtend (l, f, r), TRowExtend (m, g, s) -> l = m && same_ty f g && same_ty r s
  | TVar r, TVar s -> r == s
  | _ -> false

and same_tys xs ys =
  xs == ys
  || match (xs, ys) with [], [] -> true | x :: xs, y :: ys -> same_ty x y && same_tys xs ys | _ -> false

(* 型のハッシュ値。先頭の構成子だけを読む。
   同じ値になる型の区別は、same_ty に任せる *)
let hash_ty ty =
  match repr ty with
  | TCon (n, _) -> n
  | TRowExtend (l, _, _) -> l
  | TRecord _ -> 1
  | TVariant _ -> 2
  | TArrow _ -> 3
  | TApp _ -> 4
  | TVar _ -> 5
  | TRowEmpty -> 6

(* 枝分かれする位置。行列 k_rows、ベクトル k_q(missing では空)、列の型の並び k_tys を持つ。
   結果の表のキーでもあり、そのときは、全体のハッシュ値 k_hash と、
   ハッシュ値を作るために読んだパターンの数 k_size を持つ。
   k_start は、この位置の結果を覚えるときに、結果を求め始めたときの仕事の量を持つ。
   覚えないときは負である。
   枝分かれの間に要る値をこのレコードにまとめるのは、再帰の 1 段が使うスタックを小さくするためである *)
type memo_key = {
  k_hash : int;
  k_size : int;
  k_rows : ipat list list;
  k_q : ipat list;
  k_tys : ty list;
  mutable k_start : int;
}

(* 標準の Hashtbl.hash は値の先頭の一部しか読まないので、行列の全体を読むハッシュ関数を別に書く。
   読んだパターンの数を費用に足す *)
let rec hash_ipat h p =
  incr memo_cost;
  match p with
  | IWild -> (h * 31) + 1
  | ILit l -> (((h * 31) + 2) * 31) + Hashtbl.hash l
  | IVariant (l, sub) -> hash_ipat ((((h * 31) + 3) * 31) + l) sub
  | ICtor (c, subs) -> List.fold_left hash_ipat ((((h * 31) + 4) * 31) + c) subs
  | IRecord (fs, closed) ->
      List.fold_left (fun h (l, p) -> hash_ipat ((h * 31) + l) p) ((h * 31) + if closed then 5 else 6) fs

let hash_row h row = List.fold_left hash_ipat ((h * 31) + 7) row

let memo_key rows q tys =
  let c0 = !memo_cost in
  let h = List.fold_left hash_row 17 rows in
  let h = hash_row h q in
  let h = List.fold_left (fun h ty -> (h * 31) + hash_ty ty) h tys in
  { k_hash = h land max_int; k_size = !memo_cost - c0; k_rows = rows; k_q = q; k_tys = tys; k_start = -1 }

(* 表は、同じハッシュ値の項目のキーを、引くキーと 1 つずつ比べる。
   比べるたびに、引くキーの大きさに 1 を足した値と、比べた型の数を費用に足す。
   2 つ目からは、費用が限度を超えていたら、比べるのをやめて、外れとする(memo_cut)。
   同じ行列で列の型だけが違う位置は同じハッシュ値を持つので、比べる量にも限度が要る。
   1 つ目を必ず比べるのは、キーを作った直後は費用が限度を超えていることが多く、
   そこでやめると、覚えた結果に当たらなくなるからである。
   等しいキーを比べずに外れとしても、表に当たらないだけで、答えは変わらない *)
let memo_first = ref true
let memo_cut = ref false

module Memo = Hashtbl.Make (struct
  type t = memo_key

  let go_on () =
    if !memo_first then memo_first := false else if memo_over () then memo_cut := true;
    not !memo_cut

  (* リテラルのキーは浮動小数を含むので、= ではなく compare で比べる *)
  let equal a b =
    a.k_hash = b.k_hash
    && go_on ()
    && (memo_cost := !memo_cost + a.k_size + 1;
        same_tys a.k_tys b.k_tys)
    && compare a.k_q b.k_q = 0
    && compare a.k_rows b.k_rows = 0

  let hash k = k.k_hash
end)

(* 表の項目の数の上限 *)
let memo_max = 65536

(* 表が覚えるキーの大きさ(k_size)に 1 を足した値の合計の上限。
   キーは行列とベクトルを持つので、表が使うメモリは、項目の数と、この合計で決まる。
   新しい結果を覚えると項目の数かこの合計が上限を超えるときは、表を空にしてから覚える。
   空にせずに覚えるのをやめると、表が深い位置の結果で埋まった後は、浅い位置の結果を覚えられず、
   同じ部分行列を調べ直す回数が減らないからである。
   空にすると、消えた結果は、次に同じ位置に来たときに求め直す。
   1 つで上限を超える結果は覚えない *)
let memo_size_max = 524288

(* 1 回しか現れていない行列のハッシュ値を覚える個数の上限。超えたら、はじめて現れた行列の結果も覚える *)
let memo_seen_max = 4 * memo_max

(* 結果の表。m_tbl は、キーから、結果と、それを求めたときの仕事の量を引く。
   m_size は、覚えたキーの大きさに 1 を足した値の合計である。
   m_seen は、1 回だけ現れたキーのハッシュ値である。
   結果を覚えるのは、同じハッシュ値のキーが 2 回目に現れたときからである。
   同じ部分行列が現れない形では、行列を 1 つも覚えずに済む。
   覚えるかどうかを決めるだけなので、ハッシュ値が衝突しても答えは変わらない *)
type 'a memo = { m_tbl : ('a * int) Memo.t; mutable m_size : int; m_seen : (int, unit) Hashtbl.t }

let new_memo () = { m_tbl = Memo.create 16; m_size = 0; m_seen = Hashtbl.create 16 }

(* 表を引いた結果。Hit は当たりで、値は覚えていた結果である。
   Miss は外れで、値は枝分かれする位置である。結果を覚える位置では、k_start が 0 以上である *)
type 'a probe = Hit of 'a | Miss of memo_key

(* 枝分かれする位置の結果を、表 m から引く。sig_ は先頭列のシグネチャである。
   表を置いていないときと、費用が限度を超えている間は、引かない。
   同じハッシュ値の項目と比べるのを途中でやめたときは、この位置の結果を覚えない。
   コンストラクタが 1 個以下の列は枝分かれしないので、引かない。
   同じ部分行列を何度も調べるのは、枝分かれの先だけだからである *)
let memo_look m sig_ rows q tys =
  match (m, sig_) with
  | Some m, _ :: _ :: _ when not (memo_over ()) -> (
      let k = memo_key rows q tys in
      memo_first := true;
      memo_cut := false;
      match Memo.find_opt m.m_tbl k with
      | Some (r, w) ->
          add_work w;
          Hit r
      | None ->
          if !memo_cut then ()
          else if Hashtbl.mem m.m_seen k.k_hash || Hashtbl.length m.m_seen >= memo_seen_max then k.k_start <- !memo_work
          else Hashtbl.replace m.m_seen k.k_hash ();
          Miss k)
  | _ -> Miss { k_hash = 0; k_size = 0; k_rows = rows; k_q = q; k_tys = tys; k_start = -1 }

(* 位置 k の結果 r を、表 m に覚えて、r を返す。k が結果を覚える位置でなければ、覚えない。
   覚えると上限(memo_max、memo_size_max)を超えるときは、先に表を空にする *)
let memo_store m k r =
  (match m with
  | Some m when k.k_start >= 0 ->
      let n = k.k_size + 1 in
      if n <= memo_size_max then (
        if Memo.length m.m_tbl >= memo_max || n > memo_size_max - m.m_size then (
          Memo.reset m.m_tbl;
          m.m_size <- 0);
        m.m_size <- m.m_size + n;
        Memo.replace m.m_tbl k (r, !memo_work - k.k_start))
  | _ -> ());
  r

(* 検査中の項目の表。check_entry と check_entry_here が置く。
   missing の表は missing を呼ぶ間だけ、useful の表は節ごとに作り直して置く。
   節が違えば、行列かベクトル q が違い、同じキーはほとんど現れないからである。
   missing の答えは、行列と列の型のほかに、Decls.ctor_writable が読む module と単位で決まり、
   この 2 つは 1 つの項目の検査の間は変わらない *)
let memo_missing : ipat list option memo option ref = ref None
let memo_useful : bool memo option ref = ref None

(* missing は、ワイルドカードだけの行のない行列を受け取る(has_wild_row)。
   完全なシグネチャを持つ列での枝分かれは、missing_cases に分けて書く。
   missing_cases は、コンストラクタごとに、specialize した行列にワイルドカードだけの行ができなければ
   missing を呼ぶ。できるなら、その行列に反例はないので、呼ばずに次のコンストラクタへ進む。
   枝分かれの 1 段でスタックに残るのは、missing_cases の、位置とコンストラクタの並びだけを持つフレームである *)
let rec missing rows tys =
  match tys with
  | [] ->
      add_work 1;
      if rows = [] then Some [] else None
  | ty :: tys_tail -> (
      add_work (List.length rows + 1);
      let ty = repr ty in
      let roots = roots_of rows ty in
      let sig_ = complete_sig ty in
      match sig_ with
      | Some s when sig_complete sig_ roots -> (
          match memo_look !memo_missing s rows [] (ty :: tys_tail) with Hit r -> r | Miss k -> missing_cases k s)
      | _ -> (
        match missing (default_matrix rows) tys_tail with
        | None -> None
        | Some w ->
            let head =
              match sig_ with
              | Some s -> (
                  match List.find_opt (fun c -> not (List.mem c roots)) s with
                  | Some (CData d) when roots = [] && not (Decls.ctor_writable d) -> IWild
                  | Some c -> List.hd (rebuild ~closed:(record_closed ty) c (List.init (arity c) (fun _ -> IWild)))
                  | None -> IWild)
              | None -> (
                  (* シグネチャが None の型(Int32/Int64/Float64/String)では、まだ
                     パターンに現れていない値を候補の並びから探して具体的な反例にする。
                     表示するのは Keleut のリテラルとして読める表記で、キー(§10.3)は表示しない *)
                  let used_num = List.filter_map (function CLit (LNum n) -> Some n | _ -> None) roots in
                  let used_txt = List.filter_map (function CLit (LText s) -> Some s | _ -> None) roots in
                  if used_txt <> [] then
                    (* 候補の並びは空文字列, a, aa, …。roots は有限なので、探索は必ず止まる *)
                    let rec fresh i =
                      let s = String.make i 'a' in
                      if List.mem s used_txt then fresh (i + 1) else s
                    in
                    ILit (LText (fresh 0))
                  else if used_num = [] then IWild
                  else
                    (* 整数の形と浮動小数の形は型検査で同じ列に混ざらないので、列の型を見なくても、
                       キーの種別で候補の表記を選べる。
                       整数の候補は 0, 1, 2, …、浮動小数の候補は 0.0, 1.0, 2.0, … である *)
                    let rec fresh i = if may_match i used_num then fresh (i + 1) else i in
                    let i = fresh 0 in
                    let is_float = List.exists (function KFloat _ -> true | KInt _ -> false) used_num in
                    ILit (LShown (if is_float then Printf.sprintf "%.1f" (float_of_int i) else string_of_int i)))
            in
            Some (head :: w)))

and missing_cases k = function
  | [] -> memo_store !memo_missing k None
  | c :: cs -> (
      match specialize_cut c [] k.k_rows with
      | None -> missing_cases k cs
      | Some rows -> (
          let ty = List.hd k.k_tys in
          match missing rows (sub_types c ty @ List.tl k.k_tys) with
          | Some w -> memo_store !memo_missing k (Some (rebuild ~closed:(record_closed (List.hd k.k_tys)) c w))
          | None -> missing_cases k cs))

(* ## 10.11 アルゴリズム U による冗長な節の検出

   冗長な節は `useful` で検出する。
   `useful rows q tys` は、`rows` のどの行にも一致せず、`q` には一致する値があれば真を返す。
   i 番目の節を調べるときは、`rows` にそれより前のガードのない節をすべて入れ(§10.13)、
   `q` に i 番目の節を置く。
   偽が返れば、i 番目の節まで進む値はないので、その節は冗長である。

   構造は `missing` とほぼ同じである。
   違うのは、行列を分割するコンストラクタを `q` の先頭から決める点である。

   - `q` の先頭がコンストラクタなら、
     そのコンストラクタで行列と `q` の両方を specialize して再帰する。
   - `q` の先頭がワイルドカードなら、シグネチャが完全なときだけコンストラクタごとに調べ、
     どれか 1 つでも真なら真を返す。
     完全でなければ `default_matrix` で再帰する。

   列がなくなったときの `rows = []` は、どの行にも覆われていない値が残っていることを表す。

   ここでも `sig_complete` が `Some []` を先に判定する。
   `q` が `Never` を受ける位置でワイルドカードなら、調べるコンストラクタがなく、`useful_cases` が偽を返すので、
   `useful` は偽を返し、その節は到達不能と報告される。
   値を持たない型を受ける節は、どの値に対しても実行されないので、この報告は正しい。

   `List.hd q` が安全なのは、`q` の長さが常に `tys` の長さと等しいからである。
   `specialize` と `sub_types` は `q` と `tys` を同じだけ長くし、
   `default_matrix` で再帰するときは `List.tl` と `tys_tail` が同じだけ短くする。
   行列の各行、ベクトル `q`、型のリスト `tys` は、常に同じ長さである。 *)

(* missing と同じに、ワイルドカードだけの行のない行列を受け取り、枝分かれは useful_cases に分けて書く *)
let rec useful rows q tys =
  match tys with
  | [] ->
      add_work 1;
      rows = []
  | ty :: tys_tail -> (
      add_work (List.length rows + 1);
      let ty = repr ty in
      match ctor_of (List.hd q) ty with
      | Some c -> (
          let q2 = match specialize_row c q with Some q2 -> q2 | None -> bug "useful: specialize q" in
          match specialize_cut c [] rows with
          | None -> false
          | Some rows -> useful rows q2 (sub_types c ty @ tys_tail))
      | None -> (
          let roots = roots_of rows ty in
          let sig_ = complete_sig ty in
          match sig_ with
          | Some s when sig_complete sig_ roots -> (
              match memo_look !memo_useful s rows q (ty :: tys_tail) with Hit r -> r | Miss k -> useful_cases k s)
          | _ -> useful (default_matrix rows) (List.tl q) tys_tail))

and useful_cases k = function
  | [] -> memo_store !memo_useful k false
  | c :: cs -> (
      match specialize_cut c [] k.k_rows with
      | None -> useful_cases k cs
      | Some rows ->
          let ty = List.hd k.k_tys in
          if useful rows (List.init (arity c) (fun _ -> IWild) @ List.tl k.k_q) (sub_types c ty @ List.tl k.k_tys) then
            memo_store !memo_useful k true
          else useful_cases k cs)

(* ## 10.12 反例の表示

   反例は `ipat` のまま出しても読めないので、ソースの構文に戻して表示する。
   第9章(show.ml)が型に対して行っていることを、パターンに対して行う。

   糖衣構文に戻す箇所は 2 つある。

   - **ペイロードのないヴァリアント**：`#Even` の内部表現は `IVariant (l, IRecord ([], true))` で、
     空レコード(`Unit`)を引数に取る形である。
     これを `#Even(())` ではなく `#Even` と表示する。
   - **タプル**：閉じたレコードで、すべてのフィールドのラベルが `_item` なら、
     `(a, b)` と括弧で並べる。
     そうでなければ波括弧のレコード記法で書く。
     `(false, false)` という反例はこの分岐で表示される。
     `{_item = false, _item = false}` と表示すると、ユーザにはタプルの反例だと読み取りにくい。

   どちらも、閉じたレコードだけが対象である。
   行の末尾が開いているレコードの位置(§10.8)は、ラベルが `_item` だけでも波括弧のレコード記法で書く。
   `{_item: Boolean extends R}` の反例は `{_item = false}` で、`(false,)` ではない。
   分かっているフィールドがなければ `{}` と書き、
   それをペイロードに持つヴァリアントは `#A({})` と書く。
   sample.kel §4(sample.kel:187)は、開いた行をタプルの表記に戻さないと定めている。

   1 要素のタプルは、`(a,)` と末尾にカンマを付けて表示する(sample.kel:182)。
   `(false)` はパターンとしてはグループ化なので、
   そのままソースに書いても 1 要素のタプルのパターンにならないからである。
   第9章 §9.3(型)と第12章 §12.7(値)も同じ規則に従う。
   sample.kel §4(sample.kel:179-180)は、タプルの表記に戻す対象を、
   型の表示、型エラーのメッセージ、実行時エラーに出る値、網羅漏れの警告の反例の 4 つと定めている。
   本章の反例は、その 4 つ目にあたる。

   フィールドが空で閉じているレコードは `()` と表示する。
   これは `Unit` の値そのものなので、タプルの規則より先に判定する。
   パターンの位置で空の行を `()` と書くのは、仕様の書き分けに従っている(sample.kel:182)。
   型の位置に出る `{}` とは表記が違うが、指すものは同じである(sample.kel:183-185)。

   Keleut はタプル専用の型(`TTuple`)を持たず、タプルを `_item` 行の糖衣構文として表す(第1章)。
   型を単純にした分、表示するときにタプルの表記へ戻す処理が必要になり、
   本章と第9章と第12章がそれぞれ行う。 *)

let show_lit = function
  | LBool b -> string_of_bool b
  | LText s -> "\"" ^ String.escaped s ^ "\""
  | LShown s -> s
  | LNum _ -> bug "反例に数値のキーが現れました(第10章の 10.10 節は LShown を使う)"

let rec show_ipat = function
  | IWild -> "_"
  | ILit l -> show_lit l
  | IVariant (l, IRecord ([], true)) -> "#" ^ display_of l
  | IVariant (l, sub) -> "#" ^ display_of l ^ "(" ^ show_ipat sub ^ ")"
  | ICtor (c, []) -> display_of c
  | ICtor (c, subs) -> display_of c ^ "(" ^ String.concat ", " (List.map show_ipat subs) ^ ")"
  | IRecord ([], true) -> "()"
  | IRecord (fs, closed) ->
      if closed && fs <> [] && List.for_all (fun (l, _) -> l = l_item) fs then
        "(" ^ String.concat ", " (List.map (fun (_, p) -> show_ipat p) fs) ^ (match fs with [ _ ] -> ",)" | _ -> ")")
      else "{" ^ String.concat ", " (List.map (fun (l, p) -> display_of l ^ " = " ^ show_ipat p) fs) ^ "}"

(* ## 10.13 検査キュー

   Diktor は、`match` を推論したその場では網羅性を検査しない。
   検査する項目をキューに追加し、束縛の一般化の直前にまとめて検査する。
   検査を遅らせる理由は 2 つある。

   ### 理由 1:一般化の後では行を閉じられない

   §10.9 の `close_variant_rows` は `unify` を呼ぶ。
   一方、`generalize` は型変数を `Generic` に書き換える。
   `Generic` は型スキームの量化変数を表し、単一化で書き換えてよい変数ではない。
   `unbound_var` は `Generic` を単一化変数とみなさないので、
   `close_row` の `unify` は `bind` へ進まず、
   第8章 §8.7 の、注釈で固定された行変数と空の行の不一致を報告する分岐に進む。
   その結果、網羅性検査が、原因と関係のない型エラーを出す(第8章 §8.9)。
   したがって、検査は必ず一般化より前に実行しなければならない。

   ### 理由 2:早すぎると行がまだすべてのラベルを集めていない

   逆に、`match` の時点で行を閉じるのにも問題がある。

   ```
   let f = fn(t) => { t match { case #A => 1  case #B => 2 }; g(t) }
   ```

   ここで `g` が `#C` を要求するなら、
   `match` の直後に行を閉じた `t` は `g` に渡せず、型エラーになる。
   束縛の右辺をすべて推論し終えてから閉じれば、
   `t` の行には `#C` も加わって `#A | #B | #C` になっており、
   検査は、`#C(_)` が漏れているという正しい警告を出す。
   型エラーと網羅漏れの警告のどちらが出るかは、検査を実行する時点で変わる。

   行を閉じる操作は型を書き換えるので、検査はできるだけ遅く、ただし一般化より前に実行する。
   この 2 つの制約を満たす時点は、各 let 束縛(`let rec` では再帰群)の `generalize` の直前しかない。
   第11章(elab.ml)はそこで `drain` を呼ぶ。

   `queue` は項目をリストの先頭に追加し、`drain` が `List.rev` で追加した順に戻す。
   末尾に `@` で追加すると、項目の数の 2 乗に比例する時間がかかるからである。
   ゴールデンテストは、警告がこの順に出ることを前提にしている。

   この方式には注意点が 2 つある。

   1 つ目の注意点は、`drain` が内側の let の一般化の直前にも実行されることである。
   内側の `drain` は、それまでに追加された項目を、
   外側の束縛まで遅らせるもの(小節「節のない `match` の照合対象を `Never` に決める」)を除いて、
   すべて検査する。
   理由 2 の例の `match` を `let a = t match { … }` とローカル束縛にすると、
   内側の `drain` が `t` の行をそこで閉じ、`g(t)` は警告ではなく型エラーになる。
   `match` の直後に `let b = 1` のような無関係なローカル束縛を置いた場合も、同じく型エラーになる。
   検査を遅らせられるのは、`match` の後で最初に `drain` を呼ぶ let 束縛までである。
   そのため第11章は、関数の引数と return 節の項目を、本体の推論より後に追加する。
   本体より先に追加すると、本体の中の let の `drain` がその項目を検査して行を閉じ、
   受理されるはずのプログラムが型エラーになる。

   2 つ目の注意点は、警告がソースの順に並ぶのは宣言どうしのあいだに限られることである。
   1 つの宣言の中では、引数パターンの項目を本体の後に追加するので、
   引数パターンの警告は本体の `match` の警告より後に出る。
   外側の束縛まで遅らせた項目の警告は、外側の束縛の警告と同じ時点で出る。
   そのため、内側の `drain` で検査した項目の警告より後に出ることがある。

   ### 節のない `match` の照合対象を `Never` に決める

   節のない `match {}` の照合対象の型が、`drain` の時点で未束縛の型変数のままのことがある。
   返り値が `Never` の操作を起こす `perform` の式の型は、
   周囲が要求する型に決まる新しい型変数になる(第11章)。
   その結果を照合する `perform throw(m) match {}` がその例である。
   型変数の完全シグネチャは `None` なので(§10.7)、そのまま検査すると §10.10 は反例 `_` を返す。

   `drain` は、項目を検査する前に、
   次の 4 つの条件をすべて満たす項目について、照合対象の型変数を `Never` に単一化する。

   - 節が 1 つもない。
   - 照合対象が `Unbound` の型変数で、クラスの制約(`vcls`)が空である。
   - 変数のレベルが、`drain` を呼んだ束縛のレベルより深い。
   - 変数が、`drain` に渡された型に現れない。
     渡す型は、束縛の型、`let rec` の再帰群ではそのすべての束縛の型、式文では式の型である。

   環境にある型の変数のレベルは、レベルの規則により束縛のレベル以下である。
   レベルの条件と、渡された型に現れないという条件を合わせると、
   変数は束縛の外のどの型からも到達できない。
   そのため、`Never` に決めても束縛の型は変わらない。
   制約の付いた変数は決めない。
   決めると、制約を満たすインスタンスの選び方が変わるからである。
   スコーレム定数(型パラメータを固定した定数。コードでは `Rigid`)は `Unbound` でないので決めない。
   カインドが合わないなどの理由で単一化が失敗したときは、変数を決めずに、項目をそのまま検査する。

   ローカル束縛の `drain`(レベルが 1 以上の `drain`)は、節のない `match` の項目のうち、
   照合対象が制約のない `Unbound` の型変数で、次のどちらかに該当するものを検査しない。
   キューに戻して、外側の束縛の `drain` まで遅らせる。

   - 変数のレベルが、`drain` を呼んだ束縛のレベル以下である。
     外側の束縛の推論の中で、その変数はまだ決まることがある。
   - 変数が `drain` に渡された型に現れ、かつ `drain` を呼んだ束縛が一般化されない。
     一般化しない束縛は、型変数を外側のレベルに下げて、後の使用で決まるように残す。

   遅らせるのは、`match` の後に置いた無関係なローカル束縛の `drain` が、
   外側の束縛の項目を先に受け取るからである。
   そこで検査すると、外側の束縛で決められる変数を決めずに警告することになる。
   最上位の束縛と式文の `drain`(レベル 0)は遅らせない。
   そこで変数を決められない項目は、そのまま検査する。

   式文の `drain` は、値の式を 1 段深いレベルで推論するときも、レベル 0 で呼ぶ。
   前の最上位の束縛の弱い型変数はレベル 0 なので、レベルの条件を満たさず、`Never` に決まらない。
   その代わり、値でない最上位の式文に、ローカル束縛の中に入れずに直接書いた `match {}` は、
   照合対象の変数のレベルが 0 なので決まらず、警告が残る。

   ### ガード付きの節は網羅性に数えない

   `case P if cond => e` は、実行時に `cond` が偽なら次の節へ進む。
   その節が必ず一致するとは限らないので、値を覆う節として数えると、誤って網羅的と判定してしまう。
   仕様も sample.kel:323-324 で、網羅性検査はガード付きの節を必ず一致する節として数えず、
   そのため最後にガードのない節が必要になる、と定めている。

   そこで、行列に入れる節を用途によって変える。

   | 用途 | 使う行 | 理由 |
   |---|---|---|
   | 行を閉じる / 網羅性(`missing`) | ガードのない節だけ | 覆うと言えるのはこれだけ |
   | 到達可能性(`useful`)の検査対象 | すべての節 | ガード付きの節も冗長になることがある |
   | 到達可能性の検査で覆う側の行 | 先行するガードのない節だけ | 1 行目と同じ |

   ガード付きの節は、ほかの節を覆わないが、ほかの節に覆われることはある。
   節番号(`第 %d 節`)はすべての節を通した 1 始まりの番号で、ガード付きの節も飛ばさずに数える。
   ユーザが見ているのはソースに並んだ節であって、パターン行列の行ではないからである。

   `reset` は、宣言の処理を始める前にキューを空にする。
   キューはグローバルな状態なので、空にしないと、
   前のファイルの処理やエラーで中断した推論が追加した項目が残る。

   ### 値を持たない型を受ける 1 つのパターン

   関数の引数、let のパターン束縛、return 節、節が 1 つの `match` の項目は、行が 1 つである。
   受ける型が値を持たなければ、その位置に値が来ることはない。
   照合が失敗して実行時エラーになることもないので、`check_entry` はこの項目に警告を出さない。
   網羅漏れの警告も、`このパターンには一致する値がありません` という警告も出さない。

   §10.11 の `useful` は、パターンの中でコンストラクタが 0 個の型を受ける位置に達すると、
   その行を到達不能と判定する。
   この判定をそのまま報告すると、警告の有無がパターンの形で変わる。
   `newtype Absurd = MkA(Never)` の値を `MkA(n)` で受けると警告が出て、変数 `a` で受けると出ない。
   `a` は `IWild` なので、`Absurd` の完全シグネチャのコンストラクタごとに調べず、
   `default_matrix` で再帰するからである。
   型が値を持つかどうかで判定すれば、パターンの形によらず、どちらにも警告は出ない。

   型が値を持つかどうかは `inhabited` が調べる。
   完全シグネチャ(§10.7)のどれかのコンストラクタについて、引数の型がすべて値を持てば、
   その型は値を持つ。
   シグネチャが `None` の型は、値を持つとみなす。

   データ型の型引数が値の有無に関わるのは、その引数の型が値を持つかどうかだけである。
   そこで、データ型を調べる前に、型引数を `Unit` か `Never` に置き換える(`shrink`)。
   行を取る型引数では、各フィールドの型を置き換えて、ラベルの順に並べる。
   こうすると、`N[A]` の定義の中に `N[Option[A]]` や `N[{Print extends E}]` が現れる再帰でも、
   調べる型の種類は有限になる。

   再帰するデータ型があるので、答えは最大不動点として求める。
   はじめはどの型も値を持つと仮定し、調べた結果が仮定と違えば記録して、変わらなくなるまで調べ直す。
   答えは「持つ」から「持たない」へ 1 回変わるだけなので、必ず終わる。
   `newtype L = C(L)` のように、仮定と矛盾しないだけで実際には値を持たない型は、値を持つと判定する。
   判定を誤るとすれば、警告を出すほうに誤る。

   型の種類は、型引数の個数やラベルの個数に対して指数的に増えることがあり、
   調べ直す回数も型の種類と同じだけかかることがある。
   1 回の判定で調べる型の延べ数が `max_steps` を超えたら打ち切り、
   たどっている途中の同じ名前に戻ったら値を持つとみなす、粗い規則で判定し直す(`inhabited_coarse`)。
   延べ数には、データ型の型引数、行のフィールドの型、コンストラクタの引数の型と、
   表のキーを作るために調べる型のノードも数える。
   データ型だけを数えると、ラベルの多い行を型引数に取る再帰で、1 つの型にかかる時間が長くなる。
   打ち切ったときに値を持つと答えると、同じ名前に戻らない型の大きな組み合わせで余分な警告が出る。
   粗い規則では、`Box[Box[Never]]` のように型引数の中で同じ名前に戻る型を、値を持つとみなす。
   粗い規則にも、キーを作るために調べる型のノードの上限 `max_key_nodes` があり、
   超えたら値を持つとみなす。
   型引数が指数的に大きくなる宣言では、ここでも余分な警告が出ることがある。
   `close_variant_rows` は行を閉じて型を決めるので、`inhabited` はその後で呼ぶ。
   開いたままのヴァリアント行はシグネチャが `None` なので、`inhabited` は値を持つとみなす。

   節が 2 つ以上の `match` は、この扱いの対象にしない。
   各節の到達可能性は §10.11 の `useful` が判定するので、報告はパターンの形で変わる。
   `useful` は、ワイルドカードの位置では、シグネチャが完全なときだけコンストラクタごとに再帰する。
   `#Ok(Int32) | #Err(Never)` に対する `case #Ok(n)` の次の `case #Err(e)` は、
   `e` が `Never` の位置にあり、シグネチャが `Some []` なので、到達不能と報告する。
   ペイロードを `Absurd` にすると、
   前の節に `MkA` が現れていないので `e` の位置のシグネチャは完全にならず、
   `default_matrix` で再帰するので、報告しない。
   同じ節を `case #Err(MkA(_))` と書くと、`MkA` で再帰して `Never` の位置に達するので、報告する。
   `a: Absurd` を照合する `match` の第 1 節 `case x` も、同じ理由で報告しない。

   ### 操作節の引数のパターン

   ハンドラの操作節は、キューを通らない。
   第11章は、操作節の引数のパターンを型付けた直後に、
   その節がどんな引数にも一致するかどうかを `op_clause_total` に問う。
   各操作に、そのような節が 1 つ以上なければならないからである。
   判定は、引数の並びを照合対象とし、その節だけを持つ `match` が網羅的かどうかである。
   1 行のパターン行列に `missing` が反例を返さなければ、節はどんな引数にも一致する。
   反例が返っても、引数の並びをそのままレコード型にした型が値を持たなければ、同じく一致するとする。
   その操作に渡せる引数がないので、漏れる引数もない。
   行が 1 つの項目に警告を出さないのと同じ扱いである。
   `inhabited` は引数ごとにではなく、引数の並びの型に 1 回だけ呼ぶ。
   `missing` を先に呼ぶのは、多くの節が `missing` だけで決まり、`inhabited` の時間がかからないからである。
   `inhabited` が上限を超えて値を持つとみなした型では、判定は `missing` の答えだけで決まる。
   `missing` は先頭の列から調べるので、その答えは、型に書いたフィールドの順で変わることがある。

   ### 節のない `match` の照合対象の型が検査の時点で決まっていない場合

   節のない `match {}` の照合対象の型が、検査の時点で未束縛の型変数のままのことがある。
   項目を検査するのは、その項目を外側の束縛まで遅らせずに受け取った `drain` である。
   レベルが 1 以上の `drain` は、小節「節のない `match` の照合対象を `Never` に決める」で述べた
   2 つの場合に該当する項目を、外側の束縛まで遅らせる。
   レベル 0 の `drain`(最上位の束縛と式文など)は遅らせない。
   検査する `drain` の時点で、変数に制約が付いているか、
   変数のレベルがその `drain` のレベル以下か、変数がその `drain` に渡された型に現れるなら、
   同じ小節の 4 つの条件を満たさないので、`Never` に決めない。
   たとえば最上位の `let f(x) = x match {}` では、注釈のない引数 `x` の型変数が、
   検査する `f` の `drain` に渡された `f` の型に現れる。
   型変数の完全シグネチャは `None` なので、§10.10 の反例は `_` になる。
   しかし、`例えば _ が漏れています` というメッセージは、節を追加すれば直ると読める。
   この場合の原因は、検査の時点で照合対象の型がコンストラクタを持たない型と分かっていないことなので、
   その事実を述べるメッセージ(`undetermined_msg`)を出す。
   検査の後で、同じ宣言の中の単一化が変数を `Int32` などに決めることもある。
   そのため、メッセージは検査の時点の事実だけを述べ、型が決まらないとは述べない。

   このメッセージを出すのは、節が 1 つもなく、
   照合対象が組み込みの制約(`Integral`、`Fractional`)を持たない未束縛の型変数のときに限る。
   `Integral` や `Fractional` の制約を持つ変数は宣言の終わりに数値型へ既定化されるので、
   型が決まらないとは言えない。
   スコーレム定数(`Rigid`)を型とする値の照合は、型が決まっているので、
   反例を示す通常のメッセージ(`match が非網羅的です。たとえば` で始まるもの)を出す。
   ガード付きの節だけを持つ `match` も、原因はガードにあるので、通常のメッセージを出す。 *)

type entry = {
  qe_rows : (T.pat * bool (* ガード付きなら真 *)) list;
  qe_ty : ty;
  qe_module : string option; (* 項目を追加した時点の Decls.current_module *)
  qe_unit : Decls.unit_id; (* 項目を追加した時点の Decls.current_unit *)
}

let pending : entry list ref = ref []

(* 項目をリストの先頭に追加する。
   追加した順には、drain が List.rev で戻す。
   末尾に @ で追加すると、項目の数の 2 乗に比例する時間がかかる(§10.13) *)
let queue rows ty =
  pending := { qe_rows = rows; qe_ty = ty; qe_module = !Decls.current_module; qe_unit = !Decls.current_unit } :: !pending

(* 節のない match の項目で、照合対象の型が制約のない未束縛の型変数なら、その変数のレベルを返す。
   それ以外の項目には None を返す *)
let empty_open_scrutinee { qe_rows; qe_ty; _ } =
  if qe_rows <> [] then None
  else match repr qe_ty with TVar { contents = Unbound i } when i.vcls = [] -> Some i.vlevel | _ -> None

(* 照合対象の型変数を Never に単一化する(§10.13)。
   カインドが合わないなどの理由で単一化が失敗したときは、変数を決めずに網羅性の検査に任せる *)
let settle_empty e =
  match empty_open_scrutinee e, repr e.qe_ty with
  | Some _, (TVar _ as v) -> ( try Unify.unify v t_never with Type_error _ -> ())
  | _ -> ()

(* 型が、組み込みの制約(Integral、Fractional)を持たない未束縛の型変数なら真を返す。
   check_entry は、節のない match の照合対象の型にこの判定を使う。
   組み込みの制約を持つ変数は宣言の終わりに既定化されるので、型が決まらないとは言えない *)
let undetermined ty =
  match repr ty with
  | TVar { contents = Unbound i } -> not (List.exists Unify.is_predicate i.vcls)
  | _ -> false

let undetermined_msg =
  "match が非網羅的です。照合対象の型は、網羅性を調べた時点で Never のようなコンストラクタを持たない型と分かっていません"
  ^ "(節のない match {} が網羅的なのは、照合対象がそのような型のときだけです)"

(* 型から、inhabited の表のキーにする文字列を作る。
   型が値を持つかどうかを決める部分だけを書き出す。
   シグネチャが None になる型(関数型、型変数、型適用)は区別しない。
   どれも値を持つとみなすからである。
   visit は、型のノードを 1 つ調べるたびに呼ぶ *)
let ty_key ~visit ty =
  let b = Buffer.create 32 in
  let rec go ty =
    visit ();
    match repr ty with
    | TCon (n, args) ->
        Buffer.add_string b (string_of_int n);
        Buffer.add_char b '[';
        List.iter (fun a -> go a; Buffer.add_char b ',') args;
        Buffer.add_char b ']'
    | TRecord r -> Buffer.add_char b '{'; go r; Buffer.add_char b '}'
    | TVariant r -> Buffer.add_char b '<'; go r; Buffer.add_char b '>'
    | TRowEmpty -> Buffer.add_char b '.'
    | TRowExtend (l, f, rest) ->
        Buffer.add_string b (string_of_int l);
        Buffer.add_char b ':';
        go f;
        Buffer.add_char b ';';
        go rest
    | TArrow _ | TApp _ | TVar _ -> Buffer.add_char b '_'
  in
  go ty;
  Buffer.contents b

(* 型が値を持つかどうかを、型の構造に従って調べる。
   完全シグネチャのどれかのコンストラクタについて、引数の型がすべて値を持てば、その型は値を持つ。
   シグネチャが None の型(Int32、型変数、開いたヴァリアント行、不透明な型)は、値を持つとみなす。
   データ型は呼び出し元の data が調べる *)
let has_value ~data ty =
  match complete_sig ty with
  | None -> true
  | Some cs -> List.exists (fun c -> List.for_all data (sub_types c ty)) cs

(* 粗い規則による判定。
   seen は、たどっている途中のデータ型の名前である。
   同じ名前に戻ったら、値を持つとみなして打ち切る。
   memo は、調べ終えたデータ型の結果を、型引数まで含めたキーで記録する。
   粗い規則は型引数を縮めないので、宣言の列に沿って型引数が倍に増える型では、
   キーの長さが列の長さの指数になる。
   キーを作るために調べた型のノードの延べ数が max_key_nodes を超えたら、値を持つとみなす *)
let max_key_nodes = 1000000

exception Too_many_nodes

let inhabited_coarse ty =
  let memo = Hashtbl.create 16 and nodes = ref 0 in
  let visit () =
    incr nodes;
    if !nodes > max_key_nodes then raise Too_many_nodes
  in
  let rec go seen ty =
    match repr ty with
    | TCon (n, _) as ty when Hashtbl.mem Decls.datas n -> (
        let k = ty_key ~visit ty in
        match Hashtbl.find_opt memo k with
        | Some r -> r
        | None ->
            List.mem n seen
            ||
            let r = has_value ~data:(go (n :: seen)) ty in
            Hashtbl.replace memo k r;
            r)
    | ty -> has_value ~data:(go seen) ty
  in
  try go [] ty with Too_many_nodes -> true

(* 1 回の判定で調べる型の延べ数の上限。
   データ型のほかに、その型引数、行のフィールドの型、コンストラクタの引数の型と、
   キーを作るために調べる型のノードも数える。
   型構成子を取る型引数は縮めないので、キーのノードを数えないと、
   大きな型構成子で時間とメモリが抑えられない。
   この上限と max_key_nodes は、網羅性の警告の有無のほかに、
   操作節が必ず一致する節かどうかの判定(op_clause_total)、つまりハンドラの受理も決める *)
let max_steps = 30000

exception Too_many_steps

(* 型が値を持てば真を返す。
   empty は、値を持たないと分かったデータ型のキーの集合で、入っていない型は値を持つと仮定する。
   visited は、いまの巡で調べたデータ型のキーで、巡ごとに空に戻す *)
let inhabited ty =
  let empty = Hashtbl.create 16 and visited = Hashtbl.create 16 in
  let changed = ref true and steps = ref 0 in
  let step () =
    incr steps;
    if !steps > max_steps then raise Too_many_steps
  in
  let rec go ty =
    step ();
    match repr ty with
    | TCon (n, args) when Hashtbl.mem Decls.datas n ->
        let ty = TCon (n, List.map shrink args) in
        let k = ty_key ~visit:step ty in
        if not (Hashtbl.mem visited k || Hashtbl.mem empty k) then (
          Hashtbl.replace visited k ();
          if not (has_value ~data:go ty) then (
            Hashtbl.replace empty k ();
            changed := true));
        not (Hashtbl.mem empty k)
    | ty -> has_value ~data:go ty
  (* 型引数を、値の有無だけを残した型に置き換える。
     型構成子を取る引数と、行の末尾の行変数は、そのまま残す *)
  and shrink a =
    let unit_or_never v = if v then t_unit else t_never in
    match kind_repr (Unify.kind_of a) with
    | KArrow _ -> a
    | KEffRow | KRecordRow | KVariantRow | KAnyRow ->
        (* 同じラベルの重なりは、最初のフィールドと、残りに値を持たない型があるかどうかだけを残す。
           レコードはすべてのフィールドが、ヴァリアントはラベルごとの最初のペイロードが、値の有無を決める *)
        let fields, tail = row_fields a in
        let fields = List.map (fun (l, f) -> (l, go f)) fields in
        let labels = List.sort_uniq compare (List.map fst fields) in
        let one l row =
          match List.filter_map (fun (l', v) -> if l' = l then Some v else None) fields with
          | first :: rest ->
              let row = if List.mem false rest then TRowExtend (l, t_never, row) else row in
              TRowExtend (l, unit_or_never first, row)
          | [] -> row
        in
        List.fold_right one labels (repr tail)
    | _ -> unit_or_never (go a)
  in
  try
    let result = ref true in
    while !changed do
      changed := false;
      Hashtbl.reset visited;
      result := go ty
    done;
    !result
  with Too_many_steps -> inhabited_coarse ty

(* op_clause_total のうち、ワイルドカードだけでない並びを調べる部分 *)
let op_clause_total_rows pats tys args_ty = missing [ pats ] tys = None || not (inhabited args_ty)

(* 操作節の引数のパターンが、どんな引数にも一致するなら真を返す(§10.13)。
   pats は節の引数のパターンの並び、tys は引数の型の並び、
   args_ty は引数の並びをそのままレコード型にしたものである。
   ワイルドカードだけの並びは、どんな引数にも一致する。
   そうでない並びを調べる部分を別の関数にして末尾で呼ぶのは、
   missing を呼ぶ時点でスタックに残る量を増やさないためである *)
let op_clause_total pats tys args_ty = if all_wild pats then true else op_clause_total_rows pats tys args_ty

let check_entry_here { qe_rows; qe_ty; _ } =
  let out = ref [] in
  let all = List.map (fun (p, guarded) -> ([ convert p ], guarded)) qe_rows in
  let unguarded = List.filter_map (fun (r, g) -> if g then None else Some r) all in
  let tys = [ qe_ty ] in
  close_variant_rows unguarded tys;
  (* 項目の行が 1 つなら、節番号を出さない。
     let のパターン束縛、関数の引数、return 節のパターンは match の節ではないので、
     節番号を出すと、ユーザが存在しない第 1 節を探すことになる。
     節が 1 つだけの match も同じ扱いになる *)
  let single = match qe_rows with [ _ ] -> true | _ -> false in
  (* パターンが 1 つの項目は、受ける型が値を持たなければ警告しない。
     その位置には値が来ないので、照合が失敗して実行時エラーになることもない *)
  if single && not (inhabited qe_ty) then []
  else (
    (* ガード付きの節は必ず一致する節として数えない(sample.kel:323-324)ので、網羅性の判定から除く *)
    (match if has_wild_row unguarded then None else missing unguarded tys with
    | Some _ when qe_rows = [] && undetermined qe_ty -> out := !out @ [ undetermined_msg ]
    | Some w -> out := !out @ [ "match が非網羅的です。たとえば " ^ String.concat ", " (List.map show_ipat w) ^ " が漏れています" ]
    | None -> ());
    (* missing の表は、ここから後では使わない *)
    memo_missing := None;
    (* 到達不能の判定では、先行するガードのない節だけを、覆う側の行として数える *)
    List.iteri
      (fun i (row, _) ->
        let prior = List.filteri (fun j _ -> j < i) all in
        let prior_unguarded = List.filter_map (fun (r, g) -> if g then None else Some r) prior in
        memo_useful := Some (new_memo ());
        if has_wild_row prior_unguarded || not (useful prior_unguarded row tys) then
          out :=
            !out
            @ [
                (if single then "このパターンには一致する値がありません"
                 else Printf.sprintf "第 %d 節は到達不能です(冗長)" (i + 1));
              ])
      all;
    !out)

(* 項目を、追加した時点の module と単位のもとで検査する。
   反例に置くコンストラクタを名前で書けるかどうかは、match を書いた位置で決まる(§10.10)。
   外側の束縛まで遅らせた項目は、別の宣言の drain が検査することがあるので、
   drain の時点の値は使わない。
   結果の表は項目の検査の間だけ置き、検査が終わったら外す。
   操作節の判定(op_clause_total)は 1 行の行列しか調べないので、表を置かない *)
let check_entry e =
  let cm = !Decls.current_module and cu = !Decls.current_unit in
  Decls.current_module := e.qe_module;
  Decls.current_unit := e.qe_unit;
  memo_work := 0;
  memo_cost := 0;
  memo_missing := Some (new_memo ());
  Fun.protect
    ~finally:(fun () ->
      memo_missing := None;
      memo_useful := None;
      Decls.current_module := cm;
      Decls.current_unit := cu)
    (fun () -> check_entry_here e)

(* 型 t に型変数 r が現れれば真を返す *)
let rec mentions_var r t =
  match repr t with
  | TVar v -> v == r
  | TCon (_, args) -> List.exists (mentions_var r) args
  | TApp (f, a) -> mentions_var r f || mentions_var r a
  | TArrow (a, ret, e) -> mentions_var r a || mentions_var r ret || mentions_var r e
  | TRecord row | TVariant row -> mentions_var r row
  | TRowEmpty -> false
  | TRowExtend (_, f, rest) -> mentions_var r f || mentions_var r rest

(* ローカル束縛の drain では、外側の束縛まで遅らせる項目をキューに戻す。
   残りの項目は、4 つの条件を満たすものの照合対象を Never に決めてから検査する(§10.13) *)
let drain ~level ?(tys = []) ?(gen = true) () =
  let entries = List.rev !pending in
  pending := [];
  let visible e = match repr e.qe_ty with TVar r -> List.exists (mentions_var r) tys | _ -> false in
  let defer e =
    match empty_open_scrutinee e with
    | None -> false
    | Some l -> level > 0 && (l <= level || (visible e && not gen))
  in
  let later, now = List.partition defer entries in
  pending := List.rev later;
  List.iter (fun e -> match empty_open_scrutinee e with Some l when l > level && not (visible e) -> settle_empty e | _ -> ()) now;
  List.concat_map check_entry now

let reset () = pending := []
