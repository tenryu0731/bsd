# experimental/ — 仮定付き実験区画（ライブラリ `BsdExp`）

未証明の予想を**足場として**使ってよい区画。本線（`trackA/` の `BSDTrackA`、`trackB/` の `BsdB`）から隔離する。
目的は二つ：(1) 「予想 X を仮定すれば BSD の一部が出る」型の結果を積み、後で X を外す道を探す。(2) BSD と他の未解決問題との関係（X ⇒ BSD の一部、BSD ⇒ X、X ⇔ Y）を見つける。

## 規則
1. **仮定は `axiom` にしない。** 予想は `experimental/BsdExp/Conjectures.lean` に `def BsdExp.Conj.X : Prop` として一度だけ書き、定理の**前提**として使う（`theorem foo (hX : Conj.X) : …`）。依存が型に残るので、X が証明されたら証明を代入して本線へ移せる。
2. **公理検査は区画内でも同じ。** `tools/AxiomScan.lean` は `BsdExp` の全宣言も走査し、propext / Classical.choice / Quot.sound 以外（`sorryAx`、`native_decide`、自前の `axiom`）があれば CI が落ちる。
3. **隔離。** `BsdExp` は本線を import してよいが、本線は `BsdExp` を import しない。`tools/check_isolation.sh`（ビルド前、grep）と `AxiomScan.lean` の `#isolation_check`（ビルド後、import グラフ）の二重で検査する。
4. **予想の書き方。** 文献どおりに書き、docstring に出典と台帳 ID（`[AS-nn]`）を書く。使いやすく弱めたり形を変えたりしない。自前の作業仮説は `[hypothesis]` と書く。定義は Mathlib と本線のもの（`BSDTrackA.mwRank`、`BSDTrackA.BSDRank`）を使う。
5. **登録。** 実験定理は `tools/experimental-targets.txt` に `<名前> [assumes: BsdExp.Conj.X, …]` で登録する。CI は、定理が `BsdExp` にあること、仮定が 1 つ以上あること、列挙した各 `Conj.X` が定理の前提（結論ではなく）に現れることを確かめる。本線の公開リスト `tools/axiom-targets.txt` に実験定理を載せると CI が落ちる。
6. **台帳。** 各予想を `bsd-research/assumptions-ledger.md`（プロジェクトの共有フォルダ）に登録する：強さ（既知・未形式化／未解決／BSD と同程度）、外す見込み、使う実験定理。
7. **報告。** 実験定理を述べるときは必ず「X を仮定すれば」と付け、本線の成果と混ぜない。実験区画の結果で「既存範囲を超えた」とは言わない。
8. **本線への昇格。** 仮定がすべて証明された（または既知の定理を本線で形式化した）ら、定理を本線へ移し、`axiom-targets.txt` に区分タグつきで登録する。仮定が残るまま本線に置くときは、従来どおり「帰着」タグで、本線の規則（README の区分）に従う。

## ファイル
- `BsdExp/Conjectures.lean`：予想の一覧（`BsdExp.Conj.*`）。
- `BsdExp/Examples.lean`：書式の雛形（`parity_of_bsd`：BSD ⇒ パリティ予想）。
- 新しいファイルは `experimental/BsdExp/` に置き、`experimental/BsdExp.lean` から import する（import しないファイルは検査されない）。
