# D-04：Ш[3] ≠ 0 のランク 2 で 3 進 Gram mod 3（log/D.md D20〜D24、判定 ×／null）

- `search_enum.py w W Nlo Nhi bases tag`：基礎曲線 × d（±q, ±4q, ±8q）の 2 次ねじれを全列挙、根数 +1・3 で良い通常かつ非異常、ellrank で r = R = 2 なら飽和→Reg→L″(1)→Ш_an。`out/t.<tag><w>.tsv` に追記（再開可、ainvs で重複除去）。環境変数 REV=1 で |d| の大きい順。
- `search.py`：初期の乱択版（out/t.1x〜4x）。`out/old/` はパイロット（非異常の条件なし、padic.py が除外）。
- `padic.py all.tsv padic.out`：実の LLL 基底で 3 進高さの Gram（ellpadicheight、精度 3^10）、k = 最小付値、退化 ⇔ v(det) > 2k、核の直線。
- `ana.py`・`ana2.py`：族（ねじれた曲線の ellisomat で 3-同種の有無）× 導手区間で Ш = 9 対 Ш = 1（s = 0・3 ∤ ∏c、(N, L*) で同種の重複を除去）。`hprime.py`・`kfresh.py`：事後仮説を 10:03Z 以降の新データ（split_1005.txt の行数より後）で試験。
- 基礎曲線：basesS.txt（Cremona allcurves の N₀ ≤ 1500、E[3] 既約の同種類の代表 927）、bases3B.txt（3-同種 100、乱択）ほか。
- 結果：ana2.out・hprime.out。PARI 2.19.1（cypari2 2.2.9）。
