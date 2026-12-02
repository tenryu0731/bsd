# trackA/a57（A-57：素数をまたぐ Leopoldt_G）
- bridge_check.py：A-56 の閉包（trackA/a56/arrows_ss.py の K0 ＋ 超特異の s の層）に、仮想の素数をまたぐ橋 B1〜B4 を足し、通常の p の矢印 A2（W2-ord_p ∧ O1_p ⇒ Sch^Sel_p）の列と AS-13_p・AS-32_p が出るかを z3 で見る。橋は既知の定理でも名前つきの予想でもない（A-57 段階 1）。
- 実行：`python3 bridge_check.py`（z3-solver、数秒。trackI・trackX の閉包はリポジトリか /mnt/project-files/bsd-research から import）。出力は bridge_check.out。
- 結論：A2_p の m = 4 が閉じるのは「橋（B1 か B2）∧ 1 ビット（B4 = AS-33 型）∧ AS-32_s(2)」の 3 つが揃うときだけで、これは AS-13_p(2) を AS-32_s(2) ∧ AS-33_p(2) ∧ 橋に置き換えただけ（m = 5 は開いたまま）。
