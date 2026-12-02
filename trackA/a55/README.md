# A-55：p 進高さの mod p を Fermat 商で（review/A-55-fermat.md）
- find_rank2.py：小さい係数の Weierstrass 式から ellanalyticrank = 2・ellrank = [2,2] の曲線を導手ごとに 1 本（rank2.json、78 本）。
- fq.py A:B PMAX：rank2.json[A:B] の曲線で、良い通常・非アノマラスな 5 ≤ p < PMAX について PARI の ellpadicregulator（簡約最小モデル）と命題 F（x(nP) の分子の Fermat 商）を比べる。出力 fq_A_B_PMAX.json（大きいので保存していない、再実行で数分〜20 分）。
- analyze.py 'glob'：照合の外れの数と p | Reg/p² の数。analyze_1000.out（0:12、p<1000）、analyze_400.out（12:52、p<400）、minp_400.out。
- eds_check.py：楕円可除列の形 X(mQ) ≡ ±W_{m+1}W_{m−1}/D² (mod p²)（eds_check.out）。
- 必要なもの：pip install cypari2（PARI 2.19.1）。再現：python3 fq.py 0:3 1000（4 並列で約 20 分）。
