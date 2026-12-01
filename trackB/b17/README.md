# B-17：p 進高さの形式の大域の平方類（×）
- データ：`data/` に Cremona ecdata の allgens.00000-09999・allbsd.00000-09999（raw.githubusercontent.com/JohnCremona/ecdata/master/...）。パスは /home/user/b17/data/ を想定。
- `python3 hp.py R NCUR PREC`：ランク R の最初の NCUR 曲線（各同種類の 1 番、N 平方因子なし、Ш_an=1）、p∈[5,300] の層別後、正準 p 進高さ（H[1]−ellpadics2·H[2]）の Gram の det の単数部分と Legendre 記号 → out/rR.tsv（列：N, 類, p, a_p, 付値, 精度, 単数 mod p, ε_p, a 不変量）。
- `python3 ana.py R NSIM`：|d|≤10⁴ の平方因子なし d との一致の最良値と無作為符号の模擬。`pool.py`：共通の d と局所の指標。`chk.py`：基底の取り替えと 389a の p≤1000。
- 結果は bsd-research/log/B.md B300〜B303、handoff/B-17.md。
