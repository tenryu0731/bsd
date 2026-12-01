# B-13：導来 Mazur–Tate 元（補助素数 ℓ × 円分 p）の混合係数と p 進高さ
- screen.py：Cremona（導手 < 30000、ランク 2、Ш_an=1、N 平方因子なし）から p=3,5,7 の候補と正準 p 進 Gram（scr.all.tsv）
- tab3.gp / mktab.py：Manin 記号表 mod p⁴（導手 1 万以上は MEM=13）
- theta2.c：θ_{ℓp^{n+1}} の [1][x][y][x²][xy][y²]（`theta2 p K tab l g Nl n`、l=1 で θ_{p^{n+1}}）
- runA.py（mod p、B_ℓ は trackA-tools/kurihara/weilP.gp）、runB.py（mod p²、ℓ≡1・a_ℓ≡2 mod p²、w_ℓ = ker loc_ℓ）、p1.py（[y²] と det H̃）、q26.py（C_∞ と α）
- 結果：outA/（段階 A）、outB/（段階 B）、outD/（det が退化した対照 40 曲線）、d1.out（例外 13502d1）。ログは log/B.md B260〜B263
- B-15（2026-12-01）：13502d の例外は表のキャッシュの取り違え（キーが N, p だけ）。表のファイル名に ainvs の md5 を足して修正。正しい表での再計算は outB15/（13502d2）、akcT.py（fastk2 で深さ 2 の AKC）、mktab2.py（出力先を指定して表を作る）。ログ B270〜B272。

（リポジトリ版の注）共有フォルダ bsd-research/trackB/b13/ の道具の写し。kur.gp・weilP.gp・fastk2.c・cinf.gp は trackA-tools/kurihara/ から。スクリプトは /home/user/b13 を作業場所として想定している（bin/theta2 = theta2.c、bin/fastk2 = fastk2.c をそこでビルドする）。
