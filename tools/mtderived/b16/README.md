# B-16：ランク 3 の 3 変数導来 Mazur–Tate 元（補助素数 2 本 × 円分 p）と det の形
- screen3.py：Cremona（導手 < 30000、ランク 3、Ш_an=1、N 平方因子なし）から p=3,5,7 の組と正準 p 進 Gram H̃（3×3、(H[1]−s₂H[2])/log_p(1+p)）→ out/scr3.tsv（29 曲線・52 組）
- mktabs.py：Manin 記号表 mod p⁴（キーは曲線ラベル、msfromell は曲線ごとに 1 回、導手 3 万近くで約 8GB。24646b1 は 13GB で溢れた）。表は tab3.gp（trackB/b13/）
- theta3.c：θ_M（M = ℓ₁ℓ₂p^{n+1}）の次数 ≤ 3 の 20 係数（`theta3 p K tab l1 g1 N1 l2 g2 N2 n`、l2=1 で 2 変数、l1=l2=1 で θ_{p^{n+1}}）。b13 の theta2 と一致を確認
- runA3.py（mod p、Kurihara 素数 kp、B_ℓ = weilP.gp の bwPQ、M ≤ MMAX=2e8 の対）→ out/A.<curve>.<p>.json。summA.py で集計 → out/summA.txt
- runB3.py（mod p²、ℓ ≡ 1・a_ℓ ≡ 2 mod p²、λ = loc mod p²、w = λ₁×λ₂）→ out/B.*.json。summB.py → out/summB.txt（p=3 の 4 曲線だけ）
- csp.py：模型 H_A（各 ℓ の対称形 A_ℓ で全ての次数 3 の係数を出す）を F_p 上の総当たりで解く。csp2.py は変種、synth.py は合成データで道具を検証
- 作業場所は /home/user/b16（bin/theta3 をそこでビルド、kur.gp・weilP.gp は trackA-tools/kurihara/、tab3.gp は trackB/b13/ から写す）
- ログは log/B.md B290〜B293、引き継ぎ handoff/B-16.md

（リポジトリ版の注）共有フォルダ bsd-research/trackB/b16/ の道具の写し。JSON の出力（out/A.*.json・B.*.json）は共有フォルダにだけ置く。
