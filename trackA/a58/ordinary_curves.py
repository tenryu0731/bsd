# A-58 stage 2 (3): curves good ordinary at p = 3 with conductor prime to disc(L) = 2^a 5^b 17^c (first Dic3 field).
import cypari2
gp = cypari2.Pari()
curves = {"11a1": [0,-1,1,-10,-20], "14a1": [1,0,1,4,-6], "19a1": [0,1,1,-9,-15], "37a1": [0,0,1,-1,0],
          "43a1": [0,1,1,0,0], "389a1": [0,1,1,-2,0], "433a1": [1,0,0,0,1], "5077a1": [0,0,1,-7,6]}
for lab, ai in curves.items():
    E = gp.ellinit(ai); N = int(gp.ellglobalred(E)[0]); a3 = int(gp.ellap(E, 3))
    r = int(gp.ellanalyticrank(E)[0])
    ok = (N % 3 != 0) and (a3 % 3 != 0) and all(N % q for q in (2, 5, 17))
    print(f"{lab}: N={N} a_3={a3} r_an(E/Q)={r} good ordinary at 3: {N%3!=0 and a3%3!=0}  usable with L (disc 2,5,17): {ok}")
