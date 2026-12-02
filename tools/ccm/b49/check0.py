# consistency: build_jet(j=0) vs trackH/h32 build()
import sys; sys.path.insert(0,'.')
from jetform import *
sys.path.insert(0,'../h32')
from ccm_lfun import build
mp.mp.dps = 30
E = pari.ellminimalmodel(pari.ellinit([0,1,1,-2,0]))
Q0, idx, L, a = build(E, 1000, 5)
Q1, idx, L, a = build_jet(E, 1000, 5, 0)
d = max(abs(Q0[i,k]-Q1[i,k]) for i in range(len(idx)) for k in range(len(idx)))
d2 = max(abs(Q0[i,k]-mp.conj(Q1[i,k])) for i in range(len(idx)) for k in range(len(idx)))
print("max|Q_h32 - Q_jet0| =", mp.nstr(d,5), " vs conj:", mp.nstr(d2,5))
print(mp.nstr(Q0[0,1],10), mp.nstr(Q1[0,1],10))
