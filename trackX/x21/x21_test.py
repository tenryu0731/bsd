import time
from x21_engine import *
one=[1]
# R1: T = Lambda_2, J=T, U=(t), V=T
for X0 in (0,3):
    o=analyse(1,[[1]],J=[[1]],L=[[t]],U=[[t]],V=[[1]],D=10,X0=X0); print('R1',X0,o,admissible(o))
# R3
for X0 in (0,3):
    o=analyse(1,[[1]],J=[[1]],L=[[t**3]],U=[[t**3]],V=[[1]],D=10,X0=X0); print('R3',X0,o['r'],o['e'],o['N'],admissible(o))
# P13 of X-20: node glued along t=0 (constant in X), J = conductor (t,t)-free over normalization
taus=[[1,1],[t,0]]
J=[[t,0],[0,t]]; U=[[t,t**3]]; L=[[t*t,0],[0,t**4]]  # L=UJ
for X0 in (0,3):
    t0=time.time(); o=analyse(2,taus,J=J,L=L,U=U,V=[[1,1]],D=12,X0=X0); print('P13',X0,o['r'],o['e'],o['N'],o['lenM'],admissible(o),round(time.time()-t0,1))
