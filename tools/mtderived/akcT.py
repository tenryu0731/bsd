# depth-2 AKC mod p with a given Manin table (fastk2), B_l from weilP.gp
import cypari2,sys,itertools,subprocess; pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
pari('read("kur.gp")'); pari('read("weilP.gp")')
ai,g1,g2,p,nl,tab=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
def pt(s):
    X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; return f'[{X}/{Z},{Y}/{Z}]'
pari(f'E=ellinit({ai}); Ps=[{pt(g1)},{pt(g2)}]')
inv=lambda x:pow(x,p-2,p)
L=[];l=7
while len(L)<nl:
    l=int(pari('nextprime(%d)'%(l+1)))
    if int(pari('kp(%d,%d)'%(l,p))): L.append(l)
B={}
for l in L:
    l1=inv(((l-1)//p)%p)
    for i,j in [(0,0),(0,1),(1,1)]:
        B[l,i,j]=int(pari('bwPQ(%d,%d,Ps[%d],Ps[%d])'%(l,p,i+1,j+1)))*l1%p
from collections import Counter
rat=[]
for a,b in itertools.combinations(L,2):
    R=(B[a,0,0]*B[b,1,1]+B[b,0,0]*B[a,1,1]-2*B[a,0,1]*B[b,0,1])%p
    ga,gb=int(pari.znprimroot(a).lift()),int(pari.znprimroot(b).lift())
    k=int(subprocess.run(["./bin/fastk2",str(p),tab,"2",str(a),str(ga),str(b),str(gb)],capture_output=True,text=True).stdout)
    rat.append(k*inv(R)%p if R else ('z' if k==0 else 'Z!'))
print(tab,"L",L,"ratios",Counter(rat))
