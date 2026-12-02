import cypari2
pari=cypari2.Pari(); pari.allocatemem(4*10**8)
for pol,tau in [('y^2+1','-1+y'),('y^2+y+1','y'),('y^2+1','y'),('y^2+y+1','-y')]:
    nf=pari.nfinit(pol); t=pari(f'Mod({tau},{pol})')
    E=pari.ellinit([1,t,1,-1-t,0],nf)
    M=pari.ellheightmatrix(E,[[0,0],[1,0]])
    print(pol,tau,'det(real height matrix)=',pari.matdet(M))
