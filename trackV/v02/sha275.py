import cypari2
pari=cypari2.Pari()
E=pari.ellinit([0,1,1,-195508,-33338481])
for c in pari.ellisomat(E,0,1)[0]:
    F=pari.ellinit(c)
    L=pari.lfun(F,1)
    om=pari.ellbsd(F)  # real period times prod c_p? check doc: returns Omega*prod c_p? 
    tors=pari.elltors(F)[0]
    sha=L*tors**2/om
    print(pari.ellminimalmodel(F)[1:3] if False else F[:5], 'deg',pari.ellmoddegree(F),'tors',tors,'sha_an',sha)
