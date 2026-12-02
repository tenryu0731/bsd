import cypari2, itertools, json
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
seen={}; out=[]
for a1,a3,a2 in itertools.product([0,1],[0,1],[-1,0,1]):
  for a4 in range(-12,13):
    for a6 in range(-12,13):
      try: E=pari.ellinit([a1,a2,a3,a4,a6])
      except Exception: continue
      if E.ellglobalred if False else pari('#%s'%E)==0: continue
      g=pari.ellglobalred(E); N=int(g[0])
      if N>3000 or N in seen: continue
      Em=pari.ellchangecurve(E,g[1])
      key=str(Em[:5])
      r=int(pari.ellanalyticrank(Em)[0])
      seen[N]=1
      if r!=2: continue
      rk=pari.ellrank(Em)
      if int(rk[0])!=2 or int(rk[1])!=2: continue
      out.append((N,[int(c) for c in Em[:5]]))
out.sort(); print(len(out)); print(out[:30])
json.dump(out,open('rank2.json','w'))
