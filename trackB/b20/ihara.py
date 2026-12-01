# B-20 (B323): numerical check of the graph "class number formula" (Hashimoto 1990, Northshield 1998).
# zeta_X(u)^{-1} = (1-u^2)^{r-1} det(I - A u + (D-I) u^2)  (Ihara-Bass), r = |E|-|V|+1.
# Prediction (recorded before running): for r >= 2, ord_{u=1} zeta_X^{-1} = r and the leading
# coefficient is (-1)^{r+1} 2^r (r-1) kappa(X), kappa = number of spanning trees = |Jac(X)|.
# u = 1 corresponds to s = 0 (u = q^{-s}): an edge point, and r-1 of the r zeros come from the
# explicit factor (1-u^2)^{r-1} (Euler characteristic), i.e. forced (A-23 table, type F2).
# Run: python3 ihara.py > ihara.out   (needs sympy, networkx, scipy)
import sympy as sp, itertools, networkx as nx
u=sp.symbols('u')
def check(G):
    A=sp.Matrix(nx.to_numpy_array(G).astype(int))
    n=A.shape[0]; D=sp.diag(*[sum(A.row(i)) for i in range(n)])
    r=G.number_of_edges()-n+1
    f=sp.expand((1-u**2)**(r-1)*(sp.eye(n)-A*u+(D-sp.eye(n))*u**2).det())
    k=0
    while sp.diff(f,u,k).subs(u,1)==0: k+=1
    lead=sp.diff(f,u,k).subs(u,1)/sp.factorial(k)
    kappa=round(nx.number_of_spanning_trees(G))
    print(G.name or '', 'r=',r,'ord=',k,'lead=',lead,'kappa=',kappa,'ratio=',sp.nsimplify(lead/kappa), 'pred (-1)^(r+1)2^r(r-1)=',(-1)**(r+1)*2**r*(r-1))
for G in [nx.complete_graph(4),nx.complete_graph(5),nx.petersen_graph(),nx.cycle_graph(5),nx.complete_bipartite_graph(3,3),nx.wheel_graph(6)]:
    check(G)
