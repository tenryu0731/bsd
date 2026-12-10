# I-41: local factors for the rank-2 family F_2 (scripts only, no Lean)

`localc.py l1 l2 ...` enumerates all (a1,a,b,a3) in F_l^4 for
y^2 + a1 x y + a3 y = x(x-a)(x-b) and prints E[a_l], E[a_l^2]/l, E[L_l(E,1)]
and the partial Euler product c_F = prod (1-1/l)^{-2} E_l[L_l(E,1)]
(non-minimal models at l ignored; density O(l^-2)).

Output (l <= 23): E[a_l] = -2 + 3/l - 1/l^2 exactly, factors ~ 1 + 3.2/l^2,
partial product 6.445, extrapolated c_F ~ 6.6.
Write-up: bsd-research/review/I-41-chain.md (project files).
