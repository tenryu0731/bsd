\\ L-16 (2026-12-02): Frobenius on D = H^1_dR(E/Q_p) computed WITHOUT PARI's ellpadicfrobenius (Kedlaya),
\\ via Katz's description of the Dieudonne module of the formal group (Katz, "Crystalline cohomology, Dieudonne modules
\\ and Jacobi sums", 1981): phi is induced by t -> t^p on quasi-logarithms, and lambda(t^p) - A lambda_omega - B lambda_eta
\\ has bounded denominators iff phi(.) = A omega + B eta.  Valid when the formal group has height 2 (supersingular p);
\\ for ordinary p the 2x2 system is degenerate (D of the formal group is 1-dimensional).
\\ Precision: about p^(k/2) for n = p^k (the coefficients b_{p^k} have valuation ~k/2).
\\ Usage: katzsolve(ellinit(a), p, k, K, ms, 0) -> [Phi, residual valuations]; Phi has columns phi(omega), phi(eta)
\\ in the basis (omega, eta) of the given (p-integral) model, the same convention as ellpadicfrobenius.
red(P, q) = lift(Mod(1,q)*P);
trunc(P, N) = if(poldegree(P,t) < N, P, Pol(Vecrev(Vecrev(P)[1..N]), t)); \\ keep terms t^0..t^(N-1)
mulT(A, B, N, q) = red(trunc(A*B, N), q);
\\ inverse of unit series U (U(0) unit mod q) to N terms
invT(U, N, q) = {
  my(c0 = polcoef(U,0,t), V = lift(Mod(1/c0, q)), n = 1);
  while(n < N, n = min(2*n, N); V = red(trunc(V*(2 - trunc(U, n)*V), n), q));
  V;
}
\\ formal w(t) = t^3 + ... mod q to degree < N  (Newton)
formalwq(e, N, q) = {
  my(a1=e.a1,a2=e.a2,a3=e.a3,a4=e.a4,a6=e.a6, w = t^3, n = 4, G, Gp, w2, w3);
  while(n < N, n = min(2*n, N);
    w2 = mulT(w,w,n,q); w3 = mulT(w2,w,n,q);
    G = red(trunc(t^3 + a1*t*w + a2*t^2*w + a3*w2 + a4*t*w2 + a6*w3 - w, n), q);
    Gp = red(trunc(a1*t + a2*t^2 + 2*a3*w + 2*a4*t*w + 3*a6*w2 - 1, n), q);
    w = red(w - mulT(G, invT(Gp, n, q), n, q), q));
  w;
}
\\ returns [om, et] mod q: om[n] = coeff of t^(n-1) in omega/dt (n = 1..N); et[j] = coeff of t^(j-3) in eta/dt
\\ (eta/dt = t^-2 + 0*t^-1 + ..., no residue), valid for j <= N+1.  Checked against ellformaldifferential.
formaldiffq(e, N, q) = {
  my(w = formalwq(e, N+4, q), U, V, Ui, om, D, eta);
  U = Pol(Vecrev(Vecrev(w)[4..N+4]), t);            \\ w / t^3, N+1 terms
  \\ w = t^3 U ; w' = 3t^2 U + t^3 U' ; w - t w' = t^3 U - 3 t^3 U - t^4 U' = t^3(-2U - tU')
  V = red(-2*U - t*deriv(U,t), q);
  Ui = invT(U, N+3, q);
  D = red(trunc(-2 + e.a1*t + e.a3*t^3*U, N+3), q);
  om = mulT(V, mulT(Ui, invT(D, N+3, q), N+3, q), N+3, q);   \\ omega/dt
  eta = mulT(om, Ui, N+3, q);                                   \\ t^2 * eta/dt
  [Vecrev(om)[1..N], Vecrev(eta)];    \\ eta coefficients: eta/dt = sum_j eta[j] t^(j-3)
}
kbb(om, n) = if(n >= 1 && denominator(n)==1 && n <= #om, om[n], 0);
kee(et, n) = if(n >= 1 && denominator(n)==1 && n+2 <= #et, et[n+2], 0);
\\ Frobenius matrix (columns phi(omega), phi(eta)) in basis (omega, eta); equations hold mod p^(k - c0)
katzsolve(e, p, k, K, ms, c0) = {
  my(q = p^K, N = p^k*vecmax(ms) + 2, F = formaldiffq(e, N, q), om = F[1], et = F[2], pr = k - c0, res = [], rows, A, y1, y2, X1, X2);
  rows = vector(#ms, i, my(n = p^k*ms[i]); [kbb(om,n), kee(et,n), p*kbb(om,n/p), p*kee(et,n/p)]);
  A = matrix(2,2,i,j, rows[i][j] + O(p^K));
  y1 = [rows[1][3] + O(p^pr), rows[2][3] + O(p^pr)]~;
  y2 = [rows[1][4] + O(p^pr), rows[2][4] + O(p^pr)]~;
  X1 = matsolve(A, y1); X2 = matsolve(A, y2);
  for(i = 3, #ms, res = concat(res, [valuation(rows[i][3] - rows[i][1]*X1[1] - rows[i][2]*X1[2], p), valuation(rows[i][4] - rows[i][1]*X2[1] - rows[i][2]*X2[2], p)]));
  [matconcat([X1, X2]), res];
}
