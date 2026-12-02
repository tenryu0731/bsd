\\ Independent check of PARI ellpadicheight first component f via formal-group sigma (c = 0, given model).
\\ For Q in kernel of reduction mod p (and good at bad primes), f_true = log_p(den x(Q)) - 2 log_p(sigma_0(Q)),
\\ where -d^2/dz^2 log sigma_0 = x (given model).  Also g_true = -(log_E Q)^2.
formalw(e, N) = {
  my(a1=e.a1,a2=e.a2,a3=e.a3,a4=e.a4,a6=e.a6, w = t^3 + O(t^(N+3)));
  for(i=1, N, w = t^3 + a1*t*w + a2*t^2*w + a3*w^2 + a4*t*w^2 + a6*w^3);
  w;
}
sigma0ser(e, N) = {
  my(w = formalw(e, N+6), x = t/w, y = -1/w, om, F, G, ls);
  om = deriv(x,t)/(2*y + e.a1*x + e.a3);       \\ dz/dt
  F = -intformal(x*om, t);                     \\ d log sigma/dz up to constant
  \\ remove constant term so that F = 1/z + O(z)
  my(z = intformal(om, t), Fz = F - 1/z);
  F = F - polcoef(Fz, 0, t);
  G = F*om - 1/t;
  ls = intformal(G, t);
  [t*exp(ls), z];
}
indep(e, p, n, Q, N) = {
  my(S = sigma0ser(e, N), tq = -Q[1]/Q[2] + O(p^(n+10)), sg, zz, f, g);
  sg = subst(truncate(S[1]), t, tq);
  zz = subst(truncate(S[2]), t, tq);
  f = log(denominator(Q[1]) / sg^2);
  g = -zz^2;
  [f, g];
}
\\ check s2: sigma_c = sigma_0*exp(-c z^2/2)?? sign: -d^2 log sigma_c/dz^2 = x + c  => log sigma_c = log sigma_0 - c z^2/2
s2check(e, p, n, N) = {
  my(S = sigma0ser(e, N), c = ellpadics2(e, p, n), sc, v = []);
  sc = S[1]*exp(-c*S[2]^2/2);
  for(k=1, N, my(co = polcoef(sc, k, t)); if(co != 0, v = concat(v, valuation(co, p))));
  vecmin(v);
}
