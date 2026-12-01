# F-14: numerical check of the H19-2 repair (rational elliptic surfaces from cubic pencils)

Run with `gp -q -s 2G <script>.gp` (PARI/GP 2.15).

- `lib.gp`: local power-series parametrisation of a plane cubic, pencil of cubics through a base scheme
  (points with contact order along C0), Weierstrass model of a plane cubic with a rational point and
  explicit point map (`cub2W`, `mapPt`), Kodaira types of the generic fibre over Q(t) (`kodaira`).
- `common.gp`: embeddings by L(2O+P), specialisation, independence test via psi_p : E(F_p) -> E[5].
- `run6.gp`, `run6b.gp`, `run6c.gp`: r = 6 (D = 2O+P6, tangent at O through P6).
- `run7.gp`, `run7dbg.gp`: r = 7 (D = 2O+T, T = P1+P2+P3, P1P2P3 collinear).
- `runflex.gp`: flex embedding, r = 5, 4, 3 (k = 8 - r infinitely near points at O).
- `runhole.gp`: H-19's generic pencil with dependent base points (generic rank 8, t = 0 not injective).
- `*.out`: outputs. Summary in bsd-research/log/F.md F81.
