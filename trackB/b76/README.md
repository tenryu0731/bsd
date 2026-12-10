# B-76: P-less orthogonal random model and Sch^Sel (scripts and outputs only)

No Lean. Report: bsd-research/review/B-76-random-model.md (project files).

- `b76_weights.py q amax` — exact unipotent class weights w(lam) = sum_eps #U_lam(O_a^eps)/|O_a^eps| by full enumeration of O(a, F_q); prints P(semisimple | algebraic multiplicity a) and the geometric-conditioning ratios (lemma "direction"). Outputs `out/w_q*.out`.
- `b76_lambda.py`, `b76_lambda_list.py`, `b76_retry.py`, `b76_select.py` — falsification test: Iwasawa lambda-invariants (PARI `ellpadiclambdamu`) of Cremona curves of rank 1, 2, 3 at p = 5, 7, 11, 13 (filters in the docstrings). Needs PARI elldata (pari.math.u-bordeaux.fr/pub/pari/packages/elldata.tgz) in `/tmp/cypari2-pari/share/pari/elldata` for cypari2 wheels.
- `b76_stats.py` — tallies; `out/stats_final.out`. Lines starting with `#ERR` are PARI stack overflows (not counted).
- `gf.py` — copy of `trackY/y01/gf.py`.
