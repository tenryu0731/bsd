# B-24: arithmetic "helicity" from prime linking numbers (falsification test)

`python3 linking.py [X]` (needs cypari2, numpy). For 8 curves of rank 0-4, computes
H = sum_{p!=q} b_p b_q (q/p) / sum b_p^2 over primes p = 1 mod 4 (Morishita mod-2 linking),
with weights a_p/sqrt(p) (H) and a_p log p / p (H2), against a random-sign null; control C is the
explicit-formula bias. Output for X = 2e5 in `linking_2e5.out`: H, H2 are indistinguishable from
the null and show no rank dependence; C does. Numerics are not proofs. Log: bsd-research log/B.md B358.
