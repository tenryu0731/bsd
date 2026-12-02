# B-46: Tamagawa ratio across 2-isogenies (falsification test)

Supports review B-46 (bsd-research/review/B-46-isogeny.md, project files): within an isogeny class the
Tr∞-built quantity Q(φ) = c_BSD(E)/c_BSD(E′) (c_BSD = Ω·∏c_v/#tors², PARI `ellbsd`) is ±ℓ^k with
k ≡ rank (mod 2), and carries no rank information beyond parity (excess carried by Ш).

- `tamratio.py [NMAX]`: y² = x³+ax²+bx, |a|≤25, |b|≤80, conductor < NMAX. Output `tamratio.out` (NMAX = 10⁷, 6,788 curves, 0 violations).
- `sha_check.py`: rank 0, conductor < 2·10⁵: Q equals Ш_an(E′)/Ш_an(E). Output `sha_check.out`.

Requires `pip install cypari2`. Scripts only; no Lean changes.
