# J-03: visibility of Sha at level N vs modular degree (scripts only)

- `cremona_vis.py CRDIR OUT.jsonl [mine.jsonl]`: reads Cremona ecdata `allbsd.*` and `degphi.*`
  (N < 500000), and for every optimal curve and every prime p | #Sha_an records whether p | m_E
  (necessary for Sha[p] to be visible in J_0(N), Cremona–Mazur 2000 §3). Output summary: `cremona_vis_out.txt`.
- `sha_moddeg.py NMIN NMAX OUT DATADIR`: independent PARI computation (ellanalyticrank, ellbsd,
  ellmoddegree) used as a cross-check (11,575 curves, 0 mismatches).
- Sha values are analytic (assume BSD). Numerical data is not a proof.
- Write-up: bsd-research/log/J.md J09–J12, handoff/J-03.md (project files).
