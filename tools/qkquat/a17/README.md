# A-17: G*_p vs H* right-hand sides (p-adic only vs complex)

- `python3 gs.py '<ainvs>' p n d1,d2,...` prints q_p(E)/A(E) (p-adic BSD quotient, MTT via PARI ellpadicbsd) and, per d, the Greenberg–Stevens factor -L_p'(E^(d),1)·c_p/(log_p q_E·v'_d) and both right-hand sides Y_G (p-adic) and Y_H (complex).
- `python3 qpall.py` runs q_p(E)/A(E) over the A165 curve list (reads curves.py from bsd-research/trackA-tools/a165 in the project files).
- Result (bsd-research/log/A.md A204–A206): Y_G ≡ Y_H mod 5^8 for 655a = [0,0,1,-13,18] and 7495a = [0,0,1,2,9] on all K used in A-15/D-02, so the G*_p value test coincides with the H* value test already done in A-15.
