# B-21: normalised elliptic divisibility sequence V_n = d^{n^2-1} psi_n(P), d(nP) = d(P)|V_n| (Ayad, P nonsingular
# mod every prime on an integral minimal model), computed mod a prime l by a double/double-add ladder.

def init_vals(ai, A, B, d, mod=None):
    a1, a2, a3, a4, a6 = ai
    b2 = a1*a1 + 4*a2; b4 = 2*a4 + a1*a3; b6 = a3*a3 + 4*a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    # normalised EDS V_n = d^{n^2-1} psi_n (V_1 = 1); d(nP) = d(P)*|V_n| under Ayad's hypothesis
    W1 = 1
    W2 = (2*B + a1*A*d + a3*d**3)
    W3 = (3*A**4 + b2*A**3*d**2 + 3*b4*A**2*d**4 + 3*b6*A*d**6 + b8*d**8)
    F = (2*A**6 + b2*A**5*d**2 + 5*b4*A**4*d**4 + 10*b6*A**3*d**6 + 10*b8*A**2*d**8
         + (b2*b8 - b4*b6)*A*d**10 + (b4*b8 - b6*b6)*d**12)
    W4 = W2*F
    if mod: return [v % mod for v in (W1, W2, W3, W4)]
    return [W1, W2, W3, W4]

def W_upto(ai, A, B, d, n):
    """exact integers W_0..W_n (for checking)"""
    W1, W2, W3, W4 = init_vals(ai, A, B, d)
    W = [0, W1, W2, W3, W4]
    for m in range(5, n+1):
        if m % 2:  # m=2k+1
            k = m//2
            W.append(W[k+2]*W[k]**3 - W[k-1]*W[k+1]**3)
        else:
            k = m//2
            num = W[k]*(W[k+2]*W[k-1]**2 - W[k-2]*W[k+1]**2)
            assert num % W2 == 0
            W.append(num//W2)
    return W

def block_mod(ai, A, B, d, l, k):
    """returns dict j->W_j mod l for j in k-3..k+4, via double/double-add ladder"""
    W1, W2, W3, W4 = init_vals(ai, A % l, B % l, d % l, l)
    inv2 = pow(W2, -1, l)
    W5 = (W4*W2**3 - W1*W3**3) % l
    blk = [(-W2) % l, (-W1) % l, 0, W1, W2, W3, W4, W5]   # k=1: indices -2..5
    def get(bl, kk, i): return bl[i - (kk - 3)]
    def wv(bl, kk, m):  # W_m from block centred at kk, m in [2kk-3, 2kk+5]
        if m % 2 == 0:
            n = m//2
            g = lambda i: get(bl, kk, i)
            return g(n)*(g(n+2)*g(n-1)**2 - g(n-2)*g(n+1)**2) * inv2 % l
        n = (m-1)//2
        g = lambda i: get(bl, kk, i)
        return (g(n+2)*g(n)**3 - g(n-1)*g(n+1)**3) % l
    kk = 1
    for bit in bin(k)[3:]:
        if bit == '0':
            nb = [wv(blk, kk, 2*kk + j) for j in range(-3, 5)]; kk = 2*kk
        else:
            nb = [wv(blk, kk, 2*kk + 1 + j) for j in range(-3, 5)]; kk = 2*kk + 1
        blk = nb
    assert kk == k
    return {kk + j: blk[j+3] for j in range(-3, 5)}

def Wn_mod(ai, A, B, d, l, n):
    return block_mod(ai, A, B, d, l, n)[n]
