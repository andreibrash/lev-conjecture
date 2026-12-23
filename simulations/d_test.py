"""Size of the individual bias terms D_k = pi_k - u_{k-1} (see mart_test.py).
Reports n*E[D_k^2] at k = n/4, n/2, 3n/4, the Minkowski bound
(sum_k w_k ||D_k||_2)^2 / n, and the true Var(B)/n."""
import sys
import numpy as np

def run(kind, n, samples, seed):
    rng = np.random.default_rng(seed)
    q = 1 - 1 / n
    w = q ** (n - np.arange(1, n + 1))
    Ds = np.zeros((samples, n))
    elems = np.arange(n)
    for s in range(samples):
        x = rng.permutation(n)
        visited = np.zeros(n, bool); remaining = np.ones(n, bool)
        S = 0; Nk = 0
        for k in range(1, n + 1):
            rem = elems[remaining]
            cand = (S + rem) % n if kind == "cyc" else np.bitwise_xor(S, rem)
            pi = np.count_nonzero(~visited[cand]) / rem.size
            Ds[s, k - 1] = pi - (n - Nk) / n
            y = x[k - 1]
            S = (S + y) % n if kind == "cyc" else S ^ y
            if not visited[S]:
                Nk += 1
            visited[S] = True; remaining[y] = False
    m2 = (Ds ** 2).mean(axis=0)
    B = Ds @ w
    mink = (w * np.sqrt(m2)).sum() ** 2 / n
    print(f"{kind} n={n}: n*E[D^2] at n/4,n/2,3n/4 = "
          + ", ".join(f"{n * m2[int(f * n)]:.3f}" for f in (0.25, 0.5, 0.75))
          + f"   Minkowski/n = {mink:.3f}   Var(B)/n = {B.var() / n:.5f}")

for n, S in ((256, 1000), (1024, 400), (4096, 100)):
    run(sys.argv[1], n, S, n)
