"""Exact M and B along random orderings, batched. Usage: simB.py KIND n SAMPLES SEED BATCH OUT.npy
KIND = cyc (Z_n) or elem (Z_2^a, n = 2^a; addition = xor)."""
import sys, numpy as np
kind, n, samples, seed, batch, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
rng = np.random.default_rng(seed)
add = (lambda a, b: (a + b) % n) if kind == "cyc" else (lambda a, b: np.bitwise_xor(a, b))
q = 1 - 1 / n
w = q ** (n - np.arange(1, n + 1))
res = []
done = 0
while done < samples:
    b = min(batch, samples - done)
    x = np.argsort(rng.random((b, n)), axis=1)
    vis = np.zeros((b, n), dtype=bool)
    rows = np.arange(b)
    S = np.zeros(b, dtype=np.int64)
    Nk = np.zeros(b)
    M = np.zeros(b); B = np.zeros(b)
    for k in range(1, n + 1):
        r = n - k + 1
        U = n - Nk
        if k - 1 <= r:
            used = x[:, :k - 1]
            A = (~vis[rows[:, None], add(S[:, None], used)]).sum(axis=1) if k > 1 else 0
            pi = (U - A) / r
        else:
            rem = x[:, k - 1:]
            pi = (~vis[rows[:, None], add(S[:, None], rem)]).sum(axis=1) / r
        S = add(S, x[:, k - 1])
        xi = (~vis[rows, S]).astype(float)
        M += w[k - 1] * (xi - pi)
        B += w[k - 1] * (pi - U / n)
        vis[rows, S] = True
        Nk += xi
    res.append(np.stack([Nk, M, B], axis=1))
    done += b
res = np.concatenate(res)
occ = n * (1 - q ** n)
assert np.allclose(res[:, 0] - occ, res[:, 1] + res[:, 2], atol=1e-6)
np.save(out, res)
print(kind, n, samples, "VarB", res[:, 2].var(ddof=1), "VarN/n", res[:, 0].var(ddof=1) / n)
