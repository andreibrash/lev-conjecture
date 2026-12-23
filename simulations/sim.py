"""Simulate N = number of distinct partial sums of a uniformly random ordering
of a finite abelian group G = Z_{m1} x ... x Z_{mr}, and the occupancy model
(n balls into n urns), to check whether N is asymptotically normal.

Usage: python3 sim.py OUTFILE SAMPLES SEED m1 [m2 ...]     (group)
       python3 sim.py OUTFILE SAMPLES SEED elem a m          ((Z_2)^a x Z_m)
       python3 sim.py OUTFILE SAMPLES SEED occ n            (occupancy model)
Writes the raw values of N as int32 to OUTFILE (.npy).
"""
import sys
import numpy as np


def sim_group(moduli, samples, rng, batch=1000):
    moduli = list(moduli)
    n = int(np.prod(moduli))
    # coordinates of element i in mixed radix
    idx = np.arange(n)
    coords = []
    rem = idx.copy()
    for m in moduli:
        coords.append(rem % m)
        rem //= m
    weights = np.cumprod([1] + moduli[:-1])
    out = np.empty(samples, dtype=np.int32)
    done = 0
    while done < samples:
        b = min(batch, samples - done)
        perm = np.argsort(rng.random((b, n)), axis=1)
        code = np.zeros((b, n), dtype=np.int64)
        for c, m, w in zip(coords, moduli, weights):
            s = np.cumsum(c[perm], axis=1) % m
            code += s * w
        code.sort(axis=1)
        out[done:done + b] = 1 + (np.diff(code, axis=1) != 0).sum(axis=1)
        done += b
    return out


def sim_elem(a, m, samples, rng, batch=1000):
    """G = (Z_2)^a x Z_m, element i <-> (i // m as bitmask, i % m)."""
    n = (2 ** a) * m
    idx = np.arange(n)
    bits, cyc = idx // m, idx % m
    out = np.empty(samples, dtype=np.int32)
    done = 0
    while done < samples:
        b = min(batch, samples - done)
        perm = np.argsort(rng.random((b, n)), axis=1)
        sb = np.bitwise_xor.accumulate(bits[perm], axis=1)
        sc = np.cumsum(cyc[perm], axis=1) % m
        code = sb * m + sc
        code.sort(axis=1)
        out[done:done + b] = 1 + (np.diff(code, axis=1) != 0).sum(axis=1)
        done += b
    return out


def sim_occ(n, samples, rng, batch=1000):
    out = np.empty(samples, dtype=np.int32)
    done = 0
    while done < samples:
        b = min(batch, samples - done)
        x = rng.integers(0, n, size=(b, n))
        x.sort(axis=1)
        out[done:done + b] = 1 + (np.diff(x, axis=1) != 0).sum(axis=1)
        done += b
    return out


if __name__ == "__main__":
    outfile, samples, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed)
    if sys.argv[4] == "occ":
        vals = sim_occ(int(sys.argv[5]), samples, rng)
    elif sys.argv[4] == "elem":
        vals = sim_elem(int(sys.argv[5]), int(sys.argv[6]), samples, rng)
    else:
        vals = sim_group([int(a) for a in sys.argv[4:]], samples, rng)
    np.save(outfile, vals)
