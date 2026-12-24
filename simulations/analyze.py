"""Summarise simulated N: mean, variance/n, skewness, excess kurtosis,
distance to the normal law (with continuity correction) and two-sample distance
to the occupancy model of the same n. d(normal) standardizes by the sample mean
and variance, d(Thm 1) by c(n) = n(1-(1-1/n)^n) and sigma^2 n as in Theorem 1.
Reads data/*.npy written by runall.sh. Needs NumPy and SciPy."""
import sys
import numpy as np
from scipy.stats import norm, skew, kurtosis

RUNS = [  # (label, file, n, occupancy file)
    ("Z_256", "Z256", 256, "occ256"),
    ("(Z_2)^8", "E8", 256, "occ256"),
    ("occupancy 256", "occ256", 256, None),
    ("Z_1024", "Z1024", 1024, "occ1024"),
    ("(Z_2)^10", "E10", 1024, "occ1024"),
    ("occupancy 1024", "occ1024", 1024, None),
    ("Z_4096", "Z4096", 4096, "occ4096"),
    ("(Z_2)^6 x Z_64", "Z2_6xZ64", 4096, "occ4096"),
    ("(Z_2)^12", "E12", 4096, "occ4096"),
    ("occupancy 4096", "occ4096", 4096, None),
    ("Z_4095 (odd)", "Z4095", 4095, "occ4095"),
    ("occupancy 4095", "occ4095", 4095, None),
]


def ecdf_on(v, grid):
    v = np.sort(v)
    return np.searchsorted(v, grid, side="right") / v.size


def summary(v, n):
    mu, sd = v.mean(), v.std()
    grid = np.arange(v.min(), v.max() + 1)
    d_norm = np.max(np.abs(ecdf_on(v, grid) - norm.cdf((grid + 0.5 - mu) / sd)))
    return mu, v.var() / n, skew(v), kurtosis(v), d_norm, grid


rows = []
for label, f, n, occ in RUNS:
    try:
        v = np.load(f"data/{f}.npy").astype(float)
    except FileNotFoundError:
        continue
    mu, vn, sk, ku, dn, grid = summary(v, n)
    c_n, s_n = n * (1 - (1 - 1 / n) ** n), np.sqrt((np.exp(-1) - 2 * np.exp(-2)) * n)
    d_thm = np.max(np.abs(ecdf_on(v, grid) - norm.cdf((grid + 0.5 - c_n) / s_n)))
    d_occ = ""
    if occ:
        try:
            w = np.load(f"data/{occ}.npy").astype(float)
            g = np.arange(min(v.min(), w.min()), max(v.max(), w.max()) + 1)
            d_occ = f"{np.max(np.abs(ecdf_on(v, g) - ecdf_on(w, g))):.4f}"
        except FileNotFoundError:
            pass
    occ_mean = n * (1 - (1 - 1 / n) ** n)
    rows.append((label, n, v.size, mu - occ_mean, vn, sk, ku, dn, d_thm, d_occ))

hdr = f"{'group':18s} {'n':>5s} {'samples':>8s} {'mean-occ':>9s} {'Var/n':>7s} {'skew':>8s} {'ex.kurt':>8s} {'d(normal)':>9s} {'d(Thm 1)':>8s} {'d(occ)':>7s}"
print(hdr)
for r in rows:
    print(f"{r[0]:18s} {r[1]:5d} {r[2]:8d} {r[3]:+9.3f} {r[4]:7.4f} {r[5]:+8.4f} {r[6]:+8.4f} {r[7]:9.4f} {r[8]:8.4f} {r[9]:>7s}")
print("\nTheory: Var/n -> 1/e - 2/e^2 =", round(np.exp(-1) - 2 * np.exp(-2), 4))
