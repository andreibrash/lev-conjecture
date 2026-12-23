import numpy as np, glob, os, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from math import erf, sqrt, e
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False,
  "axes.edgecolor": "#666666", "axes.labelcolor": "#191919", "xtick.color": "#666666", "ytick.color": "#666666",
  "font.family": "serif"})
C = ["#257de0", "#f47230", "#00b894"]
out = sys.argv[1]
n = 4096
cn = n * (1 - (1 - 1/n)**n); s2 = 1/e - 2/e**2
Phi = np.vectorize(lambda z: 0.5 * (1 + erf(z / sqrt(2))))
data = [("$\\mathbb{Z}_{4096}$", np.load("D_cyc.npy")), ("$(\\mathbb{Z}_2)^{12}$", np.load("D_elem.npy")), ("occupancy", np.load("D_occ.npy"))]
fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.6))
# (a) histogram of the cyclic group, standardized with c(n) and sigma^2 n, against N(0,1)
z = (data[0][1] - cn) / sqrt(s2 * n)
vals, cnts = np.unique(data[0][1], return_counts=True)
zs = (vals - cn) / sqrt(s2 * n); dz = 1 / sqrt(s2 * n)
ax[0].bar(zs, cnts / cnts.sum() / dz, width=dz * 0.8, color=C[0], linewidth=0)
xx = np.linspace(-4, 4, 400)
ax[0].plot(xx, np.exp(-xx**2 / 2) / sqrt(2 * np.pi), color="#191919", lw=1.2)
ax[0].set_xlim(-4, 4); ax[0].set_xlabel("$(N-c(n))/\\sqrt{\\sigma^2 n}$"); ax[0].set_ylabel("density")
ax[0].set_title("(a) $\\mathbb{Z}_{4096}$, $2\\cdot10^5$ orderings", fontsize=9)
ax[0].text(1.3, 0.33, "$\\mathcal{N}(0,1)$", fontsize=8)
# (b) empirical CDF minus normal CDF (continuity corrected)
grid = np.arange(int(cn - 4.5 * sqrt(s2 * n)), int(cn + 4.5 * sqrt(s2 * n)))
for (lab, d), col in zip(data, C):
    ecdf = np.searchsorted(np.sort(d), grid, side="right") / d.size
    diff = ecdf - Phi((grid + 0.5 - cn) / sqrt(s2 * n))
    ax[1].plot((grid - cn) / sqrt(s2 * n), diff * 1000, color=col, lw=1.4, label=lab)
band = 1000 * 2 * 0.5 / sqrt(data[0][1].size)
ax[1].axhspan(-band, band, color="#e6e6e6", zorder=0)
ax[1].axhline(0, color="#999999", lw=0.6)
ax[1].set_xlim(-4, 4); ax[1].set_xlabel("$x$"); ax[1].set_ylabel("$10^3\\,(F_n(x)-\\Phi(x))$")
ax[1].set_title("(b) distribution function minus $\\Phi$", fontsize=9)
ax[1].legend(frameon=False, fontsize=8, loc="lower right")
fig.tight_layout(); fig.savefig(os.path.join(out, "fig_dist.pdf")); fig.savefig(os.path.join(out, "fig_dist.png"), dpi=150)
# Var B
fig, ax = plt.subplots(figsize=(3.4, 2.5))
for kind, lab, col, mk in [("cyc", "cyclic", C[0], "o"), ("elem", "elementary abelian 2-group", C[1], "s")]:
    ns, vs, es = [], [], []
    for f in glob.glob(f"B_{kind}_*.npy"):
        m = int(f.split("_")[-1][:-4]); B = np.load(f)[:, 2]; v = B.var(ddof=1)
        ns.append(m); vs.append(v); es.append(v * sqrt(2 / (B.size - 1)))
    o = np.argsort(ns); ns, vs, es = np.array(ns)[o], np.array(vs)[o], np.array(es)[o]
    ax.errorbar(ns, vs, yerr=2 * es, color=col, marker=mk, ms=5, lw=1.5, capsize=2, label=lab)
    print(kind, list(zip(ns, np.round(vs, 3), np.round(es, 3))))
ax.set_xscale("log", base=2); ax.set_xlabel("$n$"); ax.set_ylabel("Var $B$"); ax.set_ylim(0, 3.6)
ax.legend(frameon=False, fontsize=8, loc="upper left")
fig.tight_layout(); fig.savefig(os.path.join(out, "fig_varB.pdf")); fig.savefig(os.path.join(out, "fig_varB.png"), dpi=150)
for lab, d in data:
    z = (d - cn) / sqrt(s2 * n); print(lab, d.size, d.mean() - cn, d.var() / n, ((z - z.mean())**3).mean() / z.std()**3)
