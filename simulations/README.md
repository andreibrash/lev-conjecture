# Simulation code for Section 11 (Numerical experiments)

These experiments illustrate the results; they are not used in any proof. Requires Python 3 with NumPy
(and Matplotlib for the figures). All random seeds are fixed in the commands below.

| Output in the paper | Command | Seeds |
|---|---|---|
| "Shape of the distribution" (10^6 orderings for 8 groups and the occupancy model) | `bash runall.sh` (writes `data/*.npy`, via `sim.py`) | 12-33, as listed in `runall.sh` |
| Figure 1 (n = 4096, 2*10^5 orderings each) | `bash run_fig1.sh` | 101, 102, 103 |
| Figure 2 and the Var B values | `bash runB.sh cyc; bash runB.sh elem` (via `simB.py`) | seed = n |
| n E(pi_k - U_{k-1}/n)^2 at k = n/4, n/2, 3n/4 | `python3 d_test.py cyc` (n = 256, 1024, 4096 with 1000, 400, 100 orderings) | seed = n |
| Figures 1 and 2 from the data files | `python3 figs.py OUTDIR` (run in the folder with `D_*.npy`, `B_*.npy`) | - |

`sim.py` samples N for Z_{m1} x ... x Z_{mr}, for (Z_2)^a x Z_m, and for the occupancy model.
`simB.py` computes the martingale part M and the bias B of Lemma 1 exactly along random orderings
(and checks N - c(n) = M + B). `runB.sh` uses 40000, 20000, 5000, 2000, 200 orderings for
n = 256, 1024, 4096, 16384, 65536.
