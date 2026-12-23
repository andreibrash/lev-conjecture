# Data for Figure 1: 2*10^5 orderings each, n = 4096 (seeds 101-103).
set -e
python3 sim.py D_cyc.npy 200000 101 4096
python3 sim.py D_elem.npy 200000 102 elem 12 1
python3 sim.py D_occ.npy 200000 103 occ 4096
