set -e
mkdir -p data
S=1000000
python3 sim.py data/Z4096.npy $S 11 4096
python3 sim.py data/E12.npy $S 12 elem 12 1 &
python3 sim.py data/Z2_6xZ64.npy $S 13 elem 6 64
wait
python3 sim.py data/occ4096.npy $S 14 occ 4096 &
python3 sim.py data/Z4095.npy $S 15 4095
wait
python3 sim.py data/occ4095.npy $S 16 occ 4095 &
python3 sim.py data/Z1024.npy $S 21 1024
wait
python3 sim.py data/occ1024.npy $S 22 occ 1024 &
python3 sim.py data/E10.npy $S 23 elem 10 1
wait
python3 sim.py data/Z256.npy $S 31 256 &
python3 sim.py data/occ256.npy $S 32 occ 256
wait
python3 sim.py data/E8.npy $S 33 elem 8 1
echo DONE
