K=$1
for spec in "256 40000 500" "1024 20000 200" "4096 5000 100" "16384 2000 50" "65536 200 20"; do
  set -- $spec
  python3 simB.py $K $1 $2 $1 $3 B_${K}_$1.npy
done
