# GitHub #111. One piece of work: bash program/experiments/mktd1_loeb_second_list.sh SECONDS, until "left 0"; then with the word assemble. First: bash tools/heap_debug.sh save.
cd "$(dirname "$0")/.."; D=../build/heap/second; mkdir -p $D; WHAT=$1
LIST="experiments/mktd1_loeb_second_list.ML"; PREMISE="experiments/mktd1_loeb_premise.ML"
BASE=$(ls -t ../build/heap/mktd1.*.state | head -1)
N=$(ls $D | sed -n 's/^piece\.\([0-9]*\)\.state$/\1/p' | sort -n | tail -1)
run() { poly -q -H 4000 --minheap 4000 --maxheap ${H:-11500} --eval "val () = PolyML.SaveState.loadState \"$1\";" --eval "val () = ($2; OS.Process.exit OS.Process.success) handle e => (print (\"failed: \" ^ exnMessage e ^ \"\\n\"); OS.Process.exit OS.Process.failure);" </dev/null | grep --line-buffered -aE '^#|rror|failed'; }
if [ -z "$N" ]; then N=-1; run $BASE "use \"$LIST\"; PolyML.shareCommonData PolyML.rootFunction; use \"experiments/save_child_quickly.ML\"; PolyML.SaveState.saveChild (\"$D/tmp\", 1)"
elif [ "$WHAT" = assemble ]; then run $D/piece.$N.state "use \"$PREMISE\""; exit 0
else run $D/piece.$N.state "ignore (ClosureListExperiment.advance $WHAT); use \"experiments/save_child_quickly.ML\"; PolyML.SaveState.saveChild (\"$D/tmp\", 1)"; fi
[ -s $D/tmp ] || { echo "no new state"; exit 1; }
mv $D/tmp $D/piece.$((N+1)).state; rm -f $D/piece.$N.state; echo "saved piece $((N+1)) $(du -h $D/piece.$((N+1)).state | cut -f1)"
