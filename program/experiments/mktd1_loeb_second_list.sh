# GitHub #111. One piece of work: bash program/experiments/mktd1_loeb_second_list.sh SECONDS, until "left 0"; then with the word prepare, then assemble.
# First: bash tools/heap_debug.sh save. All of it takes about three hours and 13 GB of memory; one theorem alone takes 20 minutes.
# [WHY] Each piece is a child of the piece before, so all pieces stay: a state that repeats them needs twice their size in memory while it is saved.
cd "$(dirname "$0")/.."; D=../build/heap/second; mkdir -p $D; WHAT=$1
LIST="experiments/mktd1_loeb_second_list.ML"; PREMISE="experiments/mktd1_loeb_premise.ML"
BASE=$(ls -t ../build/heap/mktd1.*.state | head -1)
N=$(ls $D | sed -n 's/^piece\.\([0-9]*\)\.state$/\1/p' | sort -n | tail -1)
# the limit counts without the loaded states
SIZE=$(du -cm $D/piece.*.state 2>/dev/null | tail -1 | cut -f1); LIMIT=$((12000 - ${SIZE:-0})); [ $LIMIT -lt 5000 ] && LIMIT=5000
run() { poly -q -H 3000 --maxheap ${H:-$LIMIT} --eval "val () = PolyML.SaveState.loadState \"$1\";" --eval "val () = ($2; OS.Process.exit OS.Process.success) handle e => (print (\"failed: \" ^ exnMessage e ^ \"\\n\"); OS.Process.exit OS.Process.failure);" </dev/null | grep --line-buffered -aE '^#|rror|failed'; }
save="PolyML.fullGC (); use \"experiments/save_child_quickly.ML\"; PolyML.SaveState.saveChild (\"$D/tmp\", $((${N:--1} + 2)))"
if [ -z "$N" ]; then N=-1; run $BASE "use \"$LIST\"; PolyML.shareCommonData PolyML.rootFunction; $save"
elif [ "$WHAT" = prepare ]; then run $D/piece.$N.state "use \"$PREMISE\"; $save"
elif [ "$WHAT" = assemble ]; then run $D/piece.$N.state "ignore (LoebPremiseExperiment.assemble ())"; exit 0
else run $D/piece.$N.state "ignore (ClosureListExperiment.advance $WHAT); $save"; fi
[ -s $D/tmp ] || { echo "no new state"; exit 1; }
mv $D/tmp $D/piece.$((N+1)).state; echo "saved piece $((N+1)) $(du -h $D/piece.$((N+1)).state | cut -f1)"
