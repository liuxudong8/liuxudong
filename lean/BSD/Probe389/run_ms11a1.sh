#!/bin/sh
cd /tmp
gp -q -f /mnt/c/proj2/BSD/Probe389/ms11a1_anchor.gp
echo "GP_EXIT=$?"
if [ -f /tmp/ms11a1_anchor_out.txt ]; then cat /tmp/ms11a1_anchor_out.txt; else echo NO_OUTFILE; fi
