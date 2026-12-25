#!/bin/sh
cd /mnt/c/proj2/BSD/Probe389
printf 'an = [\n(1/2) + (0)*sqrt(3)/2*I, (2/2) + (1)*sqrt(3)/2*I\n];\nprint(#an);\n' > _t_lf.gp
printf 'an = [\r\n(1/2) + (0)*sqrt(3)/2*I, (2/2) + (1)*sqrt(3)/2*I\r\n];\r\nprint(#an);\r\n' > _t_crlf.gp
echo "--- LF ---"
gp -q -f _t_lf.gp 2>&1
echo "--- CRLF ---"
gp -q -f _t_crlf.gp 2>&1
