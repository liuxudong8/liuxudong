default(parisize, 128M);
E = ellinit([0,-1,1,-10,-20]);
f = "/tmp/ms11a1_anchor_out.txt";
write(f, "PARI ", PARIversion, "  ellms-availability test");
iferr(
  write(f, "M(0)   = ", ellms(E, 0));
  write(f, "M(1/2) = ", ellms(E, 1/2));
  write(f, "M(1/3) = ", ellms(E, 1/3));
  write(f, "M(1/4) = ", ellms(E, 1/4));
  write(f, "M(1/5) = ", ellms(E, 1/5));
  write(f, "M(1/6) = ", ellms(E, 1/6));
  write(f, "M(1/7) = ", ellms(E, 1/7));
  write(f, "M(1/8) = ", ellms(E, 1/8));
  write(f, "M(1/9) = ", ellms(E, 1/9));
  write(f, "M(1/10)= ", ellms(E, 1/10));
  write(f, "M(1/11)= ", ellms(E, 1/11)),
  err -> write(f, "ellms NOT available: ", err)
);
write(f, "DONE");
quit();
