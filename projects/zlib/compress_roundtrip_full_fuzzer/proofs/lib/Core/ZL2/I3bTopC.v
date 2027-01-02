(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3bTopC — the I3b and Z1 tops with link 1 r3 plugged in (pc-inflate,           ;           s2). NEW.

                  's I3bL1/RtTop.rt_dist_stmt3 (package l1-r1) proves ZL2/I3bTop31.RT_DIST_STMT3 (I3bTop31.v
    e6c5d450) by exact. Every top of the window that took RT_DIST_STMT3 as a premise takes it here by name, so the
    window's consumers see no link-1 premise. The source tops keep their text (the generated Z1f twins pin their
    sources' md5s); this file is the one that re-exports link 1.
    - [i3b_top31c] / [i3b_top31c_raw]: ZL2/I3bTop31's tops (gzip-only HStart);
    - [i3b_topz31c] / [i3b_topz31c_raw]: ZL2/Z1fTop31a's tops (HStartF, every format at a nonzero window);
    - [i3b_w0c] / [z1_w0c]: ZL2/Z1fW0d's tops (windowBits 0, 16 and 32, I4c). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3bTop31 Core.ZL2.Z1fTop31a
  Core.ZL2.Z1fW0d.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtTop.

Definition i3b_top31c := I3bTop31.i3b_top31 RtTop.rt_dist_stmt3.
Definition i3b_top31c_raw := I3bTop31.i3b_top31_raw RtTop.rt_dist_stmt3.
Definition i3b_topz31c := Z1fTop31a.i3b_topz31 RtTop.rt_dist_stmt3.
Definition i3b_topz31c_raw := Z1fTop31a.i3b_topz31_raw RtTop.rt_dist_stmt3.
Definition i3b_w0c := Z1fW0d.i3b_w0 RtTop.rt_dist_stmt3.
Definition z1_w0c := Z1fW0d.z1_w0 RtTop.rt_dist_stmt3.
