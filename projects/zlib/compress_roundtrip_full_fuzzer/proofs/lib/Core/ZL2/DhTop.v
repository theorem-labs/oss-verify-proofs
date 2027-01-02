(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.DhTop —        DH (RtGlueIface's deflate half), closed, at zlib 1.3.1's and 1.4's RT zops.

    OWNER: mmap-port (          ;           s5: close DH with dh_rt_l0 l0_start). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    DhStart.dh_rt_l0 / DhRt14b.dh14_rt_l0 at g-residue's D3bL0Start.l0_start (level 0's start at every window and
    memory level, D3 (b)), for any inflate half. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface
  Core.ZL2.DhRt Core.ZL2.DhStart Core.ZL2.DhRt14 Core.ZL2.DhRt14b Core.ZL2.D3bL0Start.
Local Open Scope Z_scope.

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

(** DH at zlib 1.3.1's model *)
Theorem dh_rt : DH (zoRT IS ii ic ie iti ito cu).
Proof. exact (dh_rt_l0 IS ii ic ie iti ito cu l0_start). Qed.

(** DH at zlib 1.4's model *)
Theorem dh14_rt : DH (zo14RT IS ii ic ie iti ito cu).
Proof. exact (dh14_rt_l0 IS ii ic ie iti ito cu l0_start). Qed.

End Zo.
