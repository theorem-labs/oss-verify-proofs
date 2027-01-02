(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.CstaticNeA —                   (          s3 /        s1a: errno option (ii'), FINAL; mmap-port        s2,
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      g-residue        s1).  NEW.
    The client statics the ASan runtime keeps, at the RTBA / RTCA instance (the runtime parameter rt_cstatic of
    ZL2W/RtEnvAX's envAX): W5A/A/RT_iface's client_static MINUS libc's errno cell (ERRNO_A = TP_A - 164 =         ,
    4 bytes).  errno is written by the callees (read / open / close set it), so the runtime does not promise to keep it;
    with it out of rt_cstatic no K spec carries an errno predicate (r-cf6), and every static range the driver hands
    to the harness is shown errno-free (W5D/DrvTRunA4.drv_st_27_ne: all are outside drv_cell, which holds the cell).
    - [client_static_ne]: the instance;
    - [KCS_ne]: the AX tops' GKCS / KCS premise (rt_cstatic a -> client_static a) at it, its first projection;
    - [ERRNS_ne]: mmap-port's ERRNS (rt_cstatic a -> not the errno cell), its second;
    - [ne_of_not_drv]: a client static that is no driver cell is in it (drv_cell's first disjunct IS the cell). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
Local Open Scope Z_scope.

Definition errno_cell (a : Z) : Prop := ERRNO_A <= a < ERRNO_A + 4.

Definition client_static_ne (a : Z) : Prop := client_static a /\ ~ errno_cell a.

Lemma KCS_ne : forall a, client_static_ne a -> client_static a.
Proof. intros a H. exact (proj1 H). Qed.

Lemma ERRNS_ne : forall a, client_static_ne a -> ~ errno_cell a.
Proof. intros a H. exact (proj2 H). Qed.

Lemma ne_of_not_drv : forall a, client_static a -> ~ drv_cell a -> client_static_ne a.
Proof. intros a H D. split; [exact H|]. intros E. apply D. left. exact E. Qed.

Lemma errno_cell_addr : forall a, errno_cell a <-> 6268076 <= a < 6268080.
Proof. intros a. unfold errno_cell, ERRNO_A, TP_A. lia. Qed.
