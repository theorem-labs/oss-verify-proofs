(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlKit2.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlKit2.v from live:BOBGzDAB/DAB_RlKit2.v, source md5                                  *)
(** * GzDAB.DAB_RlKit2: deflate_rle's continuation shapes on gzio's both image (gzio 2b, B rle arm)

    Walk side (an [evt] at a site, under [DAB_RlKit.WINVR]): [ERA] the loop-head registers ([rleRA]), [ERB] the
    registers after the head ([rleRB]: the literal and the loop's FLUSH_BLOCK), [ERS] the scan (a2 = lookahead),
    [ERM] the match (a3 = match_length, a0 = 2), [ERT] / [ERU] the break and the tail's sites ([rleRT]).  Run side (a
    [realizes], under [DAB_RlKit.RINVB]): [RKB], [RKS], [RKM], [RKT], [RKU], the same sites.  As
    [GzDAA.DAA_RlKit2]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section EK.
Context {ALLOC : allocator}.
Variables (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (rest0 : list byte) (lo sp : Z) (gp tp : word)
  (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).

Definition ERA (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRA L sp gp tp x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31) F (wz pc) fc None m (seg_rom bosegs)).

Definition ERB (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRB L sp gp tp x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31) F (wz pc) fc None m (seg_rom bosegs)).

Definition ERS (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRB L sp gp tp x1 x5 x10 x11 (wz (ds_lookahead Y)) x13 x14 x15 x16 x17 x26 x29 x30 x31) F (wz RB_SCAN) fc None m
                    (seg_rom bosegs)).

Definition ERM (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRB L sp gp tp x1 x5 (wz 2) x11 x12 (wz (ds_match_length Y)) x14 x15 x16 x17 x26 x29 x30 x31) F (wz RB_MATCH) fc None m
                    (seg_rom bosegs)).

Definition ERT (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRT L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_TAIL) fc None m (seg_rom bosegs)).

(** the tail's sites (its flush blocks), the break's registers *)
Definition ERU (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRT L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bosegs)).
(** FLUSH_BLOCK(s, 0) of the tail (       ): a0 = &block_start, loaded by the sym_next test *)
Definition ERUD (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (rleRT L sp gp tp x1 x5 x6 x7 (wz (dl_As L + 152)) x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FBD) fc None m
                    (seg_rom bosegs)).
End EK.
Arguments ERA : clear implicits. Arguments ERA {ALLOC}.
Arguments ERB : clear implicits. Arguments ERB {ALLOC}.
Arguments ERS : clear implicits. Arguments ERS {ALLOC}.
Arguments ERM : clear implicits. Arguments ERM {ALLOC}.
Arguments ERT : clear implicits. Arguments ERT {ALLOC}.
Arguments ERU : clear implicits. Arguments ERU {ALLOC}.
Arguments ERUD : clear implicits. Arguments ERUD {ALLOC}.

Section RK.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Local Notation RI := (RINVB RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).

Definition RKB (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ gp (wz TP_A) x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31) F (wz pc) fc None m
                           (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition RKS (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ gp (wz TP_A) x1 x5 x10 x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 x26 x29 x30 x31) F
                           (wz RB_SCAN) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition RKM (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ gp (wz TP_A) x1 x5 (wz 2) x11 x12 (wz (ds_match_length X)) x14 x15 x16 x17 x26 x29 x30 x31) F
                           (wz RB_MATCH) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition RKT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRT L sp_ gp (wz TP_A) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_TAIL) fc
                           None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition RKU (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRT L sp_ gp (wz TP_A) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz pc) fc
                           None m (seg_rom bosegs))) c ->
    realizes bosegs c T.
Definition RKUD (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRT L sp_ gp (wz TP_A) x1 x5 x6 x7 (wz (dl_As L + 152)) x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F
                           (wz RB_FBD) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.
End RK.
Arguments RKB : clear implicits. Arguments RKB {ALLOC}.
Arguments RKS : clear implicits. Arguments RKS {ALLOC}.
Arguments RKM : clear implicits. Arguments RKM {ALLOC}.
Arguments RKT : clear implicits. Arguments RKT {ALLOC}.
Arguments RKU : clear implicits. Arguments RKU {ALLOC}.
Arguments RKUD : clear implicits. Arguments RKUD {ALLOC}.

(** the post "the continuation at this state", as [GzDAA.DAA_RlKit2.KQR] *)
Section KQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Definition KQB (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> realizes bosegs c T.

Lemma KQB_close : forall T Σc ms0 c, evt bosegs (KQB T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> realizes bosegs c T.
Proof.
  intros T Σc ms0 c W Hc. to_cps RT AF W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.
End KQS.
