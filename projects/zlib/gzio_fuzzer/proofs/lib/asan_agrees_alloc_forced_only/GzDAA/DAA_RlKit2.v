(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_RlKit2: deflate_rle's continuation shapes on gzio's ASan image

    Walk side (an [evt] at a site, under [DAA_RlKit.WINVR]): [ERA] the loop-head registers ([rleRA]), [ERB] the
    registers after the head ([rleRB]: the literal and the loop's FLUSH_BLOCK), [ERS] the scan (a2 = lookahead),
    [ERM] the match (a1 = match_length), [ERT] the break ([rleRT]).  Run side (a [realizes], under
    [DAA_RlKit.RINVA]): [RKB], [RKS], [RKM], [RKT], the same sites.  As [DAA_HfLit.EHH] and [DAA_HfKit.HKA]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_RlDefs DAA_RlKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section EK.
Variables (L : dlay) (flush : Z) (rest0 : list byte) (lo sp : Z) (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Local Notation WI := (WINVR L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Definition ERA (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRA L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31) F (wz pc) fc None m (seg_rom asegs)).

Definition ERB (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31) F (wz pc) fc None m (seg_rom asegs)).

Definition ERS (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x11 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 x11 (wz (ds_lookahead Y)) x13 x14 x15 x16 x17 x31) F (wz RA_SCAN) fc None m (seg_rom asegs)).

Definition ERM (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 (wz (ds_match_length Y)) x12 x13 x14 x15 x16 x17 x31) F (wz RA_MATCH) fc None m (seg_rom asegs)).

Definition ERT (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRT L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31) F (wz RA_BRK) fc None m (seg_rom asegs)).

(** the tail's sites (its flush blocks), the break's registers *)
Definition ERU (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRT L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31) F (wz pc) fc None m (seg_rom asegs)).
End EK.

Section RK.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Local Notation RI := (RINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Definition RKB (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j120 : list byte) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv j0 j120 ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKS (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j120 : list byte) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv j0 j120 ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 x31) F (wz RA_SCAN) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKM (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j120 : list byte) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv j0 j120 ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ gp (wz TP_A) x1 x5 x6 x10 (wz (ds_match_length X)) x12 x13 x14 x15 x16 x17 x31) F (wz RA_MATCH) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j120 : list byte) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv j0 j120 ->
    ASTA RT Σc PMc (eq (MS (rleRT L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31) F (wz RA_BRK) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKU (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j120 : list byte) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv j0 j120 ->
    ASTA RT Σc PMc (eq (MS (rleRT L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.
End RK.

(** the post "the continuation at this state", as [DAA_HfTop.KQ] *)
Section KQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Definition KQR (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz asegs c T.

Lemma KQR_close : forall T Σc ms0 c, evt asegs (KQR T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz asegs c T.
Proof.
  intros T Σc ms0 c W Hc. to_cps RT AF W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.
End KQS.
