(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA A_hsiteS A_hsiteSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

Lemma u8DSA_eqA : forall d : DS, A_vop_libA.u8DSA d = A_hsiteS.u8DA d.
Proof. intros d. reflexivity. Qed.

Lemma u32DSA_eqA : forall d : DS,
  A_vop_libA.u32DSA d
  = (fst (A_hsiteS.u8DA d) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))
     + 65536 * (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))))
                + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))))))),
     snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))))))).
Proof.
  intros d. unfold A_vop_libA.u32DSA, A_vop_libA.u16DSA. rewrite !u8DSA_eqA.
  destruct (A_hsiteS.u8DA d) as [a d1]. cbn [fst snd]. rewrite !u8DSA_eqA.
  destruct (A_hsiteS.u8DA d1) as [b d2]. cbn [fst snd]. rewrite !u8DSA_eqA.
  destruct (A_hsiteS.u8DA d2) as [c d3]. cbn [fst snd]. rewrite !u8DSA_eqA.
  destruct (A_hsiteS.u8DA d3) as [e d4]. cbn [fst snd]. reflexivity.
Qed.

Lemma set_pc_pcA0 : forall (v : vmc) x, mv_pc (set_pc v x) = x.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_feA0 : forall (v : vmc) x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_set_pcA0 : forall (v : vmc) x y, set_pc (set_pc v x) y = set_pc v y.
Proof. intros v x y. destruct v; reflexivity. Qed.

Lemma dkeepA_transA : forall d1 d2 d3 : DS,
  A_hsiteSA.dkeepA d1 d2 -> A_hsiteSA.dkeepA d2 d3 -> A_hsiteSA.dkeepA d1 d3.
Proof. unfold A_hsiteSA.dkeepA. intros d1 d2 d3 H1 H2. intuition congruence. Qed.

Section U32SimA.
  Variable hp : option zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

   
  Lemma u8_stepA : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (A_hsiteS.u8DA d) = fst (U_u32.obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))
    /\ REL (snd (A_hsiteS.u8DA d)) (set_pc c (snd (U_u32.obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
    /\ vm_wf (snd (A_hsiteS.u8DA d)) /\ A_hsiteSA.dkeepA d (snd (A_hsiteS.u8DA d)).
  Proof using Type.
    intros d c R WF.
    destruct (A_hsiteSA.u8_simA hp PAY CFG d c R WF) as (V1 & R1 & W1 & K1).
    change (fst (A_hsiteS.u8DA d) = U_u8.u8_val c (to_bytes (d_prog d))) in V1.
    rewrite (U_u32.u8_val_obyte c (to_bytes (d_prog d))) in V1.
    change (REL (snd (A_hsiteS.u8DA d)) (set_pc c (U_u8.u8_pc c))) in R1.
    rewrite (U_u32.u8_pc_obyte c (to_bytes (d_prog d))) in R1.
    split; [exact V1|]. split; [exact R1|]. split; [exact W1| exact K1].
  Qed.

  Lemma u32_simA : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (A_vop_libA.u32DSA d) = U_u32.u32_val c (to_bytes (d_prog d))
    /\ REL (snd (A_vop_libA.u32DSA d)) (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (A_vop_libA.u32DSA d)) /\ A_hsiteSA.dkeepA d (snd (A_vop_libA.u32DSA d)).
  Proof using Type.
    intros d c R WF. rewrite u32DSA_eqA. unfold U_u32.u32_val, U_u32.u32_pc, U_u32.u32_fun.
    set (P := to_bytes (d_prog d)).
    destruct (u8_stepA d c R WF) as (V1 & R1 & W1 & K1).
    set (d1 := snd (A_hsiteS.u8DA d)) in *.
    assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as [X _]; exact X).
    destruct (u8_stepA d1 _ R1 W1) as (V2 & R2 & W2 & K2).
    rewrite set_pc_feA0, set_pc_pcA0, P1 in V2, R2. rewrite set_pc_set_pcA0 in R2.
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    assert (P2 : d_prog d2 = d_prog d) by (destruct K2 as [X _]; congruence).
    destruct (u8_stepA d2 _ R2 W2) as (V3 & R3 & W3 & K3).
    rewrite set_pc_feA0, set_pc_pcA0, P2 in V3, R3. rewrite set_pc_set_pcA0 in R3.
    set (d3 := snd (A_hsiteS.u8DA d2)) in *.
    assert (P3 : d_prog d3 = d_prog d) by (destruct K3 as [X _]; congruence).
    destruct (u8_stepA d3 _ R3 W3) as (V4 & R4 & W4 & K4).
    rewrite set_pc_feA0, set_pc_pcA0, P3 in V4, R4. rewrite set_pc_set_pcA0 in R4.
    fold P in V1, R1, V2, R2, V3, R3, V4, R4.
    destruct (U_u32.obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]; cbn [fst snd] in *.
    destruct (U_u32.obyte (mv_frame_end c) P pc1) as [b pc2]; cbn [fst snd] in *.
    destruct (U_u32.obyte (mv_frame_end c) P pc2) as [e pc3]; cbn [fst snd] in *.
    destruct (U_u32.obyte (mv_frame_end c) P pc3) as [g pc4]; cbn [fst snd] in *.
    split; [rewrite V1, V2, V3, V4; lia|].
    split; [exact R4|]. split; [exact W4|].
    eapply dkeepA_transA; [exact K1| eapply dkeepA_transA; [exact K2| eapply dkeepA_transA; [exact K3| exact K4]]].
  Qed.
End U32SimA.
