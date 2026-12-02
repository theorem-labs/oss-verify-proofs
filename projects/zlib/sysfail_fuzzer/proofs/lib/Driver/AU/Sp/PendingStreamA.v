(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
#[local] Abbreviation LIBX m d ps LA LBL HA := (LibRepFullA.librepFullAH HA m d ps LA LBL).

 
Definition srep_ofA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (o : zobj) : Prop :=
  match o with
  | ZO_def z ds => ZdRepA.srep_defA m L HA pv z ds
  | ZO_inf z st => ZiRepA.srep_infA m L HA pv z st
  | _ => False
  end.

 
Definition librepPendA (o : zobj) (pv n : Z) (nb : list (N * (aptrA * Z)))
    (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
  exists (NL LBL0 : list ablk3) (bl0 : list (N * (aptrA * Z))) (HA : Z -> option Z),
    LBL = NL ++ LBL0 /\ lbl_relA nb NL /\ d_blocks d = nb ++ bl0
    /\ LIBX m (sd_blocks d bl0) ps LA LBL0 HA
    /\ lib_payload (Some o) = true /\ Permutation (map fst nb) (obj_blksA (Some o))
    /\ (forall b x, In b (map fst nb) -> In x bl0 -> fst x <> b)
    /\ in_lib_arenaA LA pv 112 /\ 0 < pv < 2^64
    /\ srep_ofA m (bmapA (nb ++ bl0) (NL ++ LBL0)) HA pv o
    /\ (forall a, fp_strmA pv a -> ZtRepA.tfpA (d_t d) LA HA a -> False)
    /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv)
    /\ zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n).

 
Definition lib_fpA (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) (a : Z) : Prop :=
  statics_rngA a \/ ZtRepA.tfpA (d_t d) LA HA a
  \/ (exists j, (j < 16)%nat /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a).

 
Definition PEND_FRAME_A : Prop :=
  forall o pv n nb m m' d ps LA LBL, librepPendA o pv n nb m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librepPendA o pv n nb m' d ps LA LBL.
Definition PEND_VM_A : Prop :=
  forall o pv n nb m d d' ps LA LBL, librepPendA o pv n nb m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPendA o pv n nb m d' ps LA LBL.



Definition PEND_INTRO_A : Prop :=
  forall m m' (d d' : DS) ps LA LBL HA (o : zobj) pv n (nb : list (N * (aptrA * Z))) (NL : list ablk3),
    LIBX m d ps LA LBL HA ->
    keepsA m m' (lib_fpA d ps LA LBL HA) ->
    lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    in_lib_arenaA LA pv 112 -> 0 < pv < 2^64 ->
    srep_ofA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
    (forall a, fp_strmA pv a -> ZtRepA.tfpA (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->
    zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n) ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = nb ++ d_blocks d ->
    librepPendA o pv n nb m' d' ps LA (NL ++ LBL).

 
Definition FILE_PEND_A : Prop :=
  forall m (dc : DS) ps LA LBL0 HA (slot : nat) (e' : handle zobj) pv (nb : list (N * (aptrA * Z))) NL o,
    LIBX m dc ps LA LBL0 HA -> (slot < 16)%nat -> nth slot (d_h dc) h_empty = h_empty -> lbl_relA nb NL ->
    (forall b x, In b (map fst nb) -> In x (d_blocks dc) -> fst x <> b) -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    h_p e' = Some o -> h_kind e' = kind_ofA (Some o) -> lib_payload (Some o) = true ->
    in_lib_arenaA LA pv 112 -> 0 < pv < 2^64 ->
    srep_ofA m (bmapA (nb ++ d_blocks dc) (NL ++ LBL0)) HA pv o ->
    (forall a, fp_strmA pv a -> ZtRepA.tfpA (d_t dc) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> j <> slot -> h_p (nth j (d_h dc) h_empty) <> None -> nth j ps 0 <> pv) ->
    zt_slot_okA (d_t dc) e' ->
    LIBX m (sd_blocks (sd_h dc (set_nth slot (d_h dc) e')) (nb ++ d_blocks dc)) (set_nth slot ps pv) LA (NL ++ LBL0) HA.

Lemma librepAx_keepA : forall m m' d ps LA LBL HA,
  LIBX m d ps LA LBL HA -> keepsA m m' (lib_fpA d ps LA LBL HA) -> LIBX m' d ps LA LBL HA.
Proof.
  intros m m' d ps LA LBL HA ((SC & FA) & (TR & SL) & TAIL) K.
  pose proof LibRepFullA.rep_lawsA_full as (SDF & SIF & _ & _ & TRF & _ & _ & _ & _ & _ & GDF & GIF & GRF & GDM & GIM & GRM & _).
  split; [| split; [split|exact TAIL]].
  - assert (keep : forall X cs, rw_cells psegsAUS m X cs ->
       (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) -> rw_cells psegsAUS m' X cs).
    { intros X cs RW IN. eapply LibRepAP.rw_cells_keepA; [exact RW|].
      intros a HA0 HA1. apply (proj1 (K a HA0 (or_introl (IN a HA1)))). }
    destruct SC as ((armed & ARM & R1) & (w1 & R2) & (w2 & R3) & (w3 & R4) & (w4 & R5)).
    split; [split; [exists armed; split; [exact ARM|]|split; [exists w1|split; [exists w2|split; [exists w3|exists w4]]]]|];
      (apply keep; [assumption|]); intros a Hx;
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; unfold statics_rngA; lia.
  - eapply TRF; [exact TR|]. intros a Ha HT. exact (K a Ha (or_intror (or_introl HT))).
  - intros j Hj. eapply LibRepAP.slot_repA_frame; try eassumption; [exact (SL j Hj)|].
    intros a Ha Hslot. apply (K a Ha). right; right; exists j; auto.
Qed.

 
Lemma srep_of_frameP : forall m m' L HA pv o, srep_ofA m L HA pv o ->
  keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (obj_blksA (Some o)) a)) ->
  srep_ofA m' L HA pv o.
Proof.
  intros m m' L HA pv o SR K. pose proof LibRepFullA.rep_lawsA_full as (SDF & SIF & _).
  destruct o as [bs|bs|z ds|z st|g|f]; cbn in SR |- *; try contradiction.
  - exact (SDF m m' L HA pv z ds SR K).
  - exact (SIF m m' L HA pv z st SR K).
Qed.

Theorem PEND_INTRO_A_ok : PEND_INTRO_A.
Proof.
  unfold PEND_INTRO_A.
  intros m m' d d' ps LA LBL HA o pv n nb NL LX KP LRn FRS LP PM IA PV SR TA SA ZO EH ET EB.
  unfold librepPendA.
  exists NL, LBL, (d_blocks d), HA.
  split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
  split.
  { assert (LX' : LIBX m' d ps LA LBL HA).
    { exact (librepAx_keepA m m' d ps LA LBL HA LX KP). }
    eapply (LibRepAP.lrx_vmA _ _ _ _ _ _ _ m' d);
      [exact LX'| cbn; exact EH| cbn; exact ET| reflexivity]. }
  split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PV|].
  split; [exact SR|].
  split; [rewrite ET; exact TA|].
  split; [rewrite EH; exact SA|].
  rewrite ET. exact ZO.
Qed.

Theorem FILE_PEND_A_ok : FILE_PEND_A.
Proof.
  unfold FILE_PEND_A.
  intros m dc ps LA LBL0 HA slot e' pv nb NL o LX SL E0 LRn FRS PM HPo HK LP IA PV SR TA SA ZO.
  apply (LibRepAP.LU_REPLACE_A_ok _ _ _ _ _ _ _ LibRepFullA.rep_lawsA_full m m dc ps LA LBL0 HA
           slot e' pv nb NL LX SL LRn FRS).
  - rewrite E0. cbn [h_p obj_blksA]. rewrite app_nil_r. rewrite HPo. exact PM.
  - intros a _ _. split; [reflexivity| intros W; exact W].
  - unfold slot_repA. rewrite HPo. split; [exact HK|]. split; [cbn; exact PV|].
    destruct o as [bs|bs|z ds|z st|g|f]; cbn in SR |- *; try contradiction.
    + split; [exact IA| exact SR].
    + split; [exact IA| exact SR].
  - intros _. exact TA.
  - intros _ j Hj NE HN. exact (SA j Hj NE HN).
  - exact ZO.
  - unfold bytes_tfp_newA. rewrite HPo. destruct o as [bs|bs|z ds|z st|g|f]; cbn in SR |- *; try contradiction; exact I.
Qed.

Theorem PEND_FRAME_A_ok : PEND_FRAME_A.
Proof.
  unfold PEND_FRAME_A.
  intros o pv n nb m m' d ps LA LBL PD KF ABO.
  destruct PD as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PV & SR & TA & SA & ZO).
  pose proof LibRepFullA.rep_lawsA_full as (SDF & SIF & _ & _ & TRF & TFP & _ & _ & _ & _ & GDF & GIF & GRF & GDM & GIM & GRM & _).
  assert (INL : forall a, in_ablk3 LBL0 a -> in_ablk3 (NL ++ LBL0) a).
  { intros a (b & Hb & Hr). exists b. split; [apply in_or_app; right; exact Hb| exact Hr]. }
  unfold librepPendA.
  exists NL, LBL0, bl0, HA.
  split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
  split.
  { eapply (LibRepAP.lrx_frame_genA _ _ _ _ SDF SIF TRF TFP _ _ _ GDF GIF GRF GDM GIM GRM
              (fun a => A_DSLC_LO <= a < A_DSLC_HI));
      [exact LibRepAP.statics_rngA_dslc
      | exact LibRepAP.ihdr_rangeA_dslc| exact LX|].
    intros a Ha HAa. apply (KF a Ha).
    destruct HAa as [X|[X|[X|(a' & [X|X] & ->)]]].
    - left. exact (INL a X).
    - right; left. exact X.
    - right; right; left. exact X.
    - right; right; right. exists a'. split; [left; exact (INL a' X)| reflexivity].
    - right; right; right. exists a'. split; [right; exact X| reflexivity]. }
  split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PV|].
  split.
  { apply (srep_of_frameP m m' _ HA pv o SR). intros a Ha HAa. apply (KF a Ha).
    destruct HAa as [[X|X]|(a' & [X|X] & ->)].
    - right; left. eapply LibRepAP.in_lib_arenaA_strm; [exact IA| exact X].
    - left. eapply LibRepAP.fp_blksA_in. exact X.
    - right; right; right. exists a'. split; [| reflexivity]. right.
      eapply LibRepAP.in_lib_arenaA_strm; [exact IA| exact X].
    - right; right; right. exists a'. split; [| reflexivity]. left.
      eapply LibRepAP.fp_blksA_in. exact X. }
  split; [exact TA|]. split; [exact SA| exact ZO].
Qed.

Theorem PEND_VM_A_ok : PEND_VM_A.
Proof.
  unfold PEND_VM_A.
  intros o pv n nb m d d' ps LA LBL PD EH ET EB EA.
  destruct PD as (NL & LBL0 & bl0 & HA & -> & LRn & EBd & LX & LP & PM & FRS & IA & PV & SR & TA & SA & ZO).
  unfold librepPendA.
  exists NL, LBL0, bl0, HA.
  split; [reflexivity|]. split; [exact LRn|]. split; [rewrite EB; exact EBd|].
  split.
  { eapply (LibRepAP.lrx_vmA _ _ _ _ _ _ _ m (sd_blocks d bl0));
      [exact LX| cbn; exact EH| cbn; exact ET| reflexivity]. }
  split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PV|].
  split; [exact SR|].
  split; [rewrite ET; exact TA|]. split; [rewrite EH; exact SA| rewrite ET; exact ZO].
Qed.
