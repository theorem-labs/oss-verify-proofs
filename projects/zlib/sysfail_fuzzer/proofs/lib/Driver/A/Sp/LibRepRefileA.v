(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzInHeapSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsSlotOpenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SrepMonoA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Notation INB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3.
#[local] Notation ARENA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA.
#[local] Notation AHEAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP.
#[local] Notation AIface := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

Lemma in_firstn_inR {A} (n : nat) (l : list A) x : In x (firstn n l) -> In x l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

Lemma lib_arenaA_subR : forall (LA : list ablk3) b, In b (ARENA LA) -> In b LA.
Proof. intros LA b H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA in H. exact (in_firstn_inR _ _ _ H). Qed.

Lemma keepsA_monoR : forall m m' (P Q : Z -> Prop), keepsA m m' P -> (forall a, Q a -> P a) -> keepsA m m' Q.
Proof. intros m m' P Q K PQ a Ha0 Ha. exact (K a Ha0 (PQ a Ha)). Qed.

Section HeapA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Lemma aheap_arena_apartR : forall (AI : AIface) L RNG st (LB LA LBL : list ablk3) FK m (b1 b2 : ablk3) x,
  AHEAP AI L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ LA ++ LBL) ++ FK) m ->
  In b1 LA -> In b2 LA ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b1 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b1 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b1 ->
  ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b2 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b2 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b2).
Proof.
  intros AI L RNG st LB LA LBL FK m b1 b2 x HP H1 H2 NE R1 R2.
  assert (I1 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock b1)
                  (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ LA ++ LBL) ++ FK))
    by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact H1).
  assert (I2 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock b2)
                  (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ LA ++ LBL) ++ FK))
    by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact H2).
  assert (NB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock b1 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock b2).
  { intros E. apply NE. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr) in E.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock in E. cbn in E.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr. exact E. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG st _ m _ _ HP I1 I2 NB) as D.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock in D. cbn in D.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size in *.
  lia.
Qed.

 
Lemma strm_apartR : forall (AI : AIface) L RNG st (LB LA LBL : list ablk3) FK m pvi pvj n x,
  AHEAP AI L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ LA ++ LBL) ++ FK) m ->
  in_lib_arenaA LA pvi 112 -> in_lib_arenaA LA pvj n -> pvj <> pvi -> pvj <= x < pvj + n -> ~ fp_strmA pvi x.
Proof.
  intros AI L RNG st LB LA LBL FK m pvi pvj n x HP (bi & Hbi & Ei & Ri) (bj & Hbj & Ej & Rj) NE Rx Hs.
  unfold fp_strmA in Hs.
  apply (aheap_arena_apartR AI L RNG st LB LA LBL FK m bj bi x HP).
  - apply lib_arenaA_subR. apply pay_arenaA_sub. exact Hbj.
  - apply lib_arenaA_subR. apply pay_arenaA_sub. exact Hbi.
  - intros E. apply NE. lia.
  - lia.
  - lia.
Qed.


End HeapA.

 
Lemma firstn_sub_appR {A} (pre l : list A) (k : nat) x : (k <= length l)%nat ->
  In x (firstn (length l - k) l) -> In x (firstn (length (pre ++ l) - k) (pre ++ l)).
Proof.
  intros Hk H. rewrite length_app, firstn_app. rewrite firstn_all2 by lia. apply in_or_app. right.
  replace (length pre + length l - k - length pre)%nat with (length l - k)%nat by lia. exact H.
Qed.
Lemma pay_arenaA_appR : forall (pre LA : list ablk3) b, (4 <= length LA)%nat ->
  In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA LA) -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA (pre ++ LA)).
Proof. intros pre LA b HL H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA in *. exact (firstn_sub_appR pre LA 4 b HL H). Qed.
Lemma lib_arenaA_appR : forall (pre LA : list ablk3) b, (3 <= length LA)%nat -> In b (ARENA LA) -> In b (ARENA (pre ++ LA)).
Proof. intros pre LA b HL H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA in *. exact (firstn_sub_appR pre LA 3 b HL H). Qed.
Lemma in_lib_arenaA_appR : forall (pre LA : list ablk3) pv n, (4 <= length LA)%nat -> in_lib_arenaA LA pv n -> in_lib_arenaA (pre ++ LA) pv n.
Proof. intros pre LA pv n HL (b & Hb & E & R). exists b. split; [exact (pay_arenaA_appR pre LA b HL Hb)| exact (conj E R)]. Qed.

Section RefileA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Hypothesis SDF : SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : SREP_INF_FRAME_A srep_infA.
  Hypothesis SDM : SREP_DEF_MAP_A srep_defA.
  Hypothesis SIM : SREP_INF_MAP_A srep_infA.
  Hypothesis TRF : TREP_FRAME_A trepA tfpA.
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis TRA : TREP_ARENA_A trepA tfpA.
  Hypothesis TRC : TREP_CELLS_A trepA.
  Hypothesis TRB : TREP_BEGIN_A trepA.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Hypothesis GZDF : GZ_DEFREP_FRAME_A gz_defrepA.
  Hypothesis GZIF : GZ_INFREP_FRAME_A gz_infrepA.
  Hypothesis GZRF : GZ_RHINV_FRAME_A gz_rhinvA.
  Hypothesis GZDM : GZ_DEFREP_MAP_A gz_defrepA.
  Hypothesis GZIM : GZ_INFREP_MAP_A gz_infrepA.
  Hypothesis GZRM : GZ_RHINV_MAP_A gz_rhinvA.
  Hypothesis TRT : TREP_T_A trepA.
  Hypothesis TFT : TFP_T_A tfpA.
  #[local] Notation LX := (librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Notation SR := (slot_repA srep_defA srep_infA gz_defrepA gz_infrepA gz_rhinvA).

  Lemma slot_repR_frame : forall m m' L HA LA pv e, SR m L HA LA pv e -> keepsA m m' (slot_fpA L pv e) -> SR m' L HA LA pv e.
  Proof. intros m m' L HA LA pv e H K. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.slot_repA_frame; eassumption. Qed.
  Lemma slot_repR_map : forall m L L' HA LA pv e, SR m L HA LA pv e ->
    (forall b, In b (obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e)) -> L' b = L b) -> SR m L' HA LA pv e.
  Proof. intros m L L' HA LA pv e H K. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.slot_repA_map; eassumption. Qed.

  

  Lemma lu_refile_strmR : forall (AI : AIface) L0 RNG0 S0 LB0 FK0
      m m' d d' ps LA LBL LBL' HA i e' (OB : list N) (X : Z -> Prop) (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      LX m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      obj_blksA (h_p (nth i (d_h d) h_empty)) = OB ->
      d_h d' = set_nth i (d_h d) e' ->
      trepA m' (d_t d') LA HA ->
      (forall a, tfpA (d_t d') LA HA a -> tfpA (d_t d) LA HA a) ->
      (forall a, X a -> tfpA (d_t d) LA HA a) ->
      incl F OB ->
      d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL -> lbl_relA nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
      AHEAP AI L0 RNG0 S0 (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB0 ++ LA ++ LBL) ++ FK0) m ->
      keepsA m m' (fun a => with_shadowA (fun x => INB (lremsA OB (d_blocks d) LBL) x
                                                    \/ (INB (ARENA LA) x /\ ~ fp_strmA (nth i ps 0) x /\ ~ X x)) a
                            \/ (statics_rngA a \/ ihdr_rangeA a)) ->
      SR m' (bmapA (d_blocks d') LBL') HA LA (nth i ps 0) e' ->
      ((exists z ds, h_p e' = Some (ZO_def z ds)) \/ (exists z st, h_p e' = Some (ZO_inf z st))) ->
      LX m' d' ps LA LBL' HA.
  Proof.
    intros AI L0 RNG0 S0 LB0 FK0 m m' d d' ps LA LBL LBL' HA i e' OB X F nb NL
           (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)
           Hi HS EO Eh TRm TF XT HF Eb EL Hnb ND ND' PM' ZI' HP AG SR' HS'.
    assert (NDs : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (Oi : h_p (nth i (d_h d) h_empty) <> None) by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)))
      by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; intros (fd & E'); discriminate E').
    assert (IAi : in_lib_arenaA LA (nth i ps 0) 112).
    { destruct (SL i Hi) as (_ & _ & R). destruct HS as [(z1 & ds1 & E1)|(z1 & st1 & E1)]; rewrite E1 in R; exact (proj1 R). }
    assert (APS : forall j n x, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None ->
                  in_lib_arenaA LA (nth j ps 0) n -> nth j ps 0 <= x < nth j ps 0 + n -> ~ fp_strmA (nth i ps 0) x).
    { intros j n x Hj NE Oj IAj Rx.
      apply (strm_apartR AI L0 RNG0 S0 LB0 LA LBL FK0 m (nth i ps 0) (nth j ps 0) n x HP IAi IAj); [| exact Rx].
      exact (DW j i Hj Hi NE Oj Oi ltac:(intros (_ & F2); exact (NFi F2))). }
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) -> ~ In b OB).
    { intros j b Hj NE Hb Hbi. rewrite <- EO in Hbi. exact (slots_disjointA (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (KEEPJ : forall j b k, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL b = Some k -> In k (lremsA OB (d_blocks d) LBL)).
    { intros j b k Hj NE Hb Ek. eapply bmapA_In.
      rewrite (bmapA_rems OB (d_blocks d) LBL b ND (OWN j b Hj NE Hb) LB). exact Ek. }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                   bmapA (nb ++ bremsA F (d_blocks d)) (NL ++ lremsA F (d_blocks d) LBL) b = bmapA (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Ek' : bmapA (bremsA F (d_blocks d)) (lremsA F (d_blocks d) LBL) b = bmapA (d_blocks d) LBL b)
        by (apply bmapA_rems; [exact ND| exact NF| exact LB]).
      rewrite <- Ek'. apply bmapA_app_new; [exact Hnb|]. intros Hin.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzInHeapSA.bmapA_some_of_inSA (d_blocks d) LBL b LB
                  (slot_ids_inA _ _ j b PM Hb)) as (k & Ek).
      rewrite <- Ek' in Ek. pose proof (bmapA_some_idsA _ _ _ _ Ek) as Hbr.
      rewrite Eb, map_app in ND'. exact (nodup_app_disjA _ _ b ND' Hin Hbr). }
    assert (FRJ : forall j a, (j < 16)%nat -> j <> i -> slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                  with_shadowA (fun x => INB (lremsA OB (d_blocks d) LBL) x
                                         \/ (INB (ARENA LA) x /\ ~ fp_strmA (nth i ps 0) x /\ ~ X x)) a).
    { intros j a Hj NE Hs. destruct (SL j Hj) as (Kj & HPj & Rj). unfold slot_fpA in Hs.
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st|gj|fd]|] eqn:Ej; try contradiction.
      - destruct Rj as (_ & _ & IA). left. right.
        destruct (in_lib_arenaA_bytes _ _ _ a IA Hs) as (b & Hb & Rb).
        split; [exists b; split; [exact Hb| ab3n; lia]|]. split.
        + exact (APS j _ a Hj NE ltac:(rewrite Ej; discriminate) IA Hs).
        + intros Hx. exact (BT j a bs Hj (or_introl Ej) Hs (XT a Hx)).
      - destruct Rj as (_ & _ & IA). left. right.
        destruct (in_lib_arenaA_bytes _ _ _ a IA Hs) as (b & Hb & Rb).
        split; [exists b; split; [exact Hb| ab3n; lia]|]. split.
        + exact (APS j _ a Hj NE ltac:(rewrite Ej; discriminate) IA Hs).
        + intros Hx. exact (BT j a bs Hj (or_intror Ej) Hs (XT a Hx)).
      - destruct Rj as [IA _]. revert Hs. apply with_shadowA_monoA. intros x [Hx|(b & k & Hb & Ek & Rk)].
        + right. destruct (in_lib_arenaA_strm _ _ x IA Hx) as (b & Hb & Rb).
          split; [exists b; split; [exact Hb| ab3n; lia]|]. split.
          * apply (APS j 112 x Hj NE ltac:(rewrite Ej; discriminate) IA). unfold fp_strmA in Hx. lia.
          * intros Hx'. exact (AP j x Hj (or_introl (ex_intro _ z (ex_intro _ ds Ej))) Hx (XT x Hx')).
        + left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek].
      - destruct Rj as [IA _]. revert Hs. apply with_shadowA_monoA. intros x [Hx|(b & k & Hb & Ek & Rk)].
        + right. destruct (in_lib_arenaA_strm _ _ x IA Hx) as (b & Hb & Rb).
          split; [exists b; split; [exact Hb| ab3n; lia]|]. split.
          * apply (APS j 112 x Hj NE ltac:(rewrite Ej; discriminate) IA). unfold fp_strmA in Hx. lia.
          * intros Hx'. exact (AP j x Hj (or_intror (ex_intro _ z (ex_intro _ st Ej))) Hx (XT x Hx')).
        + left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek].
      - revert Hs. apply with_shadowA_monoA. intros x (b & k & Hb & Ek & Rk).
        left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek]. }
    subst LBL'. rewrite Eb in SR'. unfold librepAx. rewrite Eh, Eb. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
      split; [| split; [exact ZI'|]]]]]]]]]].
    - assert (K : forall Y cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m Y cs ->
                    (forall a, Y <= a < Y + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m' Y cs).
      { intros Y cs RW IN. eapply rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply (AG a Ha0). right; left. apply IN. exact Ha1. }
      destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - exact TRm.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. apply (slot_repR_map m' (bmapA (d_blocks d) LBL)).
        * apply (slot_repR_frame m); [apply SL; exact Hj|]. intros a Ha0 Ha. apply (AG a Ha0). left. exact (FRJ j a Hj NE Ha).
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_relA_app; [exact Hnb| apply lbl_relA_rems; exact LB].
    - rewrite Eb, Eh in PM'. exact PM'.
    - intros j a Hj HLj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + exact (AP i a Hi HS Hs Ht).
      + rewrite nth_set_nth_other in HLj by exact NE. exact (AP j a Hj HLj Hs Ht).
    - intros j1 j2 Hj1 Hj2 NE O1 O2 FD.
      destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
      + exfalso. apply NE. reflexivity.
      + rewrite nth_set_nth_other in O2 by exact N2.
        apply (DW i j2 Hj1 Hj2 NE Oi O2). intros (F1 & _). exact (NFi F1).
      + rewrite nth_set_nth_other in O1 by exact N1.
        apply (DW j1 i Hj1 Hj2 NE O1 Oi). intros (_ & F2). exact (NFi F2).
      + rewrite nth_set_nth_other in O1 by exact N1. rewrite nth_set_nth_other in O2 by exact N2.
        rewrite nth_set_nth_other in FD by exact N1. rewrite nth_set_nth_other in FD by exact N2.
        exact (DW j1 j2 Hj1 Hj2 NE O1 O2 FD).
    - intros j a bs Hj HBj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia.
        destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E in HBj; destruct HBj as [E'|E']; discriminate E'.
      + rewrite nth_set_nth_other in HBj by exact NE. exact (BT j a bs Hj HBj Hs Ht).
  Qed.


   
  Lemma trep_moveR : forall m m' (d d' : DS) ps LA LBL HA i,
      LX m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      zt_win (d_t d') = zt_win (d_t d) -> zt_ihdr (d_t d') = zt_ihdr (d_t d) -> zt_heads (d_t d') = zt_heads (d_t d) ->
      zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
      keepsA m m' (fun a => with_shadowA (fun x => INB (ARENA LA) x /\ ~ fp_strmA (nth i ps 0) x) a
                            \/ (statics_rngA a \/ ihdr_rangeA a)) ->
      trepA m' (d_t d') LA HA /\ (forall a, tfpA (d_t d') LA HA a -> tfpA (d_t d) LA HA a).
  Proof.
    intros m m' d d' ps LA LBL HA i (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) Hi HS Ew Ei Ehd Eib AG.
    split; [| intros a; exact (TFT (d_t d) (d_t d') LA HA a Ew Ei Ehd Eib)].
    apply (TRT m' (d_t d) (d_t d') LA HA); [| exact Ew| exact Ei| exact Ehd| exact Eib].
    eapply TRF; [exact TR|]. intros a Ha0 Ha. apply (AG a Ha0).
    destruct (TFP _ _ _ _ _ TR Ha) as [Hh|(b & Hb & Rb)]; [right; right; exact Hh|].
    left; left. split; [exists b; split; [exact Hb| ab3n; lia]|]. intros Hs. exact (AP i a Hi HS Hs Ha).
  Qed.

  #[local] Notation LR := (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  Lemma lr_slot_defR : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEF_lawA LR AI srep_defA.
  Proof.
    intros AI m d ps LA LBL i z ds (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (left; exists z, ds; exact Hz).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|].
    intros m' d' LBL' z' ds' s' e' F nb NL Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' DSK SR' AG APN.
    exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = def_blksA ds) by (rewrite Hz; reflexivity).
    assert (KT : keepsA m m' (fun a => with_shadowA (fun x => INB (ARENA LA) x /\ ~ fp_strmA (nth (N.to_nat i) ps 0) x) a
                                       \/ (statics_rngA a \/ ihdr_rangeA a))).
    { intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x Hx. right. exact Hx. }
    destruct (trep_moveR m m' d d' ps LA LBL HA (N.to_nat i) LX Hi' HSi
                ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) KT)
      as [TRm TF].
    eapply (lu_refile_strmR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ (def_blksA ds) (fun _ => False) F nb NL
              LX Hi' HSi EO Eh TRm TF (fun a H => False_ind _ H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP).
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x [Hx|(Hx1 & Hx2 & _)]; [left; exact Hx| right; exact (conj Hx1 Hx2)].
    - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
    - left. exists z', ds'. reflexivity.
  Qed.

  Lemma lr_slot_infR : forall (AI : AIface) (hfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Z -> Prop),
    (forall t LA HA h a, hfpA t LA HA h a -> tfpA t LA HA a) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_INF_lawA LR AI srep_infA trepA tfpA hfpA.
  Proof.
    intros AI hfpA HFT m d ps LA LBL i z st (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (right; exists z, st; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = inf_blksA st) by (rewrite Hz; reflexivity).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|]. split.
    - intros m' d' LBL' z' st' s' e' F nb NL Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' SR' AG APN.
      exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
      assert (KT : keepsA m m' (fun a => with_shadowA (fun x => INB (ARENA LA) x /\ ~ fp_strmA (nth (N.to_nat i) ps 0) x) a
                                         \/ (statics_rngA a \/ ihdr_rangeA a))).
      { intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
        revert Ha. apply with_shadowA_monoA. intros x Hx. right. exact Hx. }
      destruct (trep_moveR m m' d d' ps LA LBL HA (N.to_nat i) LX Hi' HSi
                  ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) KT)
        as [TRm TF].
      eapply (lu_refile_strmR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ (inf_blksA st) (fun _ => False) F nb NL
                LX Hi' HSi EO Eh TRm TF (fun a H => False_ind _ H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP).
      + intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
        revert Ha. apply with_shadowA_monoA. intros x [Hx|(Hx1 & Hx2 & _)]; [left; exact Hx| right; exact (conj Hx1 Hx2)].
      + unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
      + right. exists z', st'. reflexivity.
    - intros m' d' LBL' z' st' F nb NL HNZ Eh Ea Ew Eib Eih Ehk Hhd TRm TFH HF Eb EL Hnb ND ND' PM' ZI' SR' AG APN.
      exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
      assert (TF : forall a, tfpA (d_t d') LA HA a -> tfpA (d_t d) LA HA a)
        by (intros a Ha; destruct (TFH a Ha) as [Y|Y]; [exact Y| exact (HFT _ _ _ _ _ Y)]).
      eapply (lu_refile_strmR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ (inf_blksA st)
                (fun x => tfpA (d_t d) LA HA x /\ hfpA (d_t d) LA HA (is_head st) x) F nb NL
                LX Hi' HSi EO Eh TRm TF (fun a H => proj1 H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP AG).
      + unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
      + right. exists z', st'. reflexivity.
  Qed.

  Hypothesis SDMP : SREP_DEF_MONO_A srep_defA.
  Hypothesis SIMP : SREP_INF_MONO_A srep_infA.

  Lemma slot_repR_mono : forall m L HA HA' LA pv e, SR m L HA LA pv e -> (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
    SR m L HA' LA pv e.
  Proof.
    intros m L HA HA' LA pv e (K & HP & R) M. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact R.
    - destruct R as [IA S]. split; [exact IA| exact (SDMP m L HA HA' pv z ds S M)].
    - destruct R as [IA S]. split; [exact IA| exact (SIMP m L HA HA' pv z st S M)].
  Qed.
  Lemma slot_repR_arena : forall m L HA LA pre pv e, (4 <= length LA)%nat -> SR m L HA LA pv e -> SR m L HA (pre ++ LA) pv e.
  Proof.
    intros m L HA LA pre pv e HL (K & HP & R). split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact R.
    - destruct R as (N1 & BY & IA). exact (conj N1 (conj BY (in_lib_arenaA_appR pre LA _ _ HL IA))).
    - destruct R as (N1 & BY & IA). exact (conj N1 (conj BY (in_lib_arenaA_appR pre LA _ _ HL IA))).
    - destruct R as [IA S]. exact (conj (in_lib_arenaA_appR pre LA _ _ HL IA) S).
    - destruct R as [IA S]. exact (conj (in_lib_arenaA_appR pre LA _ _ HL IA) S).
  Qed.

  

  Lemma lu_refile_genR : forall (AI : AIface) L0 RNG0 S0 LB0 FK0
      m m' d d' ps (pre LA : list ablk3) LBL LBL' HA HA' i e' (OB : list N) (X FRESH : Z -> Prop) (F : list N)
      (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      LX m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      obj_blksA (h_p (nth i (d_h d) h_empty)) = OB ->
      d_h d' = set_nth i (d_h d) e' ->
      (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
      trepA m' (d_t d') (pre ++ LA) HA' ->
      (forall a, tfpA (d_t d') (pre ++ LA) HA' a -> tfpA (d_t d) LA HA a \/ FRESH a) ->
      (forall a, FRESH a ->
         (exists blk, In blk (ARENA (pre ++ LA)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                      /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
         /\ ~ fp_strmA (nth i ps 0) a) ->
      (forall a, X a -> tfpA (d_t d) LA HA a \/ FRESH a) ->
      incl F OB ->
      d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL -> lbl_relA nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
      AHEAP AI L0 RNG0 S0 (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB0 ++ (pre ++ LA) ++ LBL) ++ FK0) m ->
      keepsA m m' (fun a => with_shadowA (fun x => INB (lremsA OB (d_blocks d) LBL) x
                                                    \/ (INB (ARENA (pre ++ LA)) x /\ ~ fp_strmA (nth i ps 0) x /\ ~ X x)) a
                            \/ (statics_rngA a \/ ihdr_rangeA a)) ->
      SR m' (bmapA (d_blocks d') LBL') HA' (pre ++ LA) (nth i ps 0) e' ->
      ((exists z ds, h_p e' = Some (ZO_def z ds)) \/ (exists z st, h_p e' = Some (ZO_inf z st))) ->
      LX m' d' ps (pre ++ LA) LBL' HA'.
  Proof.
    intros AI L0 RNG0 S0 LB0 FK0 m m' d d' ps pre LA LBL LBL' HA HA' i e' OB X FRESH F nb NL
           (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)
           Hi HS EO Eh MO TRm TFX FR XT HF Eb EL Hnb ND ND' PM' ZI' HP AG SR' HS'.
    assert (NDs : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (Oi : h_p (nth i (d_h d) h_empty) <> None) by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)))
      by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; intros (fd & E'); discriminate E').
    assert (IAi : in_lib_arenaA LA (nth i ps 0) 112).
    { destruct (SL i Hi) as (_ & _ & R). destruct HS as [(z1 & ds1 & E1)|(z1 & st1 & E1)]; rewrite E1 in R; exact (proj1 R). }
    assert (INLA : forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA LA) -> In b (pre ++ LA))
      by (intros b Hb; apply in_or_app; right; apply lib_arenaA_subR; apply pay_arenaA_sub; exact Hb).
    assert (APS : forall j n x, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None ->
                  in_lib_arenaA LA (nth j ps 0) n -> nth j ps 0 <= x < nth j ps 0 + n -> ~ fp_strmA (nth i ps 0) x).
    { intros j n x Hj NE Oj IAj Rx.
      apply (strm_apartR AI L0 RNG0 S0 LB0 (pre ++ LA) LBL FK0 m (nth i ps 0) (nth j ps 0) n x HP
               (in_lib_arenaA_appR pre LA _ _ HL IAi) (in_lib_arenaA_appR pre LA _ _ HL IAj)); [| exact Rx].
      exact (DW j i Hj Hi NE Oj Oi ltac:(intros (_ & F2); exact (NFi F2))). }
    assert (NFR : forall j a B, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None ->
                  In B (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA LA) ->
                  nth j ps 0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr B + 16 ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr B <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr B + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size B ->
                  ~ FRESH a).
    { intros j a B Hj Oj HB EB RB Hf. destruct (FR a Hf) as ((blk & Hblk & Rb & NWb) & _).
      apply (aheap_arena_apartR AI L0 RNG0 S0 LB0 (pre ++ LA) LBL FK0 m B blk a HP (INLA B HB) (lib_arenaA_subR _ _ Hblk)); [| exact RB| exact Rb].
      intros E. apply (NWb (N.of_nat j) ltac:(lia)).
      - rewrite nthN_nth, Nat2N.id. exact Oj.
      - rewrite nthN_nth, Nat2N.id. lia. }
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) -> ~ In b OB).
    { intros j b Hj NE Hb Hbi. rewrite <- EO in Hbi. exact (slots_disjointA (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (KEEPJ : forall j b k, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL b = Some k -> In k (lremsA OB (d_blocks d) LBL)).
    { intros j b k Hj NE Hb Ek. eapply bmapA_In.
      rewrite (bmapA_rems OB (d_blocks d) LBL b ND (OWN j b Hj NE Hb) LB). exact Ek. }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                   bmapA (nb ++ bremsA F (d_blocks d)) (NL ++ lremsA F (d_blocks d) LBL) b = bmapA (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Ek' : bmapA (bremsA F (d_blocks d)) (lremsA F (d_blocks d) LBL) b = bmapA (d_blocks d) LBL b)
        by (apply bmapA_rems; [exact ND| exact NF| exact LB]).
      rewrite <- Ek'. apply bmapA_app_new; [exact Hnb|]. intros Hin.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzInHeapSA.bmapA_some_of_inSA (d_blocks d) LBL b LB
                  (slot_ids_inA _ _ j b PM Hb)) as (k & Ek).
      rewrite <- Ek' in Ek. pose proof (bmapA_some_idsA _ _ _ _ Ek) as Hbr.
      rewrite Eb, map_app in ND'. exact (nodup_app_disjA _ _ b ND' Hin Hbr). }
     
    assert (NXJ : forall j n x, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> in_lib_arenaA LA (nth j ps 0) n ->
                  nth j ps 0 <= x < nth j ps 0 + n -> ~ tfpA (d_t d) LA HA x -> ~ X x /\ ~ FRESH x).
    { intros j n x Hj Oj (B & HB & EB & RB) Rx NT. split.
      - intros Hx. destruct (XT x Hx) as [Ht|Hf]; [exact (NT Ht)|].
        exact (NFR j x B Hj Oj HB EB ltac:(lia) Hf).
      - intros Hf. exact (NFR j x B Hj Oj HB EB ltac:(lia) Hf). }
    assert (FRJ : forall j a, (j < 16)%nat -> j <> i -> slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                  with_shadowA (fun x => INB (lremsA OB (d_blocks d) LBL) x
                                         \/ (INB (ARENA (pre ++ LA)) x /\ ~ fp_strmA (nth i ps 0) x /\ ~ X x)) a).
    { intros j a Hj NE Hs. destruct (SL j Hj) as (Kj & HPj & Rj). unfold slot_fpA in Hs.
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st|gj|fd]|] eqn:Ej; try contradiction.
      - destruct Rj as (_ & _ & IA). left. right.
        destruct (in_lib_arenaA_bytes _ _ _ a IA Hs) as (b & Hb & Rb).
        split; [exists b; split; [exact (lib_arenaA_appR pre LA b ltac:(lia) Hb)| ab3n; lia]|]. split.
        + exact (APS j _ a Hj NE ltac:(rewrite Ej; discriminate) IA Hs).
        + exact (proj1 (NXJ j _ a Hj ltac:(rewrite Ej; discriminate) IA Hs (fun Ht => BT j a bs Hj (or_introl Ej) Hs Ht))).
      - destruct Rj as (_ & _ & IA). left. right.
        destruct (in_lib_arenaA_bytes _ _ _ a IA Hs) as (b & Hb & Rb).
        split; [exists b; split; [exact (lib_arenaA_appR pre LA b ltac:(lia) Hb)| ab3n; lia]|]. split.
        + exact (APS j _ a Hj NE ltac:(rewrite Ej; discriminate) IA Hs).
        + exact (proj1 (NXJ j _ a Hj ltac:(rewrite Ej; discriminate) IA Hs (fun Ht => BT j a bs Hj (or_intror Ej) Hs Ht))).
      - destruct Rj as [IA _]. revert Hs. apply with_shadowA_monoA. intros x [Hx|(b & k & Hb & Ek & Rk)].
        + right. destruct (in_lib_arenaA_strm _ _ x IA Hx) as (b & Hb & Rb). unfold fp_strmA in Hx.
          split; [exists b; split; [exact (lib_arenaA_appR pre LA b ltac:(lia) Hb)| ab3n; lia]|]. split.
          * exact (APS j 112 x Hj NE ltac:(rewrite Ej; discriminate) IA Hx).
          * exact (proj1 (NXJ j 112 x Hj ltac:(rewrite Ej; discriminate) IA Hx
                            (fun Ht => AP j x Hj (or_introl (ex_intro _ z (ex_intro _ ds Ej))) Hx Ht))).
        + left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek].
      - destruct Rj as [IA _]. revert Hs. apply with_shadowA_monoA. intros x [Hx|(b & k & Hb & Ek & Rk)].
        + right. destruct (in_lib_arenaA_strm _ _ x IA Hx) as (b & Hb & Rb). unfold fp_strmA in Hx.
          split; [exists b; split; [exact (lib_arenaA_appR pre LA b ltac:(lia) Hb)| ab3n; lia]|]. split.
          * exact (APS j 112 x Hj NE ltac:(rewrite Ej; discriminate) IA Hx).
          * exact (proj1 (NXJ j 112 x Hj ltac:(rewrite Ej; discriminate) IA Hx
                            (fun Ht => AP j x Hj (or_intror (ex_intro _ z (ex_intro _ st Ej))) Hx Ht))).
        + left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek].
      - revert Hs. apply with_shadowA_monoA. intros x (b & k & Hb & Ek & Rk).
        left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek]. }
    subst LBL'. rewrite Eb in SR'. unfold librepAx. rewrite Eh, Eb. rewrite !length_set_nth, length_app.
    split; [| split; [split| split; [| split; [| split; [| split; [lia| split; [exact H16| split; [exact P16|
      split; [| split; [exact ZI'|]]]]]]]]]].
    - assert (K : forall Y cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m Y cs ->
                    (forall a, Y <= a < Y + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m' Y cs).
      { intros Y cs RW IN. eapply rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply (AG a Ha0). right; left. apply IN. exact Ha1. }
      destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - exact TRm.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. apply (slot_repR_arena m' _ HA' LA pre); [exact HL|].
        apply (slot_repR_mono m' _ HA HA'); [| exact MO]. apply (slot_repR_map m' (bmapA (d_blocks d) LBL)).
        * apply (slot_repR_frame m); [apply SL; exact Hj|]. intros a Ha0 Ha. apply (AG a Ha0). left. exact (FRJ j a Hj NE Ha).
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_relA_app; [exact Hnb| apply lbl_relA_rems; exact LB].
    - rewrite Eb, Eh in PM'. exact PM'.
    - intros j a Hj HLj Hs Ht. destruct (TFX a Ht) as [Ht0|Hf].
      + destruct (Nat.eq_dec j i) as [->|NE].
        * exact (AP i a Hi HS Hs Ht0).
        * rewrite nth_set_nth_other in HLj by exact NE. exact (AP j a Hj HLj Hs Ht0).
      + destruct (Nat.eq_dec j i) as [->|NE].
        * exact (proj2 (FR a Hf) Hs).
        * rewrite nth_set_nth_other in HLj by exact NE.
          assert (Oj : h_p (nth j (d_h d) h_empty) <> None) by (destruct HLj as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
          pose proof (SL j Hj) as (_ & _ & R).
          assert (IAj : in_lib_arenaA LA (nth j ps 0) 112)
            by (destruct HLj as [(z0 & ds0 & E0)|(z0 & st0 & E0)]; rewrite E0 in R; exact (proj1 R)).
          unfold fp_strmA in Hs. exact (proj2 (NXJ j 112 a Hj Oj IAj Hs (AP j a Hj HLj Hs)) Hf).
    - intros j1 j2 Hj1 Hj2 NE O1 O2 FD.
      destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
      + exfalso. apply NE. reflexivity.
      + rewrite nth_set_nth_other in O2 by exact N2.
        apply (DW i j2 Hj1 Hj2 NE Oi O2). intros (F1 & _). exact (NFi F1).
      + rewrite nth_set_nth_other in O1 by exact N1.
        apply (DW j1 i Hj1 Hj2 NE O1 Oi). intros (_ & F2). exact (NFi F2).
      + rewrite nth_set_nth_other in O1 by exact N1. rewrite nth_set_nth_other in O2 by exact N2.
        rewrite nth_set_nth_other in FD by exact N1. rewrite nth_set_nth_other in FD by exact N2.
        exact (DW j1 j2 Hj1 Hj2 NE O1 O2 FD).
    - intros j a bs Hj HBj Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia.
        destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E in HBj; destruct HBj as [E'|E']; discriminate E'.
      + rewrite nth_set_nth_other in HBj by exact NE.
        assert (Oj : h_p (nth j (d_h d) h_empty) <> None) by (destruct HBj as [E|E]; rewrite E; discriminate).
        pose proof (SL j Hj) as (_ & _ & R).
        assert (IAj : in_lib_arenaA LA (nth j ps 0) (zlength bs))
          by (destruct HBj as [E0|E0]; rewrite E0 in R; exact (proj2 (proj2 R))).
        destruct (TFX a Ht) as [Ht0|Hf]; [exact (BT j a bs Hj HBj Hs Ht0)|].
        exact (proj2 (NXJ j _ a Hj Oj IAj Hs (BT j a bs Hj HBj Hs)) Hf).
  Qed.


  Lemma lr_slot_defhdrR : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEFHDR_lawA LR AI srep_defA trepA tfpA.
  Proof.
    intros AI m d ps LA LBL i z ds (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (left; exists z, ds; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = def_blksA ds) by (rewrite Hz; reflexivity).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|].
    intros m' d' LBL' z' ds' F nb NL HA' Eh Ea Ew Eib Eih Ehds HF Eb EL Hnb ND ND' PM' ZI' DSK MO TRm SR' TFG AG APN.
    exists HA'. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    pose (FRESH := fun a => (exists blk, In blk (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                                 /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
                            /\ ~ fp_strmA (nth (N.to_nat i) ps 0) a /\ ~ INB (lremsA (def_blksA ds) (d_blocks d) LBL) a).
    refine (lu_refile_genR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps [] LA LBL LBL' HA HA' (N.to_nat i) _ (def_blksA ds) (fun _ => False) FRESH
              F nb NL LX Hi' HSi EO Eh (fun a h _ H => MO a h H) TRm TFG (fun a H => conj (proj1 H) (proj1 (proj2 H)))
              (fun a H => False_ind _ H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP _ _ _).
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x [Hx|(Hx1 & Hx2 & _)]; [left; exact Hx| right; exact (conj Hx1 Hx2)].
    - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
    - left. exists z', ds'. reflexivity.
  Qed.

  Lemma lr_slot_defhdr_zsR : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEFHDR_ZS_lawA LR AI srep_defA trepA tfpA.
  Proof.
    intros AI m d ps LA LBL i z ds (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (left; exists z, ds; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = def_blksA ds) by (rewrite Hz; reflexivity).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|].
    split; [intros a Ht Hs; rewrite nthN_nth in Hs; exact (AP (N.to_nat i) a Hi' HSi Hs Ht)|].
    intros m' d' LBL' z' ds' F nb NL HA' Eh Ea Ew Eib Eih Ehds HF Eb EL Hnb ND ND' PM' ZI' DSK MO TRm SR' TFG AG APN.
    exists HA'. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    pose (FRESH := fun a => (exists blk, In blk (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                                 /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
                            /\ ~ fp_strmA (nth (N.to_nat i) ps 0) a /\ ~ INB (lremsA (def_blksA ds) (d_blocks d) LBL) a).
    refine (lu_refile_genR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps [] LA LBL LBL' HA HA' (N.to_nat i) _ (def_blksA ds) (fun _ => False) FRESH
              F nb NL LX Hi' HSi EO Eh MO TRm TFG (fun a H => conj (proj1 H) (proj1 (proj2 H)))
              (fun a H => False_ind _ H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP _ _ _).
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x [Hx|(Hx1 & Hx2 & _)]; [left; exact Hx| right; exact (conj Hx1 Hx2)].
    - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
    - left. exists z', ds'. reflexivity.
  Qed.

  Lemma lr_slot_defhdr_bR : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEFHDR_B_lawA LR AI srep_defA trepA tfpA.
  Proof.
    intros AI m d ps LA LBL i z ds (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (left; exists z, ds; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = def_blksA ds) by (rewrite Hz; reflexivity).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|].
    intros pre m' d' LBL' z' ds' F nb NL HA' HB Eh Ew Eib Eih Ehds HF Eb EL Hnb ND ND' PM' ZI' DSK MO TRm SR' TFG AG APN.
    destruct HB as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA'. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    pose (FRESH := fun a => (exists blk, In blk (ARENA (pre ++ LA)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                                 /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
                            /\ ~ fp_strmA (nth (N.to_nat i) ps 0) a /\ ~ INB (lremsA (def_blksA ds) (d_blocks d) LBL) a).
    refine (lu_refile_genR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps pre LA LBL LBL' HA HA' (N.to_nat i) _ (def_blksA ds) (fun _ => False) FRESH
              F nb NL LX Hi' HSi EO Eh MO TRm TFG (fun a H => conj (proj1 H) (proj1 (proj2 H)))
              (fun a H => False_ind _ H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP _ _ _).
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x [Hx|(Hx1 & Hx2 & _)]; [left; exact Hx| right; exact (conj Hx1 Hx2)].
    - unfold slot_repA. cbn [h_kind h_p].
      split; [reflexivity| split; [exact HPi| split; [exact (in_lib_arenaA_appR pre LA _ _ HL IAi)| exact SR']]].
    - left. exists z', ds'. reflexivity.
  Qed.

  Lemma lr_slot_infhdrR : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_INFHDR_lawA LR AI srep_infA trepA tfpA.
  Proof.
    intros AI m d ps LA LBL i z st (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (right; exists z, st; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = inf_blksA st) by (rewrite Hz; reflexivity).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|].
    intros m' d' LBL' z' st' F nb NL HA' Eh Ea Ew Eib Eih Ehds HF Eb EL Hnb ND ND' PM' ZI' MO TRm SR' TFG AG APN.
    exists HA'. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    pose (FRESH := fun a => (exists blk, In blk (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                                 /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
                            /\ ~ fp_strmA (nth (N.to_nat i) ps 0) a /\ ~ INB (lremsA (inf_blksA st) (d_blocks d) LBL) a).
    assert (XT : forall a, (tfpA (d_t d') LA HA' a /\ ~ tfpA (d_t d) LA HA a) -> tfpA (d_t d) LA HA a \/ FRESH a).
    { intros a [H1 H2]. destruct (TFG a H1) as [T|R]; [exact (False_ind _ (H2 T))| right; exact R]. }
    refine (lu_refile_genR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps [] LA LBL LBL' HA HA' (N.to_nat i) _ (inf_blksA st)
              (fun x => tfpA (d_t d') LA HA' x /\ ~ tfpA (d_t d) LA HA x) FRESH
              F nb NL LX Hi' HSi EO Eh (fun a h _ H => MO a h H) TRm TFG (fun a H => conj (proj1 H) (proj1 (proj2 H)))
              XT HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP AG _ _).
    - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
    - right. exists z', st'. reflexivity.
  Qed.

  Lemma lr_slot_infhdr_zsR : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_INFHDR_ZS_lawA LR AI srep_infA trepA tfpA.
  Proof.
    intros AI m d ps LA LBL i z st (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (right; exists z, st; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = inf_blksA st) by (rewrite Hz; reflexivity).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|].
    split; [intros a Ht Hs; rewrite nthN_nth in Hs; exact (AP (N.to_nat i) a Hi' HSi Hs Ht)|].
    intros m' d' LBL' z' st' F nb NL HA' Eh Ea Ew Eib Eih Ehds HF Eb EL Hnb ND ND' PM' ZI' MO TRm SR' TFG AG APN.
    exists HA'. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    pose (FRESH := fun a => (exists blk, In blk (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                                 /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
                            /\ ~ fp_strmA (nth (N.to_nat i) ps 0) a /\ ~ INB (lremsA (inf_blksA st) (d_blocks d) LBL) a).
    assert (XT : forall a, (tfpA (d_t d') LA HA' a /\ ~ tfpA (d_t d) LA HA a) -> tfpA (d_t d) LA HA a \/ FRESH a).
    { intros a [H1 H2]. destruct (TFG a H1) as [T|R]; [exact (False_ind _ (H2 T))| right; exact R]. }
    refine (lu_refile_genR AI L0 RNG0 S0 LB0 FK0 m m' d d' ps [] LA LBL LBL' HA HA' (N.to_nat i) _ (inf_blksA st)
              (fun x => tfpA (d_t d') LA HA' x /\ ~ tfpA (d_t d) LA HA x) FRESH
              F nb NL LX Hi' HSi EO Eh MO TRm TFG (fun a H => conj (proj1 H) (proj1 (proj2 H)))
              XT HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP AG _ _).
    - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
    - right. exists z', st'. reflexivity.
  Qed.

   
  Lemma heap_mid_apartR : forall (AI : AIface) L RNG st (LB LM LBL : list ablk3) (blk : ablk3) FK m (x : ablk3) a,
    AHEAP AI L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ (blk :: LM) ++ LBL) ++ FK) m ->
    In x (LM ++ LBL) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk ->
    ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr x <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr x + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size x).
  Proof.
    intros AI L RNG st LB LM LBL blk FK m x a HP Hx R1 R2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI L RNG st _ m HP) as ND.
    apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND. cbn [map app] in ND. apply NoDup_cons_iff in ND as [NI _].
    assert (I1 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk)
                    (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ (blk :: LM) ++ LBL) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    assert (I2 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock x)
                    (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ (blk :: LM) ++ LBL) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; cbn [app]; right; exact Hx).
    assert (NB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock x).
    { intros E. apply NI. rewrite E. rewrite <- map_app. apply in_map. exact Hx. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG st _ m _ _ HP I1 I2 NB) as D.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock in D. cbn in D.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size in *.
    lia.
  Qed.
   
  Lemma heap_mid_floorR : forall (AI : AIface) L RNG st (LB LM LBL : list ablk3) (blk : ablk3) FK m,
    AHEAP AI L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ (blk :: LM) ++ LBL) ++ FK) m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk.
  Proof.
    intros AI L RNG st LB LM LBL blk FK m HP.
    assert (I1 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk)
                    (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ (blk :: LM) ++ LBL) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m _ HP I1) as (B1 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock in B1. cbn in B1.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr. exact B1.
  Qed.

   
  Lemma slotw_R : forall (AI : AIface), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.SLOTW_TA LR AI.
  Proof.
    intros AI m d ps LA LBL blk m' (HA & LX) HB Hs0 Hs16 j Hj Oj E.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    destruct HB as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    assert (ARN : forall x n, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.pay_arenaA LA) ->
                  nth j ps 0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr x + 16 ->
                  16 + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size x -> 0 <= n -> False).
    { intros x n Hx Ex Rx Hn.
      apply (heap_mid_apartR AI L0 RNG0 S0 LB0 LA LBL blk FK0 m' x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk) HP).
      - apply in_or_app. left. apply lib_arenaA_subR. apply pay_arenaA_sub. exact Hx.
      - lia.
      - lia. }
    destruct (SL j Hj) as (Kj & HPj & Rj).
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ej.
    - destruct Rj as (_ & _ & (x & Hx & Ex & Rx)). apply (ARN x (zlength bs) Hx Ex Rx). unfold zlength. lia.
    - destruct Rj as (_ & _ & (x & Hx & Ex & Rx)). apply (ARN x (zlength bs) Hx Ex Rx). unfold zlength. lia.
    - destruct Rj as [(x & Hx & Ex & Rx) _]. exact (ARN x 112 Hx Ex Rx ltac:(lia)).
    - destruct Rj as [(x & Hx & Ex & Rx) _]. exact (ARN x 112 Hx Ex Rx ltac:(lia)).
    - destruct Rj as (GI & _).
      destruct GI as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Hs & _) & _).
      destruct Hs as (k & Hk & Ek & Rk).
      apply (heap_mid_apartR AI L0 RNG0 S0 LB0 LA LBL blk FK0 m' k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16) HP).
      + apply in_or_app. right. eapply bmapA_In. exact Hk.
      + lia.
      + ab3n. lia.
    - destruct Rj as (Epv & _ & Fb). pose proof (heap_mid_floorR AI L0 RNG0 S0 LB0 LA LBL blk FK0 m' HP) as FL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in Fb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FL.
      lia.
    - exfalso. apply Oj. first [reflexivity | exact Ej].
  Qed.
End RefileA.

Section SlotOpenA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Theorem LR_SLOT_DEF_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEF_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_defA.
  Proof.
    intros sd si tr tf gd gi gr AI RL.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_defR; eassumption.
  Qed.

   
  Theorem LR_SLOT_INF_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface)
      (hfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Z -> Prop),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    (forall t LA HA h a, hfpA t LA HA h a -> tfpA t LA HA a) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_INF_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_infA trepA tfpA hfpA.
  Proof.
    intros sd si tr tf gd gi gr AI hfpA RL HFT.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_infR; eassumption.
  Qed.

   
  Theorem LR_SLOT_DEFHDR_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    SREP_DEF_MONO_A srep_defA -> SREP_INF_MONO_A srep_infA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEFHDR_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_defA trepA tfpA.
  Proof.
    intros sd si tr tf gd gi gr AI RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_defhdrR; eassumption.
  Qed.
  Theorem LR_SLOT_DEFHDR_ZS_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    SREP_DEF_MONO_A srep_defA -> SREP_INF_MONO_A srep_infA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEFHDR_ZS_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_defA trepA tfpA.
  Proof.
    intros sd si tr tf gd gi gr AI RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_defhdr_zsR; eassumption.
  Qed.
  Theorem LR_SLOT_DEFHDR_B_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    SREP_DEF_MONO_A srep_defA -> SREP_INF_MONO_A srep_infA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_DEFHDR_B_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_defA trepA tfpA.
  Proof.
    intros sd si tr tf gd gi gr AI RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_defhdr_bR; eassumption.
  Qed.
  Theorem LR_SLOT_INFHDR_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    SREP_DEF_MONO_A srep_defA -> SREP_INF_MONO_A srep_infA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_INFHDR_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_infA trepA tfpA.
  Proof.
    intros sd si tr tf gd gi gr AI RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_infhdrR; eassumption.
  Qed.
  Theorem LR_SLOT_INFHDR_ZS_lawA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    SREP_DEF_MONO_A srep_defA -> SREP_INF_MONO_A srep_infA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.LR_SLOT_INFHDR_ZS_lawA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_infA trepA tfpA.
  Proof.
    intros sd si tr tf gd gi gr AI RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_infhdr_zsR; eassumption.
  Qed.

   
  Theorem SLOTW_TA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.SLOTW_TA
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI.
  Proof. intros sd si tr tf gd gi gr AI. eapply slotw_R. Qed.

  

  Lemma lu_refile_genA_top : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA,
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    SREP_DEF_MONO_A srep_defA -> SREP_INF_MONO_A srep_infA ->
    forall (AI : AIface) L0 RNG0 S0 LB0 FK0
      m m' d d' ps (pre LA : list ablk3) LBL LBL' HA HA' i e' (OB : list N) (X FRESH : Z -> Prop) (F : list N)
      (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      obj_blksA (h_p (nth i (d_h d) h_empty)) = OB ->
      d_h d' = set_nth i (d_h d) e' ->
      (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
      trepA m' (d_t d') (pre ++ LA) HA' ->
      (forall a, tfpA (d_t d') (pre ++ LA) HA' a -> tfpA (d_t d) LA HA a \/ FRESH a) ->
      (forall a, FRESH a ->
         (exists blk, In blk (ARENA (pre ++ LA)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk
                      /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + 16)
         /\ ~ fp_strmA (nth i ps 0) a) ->
      (forall a, X a -> tfpA (d_t d) LA HA a \/ FRESH a) ->
      incl F OB ->
      d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL -> lbl_relA nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
      AHEAP AI L0 RNG0 S0 (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB0 ++ (pre ++ LA) ++ LBL) ++ FK0) m ->
      keepsA m m' (fun a => with_shadowA (fun x => INB (lremsA OB (d_blocks d) LBL) x
                                                    \/ (INB (ARENA (pre ++ LA)) x /\ ~ fp_strmA (nth i ps 0) x /\ ~ X x)) a
                            \/ (statics_rngA a \/ ihdr_rangeA a)) ->
      slot_repA srep_defA srep_infA gz_defrepA gz_infrepA gz_rhinvA m' (bmapA (d_blocks d') LBL') HA' (pre ++ LA) (nth i ps 0) e' ->
      ((exists z ds, h_p e' = Some (ZO_def z ds)) \/ (exists z st, h_p e' = Some (ZO_inf z st))) ->
      librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m' d' ps (pre ++ LA) LBL' HA'.
  Proof.
    intros sd si tr tf gd gi gr RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    intros. eapply lu_refile_genR; eassumption.
  Qed.
End SlotOpenA.
