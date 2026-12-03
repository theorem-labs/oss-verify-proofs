(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzInHeapSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepAP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Notation INB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3.
#[local] Notation ARENA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA.
#[local] Notation AHEAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP.
#[local] Notation AIface := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

Lemma in_firstn_inR {A} (n : nat) (l : list A) x : In x (firstn n l) -> In x l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

Lemma lib_arenaA_subR : forall (LA : list ablk3) b, In b (ARENA LA) -> In b LA.
Proof. intros LA b H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA in H. exact (in_firstn_inR _ _ _ H). Qed.

Lemma keepsA_monoR : forall m m' (P Q : Z -> Prop), keepsA m m' P -> (forall a, Q a -> P a) -> keepsA m m' Q.
Proof. intros m m' P Q K PQ a Ha0 Ha. exact (K a Ha0 (PQ a Ha)). Qed.

Section HeapA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Lemma aheap_arena_apartR : forall (AI : AIface) L RNG st (LB LA LBL : list ablk3) FK m (b1 b2 : ablk3) x,
  AHEAP AI L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LA ++ LBL) ++ FK) m ->
  In b1 LA -> In b2 LA ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b1 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b1 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b1 ->
  ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b2 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b2 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b2).
Proof.
  intros AI L RNG st LB LA LBL FK m b1 b2 x HP H1 H2 NE R1 R2.
  assert (I1 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b1)
                  (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LA ++ LBL) ++ FK))
    by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact H1).
  assert (I2 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b2)
                  (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LA ++ LBL) ++ FK))
    by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact H2).
  assert (NB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b1 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b2).
  { intros E. apply NE. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr) in E.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock in E. cbn in E.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr. exact E. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG st _ m _ _ HP I1 I2 NB) as D.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock in D. cbn in D.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size in *.
  lia.
Qed.

 
Lemma strm_apartR : forall (AI : AIface) L RNG st (LB LA LBL : list ablk3) FK m pvi pvj n x,
  AHEAP AI L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LA ++ LBL) ++ FK) m ->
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
  In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA (pre ++ LA)).
Proof. intros pre LA b HL H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA in *. exact (firstn_sub_appR pre LA 4 b HL H). Qed.
Lemma lib_arenaA_appR : forall (pre LA : list ablk3) b, (3 <= length LA)%nat -> In b (ARENA LA) -> In b (ARENA (pre ++ LA)).
Proof. intros pre LA b HL H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA in *. exact (firstn_sub_appR pre LA 3 b HL H). Qed.
Lemma in_lib_arenaA_appR : forall (pre LA : list ablk3) pv n, (4 <= length LA)%nat -> in_lib_arenaA LA pv n -> in_lib_arenaA (pre ++ LA) pv n.
Proof. intros pre LA pv n HL (b & Hb & E & R). exists b. split; [exact (pay_arenaA_appR pre LA b HL Hb)| exact (conj E R)]. Qed.

Section RefileA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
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
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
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
  Proof. intros m m' L HA LA pv e H K. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.slot_repA_frame; eassumption. Qed.
  Lemma slot_repR_map : forall m L L' HA LA pv e, SR m L HA LA pv e ->
    (forall b, In b (obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e)) -> L' b = L b) -> SR m L' HA LA pv e.
  Proof. intros m L L' HA LA pv e H K. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.slot_repA_map; eassumption. Qed.

  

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
      AHEAP AI L0 RNG0 S0 (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB0 ++ LA ++ LBL) ++ FK0) m ->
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
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzInHeapSA.bmapA_some_of_inSA (d_blocks d) LBL b LB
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
    - assert (K : forall Y cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m Y cs ->
                    (forall a, Y <= a < Y + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' Y cs).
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
End RefileA.
