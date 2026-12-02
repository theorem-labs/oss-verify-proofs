(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateGz DeflInvBk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DeflKeepSt ZDefStatus ZDefKeepG.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_deflate_gm_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_supd PA_supdS ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateSetDictionary_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2 LibRepDef2_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflate_push_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Ltac zlenDPS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
Local Ltac natliaDPS := try change 16384%nat with (Z.to_nat 16384); try change 8192%nat with (Z.to_nat 8192);
  try change 32768%nat with (Z.to_nat 32768); lia.

 
 
 
 
Lemma def_blks_of_bkDPS : forall s' s, DeflInvBk.bk s' = DeflInvBk.bk s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks s.
Proof. intros s' s B. unfold DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite E1, E2, E3, E4, E5. reflexivity. Qed.

 
Lemma deflate_gm_blksDPS : forall gzh ds zc fl ds' zr, DeflateGz.deflate_gm gzh ds zc fl = (ds', zr) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds.
Proof.
  intros gzh ds zc fl ds' zr E.
  destruct (Deflate.deflateStateCheck ds) eqn:DC.
  - assert (DC' : Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc)) = true).
    { destruct (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc))) eqn:X; [reflexivity|].
      exfalso. assert (L : dleg ds) by (eapply dleg_of_sk; [symmetry; apply sk_set_strm| exact X]). unfold dleg in L. congruence. }
    unfold DeflateGz.deflate_gm, DeflateGz.deflate_core_g in E. cbv zeta in E. rewrite DC' in E. cbn [orb] in E. injection E as <- _.
    apply def_blks_of_bkDPS. apply bk_set_strm_call.
  - destruct (deflate_gm_facts _ _ _ _ _ _ E DC) as [B _]. exact (def_blks_of_bkDPS _ _ B).
Qed.

 
Lemma out_split16384DPS : forall (l : list Z) (oc : Z), zlength l <= oc -> 0 <= oc <= 16384 ->
  (length l + (Z.to_nat (oc - zlength l) + (16384 - Z.to_nat oc + 0)))%nat = 16384%nat.
Proof. intros l oc H1 H2. unfold zlength in *. change 16384%nat with (Z.to_nat 16384). lia. Qed.

 
 
 
Lemma rw_cells_C8_eqDPS : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Lemma blk_ivls_forallDPS : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.

Lemma blk_ivls_invDPS : forall L ids iv, In iv (blk_ivls L ids) ->
  exists b blk, In b ids /\ L b = Some blk /\ iv = (blk_addr blk, blk_addr blk + blk_size blk).
Proof.
  intros L ids iv H. unfold blk_ivls in H. apply in_flat_map in H. destruct H as (b & Hb & Hi).
  destruct (L b) as [blk|] eqn:E; [| destruct Hi]. destruct Hi as [<-|[]]. exists b, blk. auto.
Qed.

Lemma outside_appDPS : forall W1 W2 a, outside W1 a -> outside W2 a -> outside (W1 ++ W2) a.
Proof. induction W1 as [|[l h] W1 IH]; cbn; intros W2 a H1 H2; [exact H2|]. destruct H1 as [N1 H1]. split; [exact N1| apply IH; assumption]. Qed.

Lemma outside_blk_ivlsDPS : forall L ids a, ~ LibRepP.fp_blks L ids a -> outside (blk_ivls L ids) a.
Proof.
  intros L ids a. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [exact I|].
  apply outside_appDPS.
  - destruct (L b) as [blk|] eqn:E; cbn [outside]; [| exact I]. split; [| exact I].
    intros R. apply H. exists b, blk. split; [left; reflexivity| split; [exact E| exact R]].
  - apply IH. intros (b' & blk' & Hb' & E' & R'). apply H. exists b', blk'. split; [right; exact Hb'| split; [exact E'| exact R']].
Qed.

Lemma outside_strm_ivlsDPS : forall L pv ds a, ~ LibRepP.fp_strm pv a -> ~ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
  outside (strm_ivls L pv ds) a.
Proof.
  intros L pv ds a H1 H2. unfold strm_ivls. cbn [outside]. split; [| apply outside_blk_ivlsDPS; exact H2].
  unfold LibRepP.fp_strm, ZdStmtDP.ZSTRM_SIZE in *. change (Z.of_N SIZEOF_z_stream) with 112 in H1. exact H1.
Qed.

Lemma outside_forallDPS : forall (W : list (Z * Z)) a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; cbn; intros a H; [exact I|].
  split; [exact (H (l, h) (or_introl eq_refl))| apply IH; intros iv Hiv; exact (H iv (or_intror Hiv))].
Qed.

Lemma disj_off_imgDPS : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= AddrPS.img_lo \/ AddrPS.img_hi <= fst iv) W ->
  AddrPS.img_lo <= A -> A + n <= AddrPS.img_hi -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF H1 H2; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.

Lemma disj_forallDPS : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof. induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF; subst. split; [assumption| apply IH; assumption]. Qed.

Lemma disj_belowDPS : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.

 
Lemma blocks_apart_contraDPS {rc : runConstT} : forall st L m b1 b2 a, RHEAP st L m -> In b1 L -> In b2 L -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> blk_addr b2 <= a < blk_addr b2 + blk_size b2 -> False.
Proof. intros st L m b1 b2 a HP H1 H2 NE R1 R2. pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE). lia. Qed.

Lemma ids_app_apartDPS : forall (L1 L2 : list block) b1 b2, List.NoDup (map blk_id (L1 ++ L2)) -> In b1 L1 -> In b2 L2 ->
  blk_id b1 <> blk_id b2.
Proof.
  induction L1 as [|x L1 IH]; intros L2 b1 b2 ND H1 H2 E; [destruct H1|]. cbn in ND. inversion ND as [|y l NI ND']; subst.
  destruct H1 as [<-|H1].
  - apply NI. rewrite E, map_app. apply in_or_app. right. apply in_map. exact H2.
  - exact (IH L2 b1 b2 ND' H1 H2 E).
Qed.

Lemma lrem_subDPS : forall b bl LBL k, In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H| destruct H as [<-|H]; [left; reflexivity| right; eapply IH; exact H]].
Qed.
Lemma lrems_subDPS : forall F bl LBL k, In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|]. apply (lrem_subDPS b bl LBL k). exact (IH _ _ _ H).
Qed.
Lemma nodup_ids_lremDPS : forall b bl LBL, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL blk Hr E) as P. apply (Permutation_map blk_id) in P.
    pose proof (Permutation_NoDup (Permutation_sym P) ND) as ND2. cbn in ND2. inversion ND2; assumption.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr E). exact ND.
Qed.
Lemma lrems_apartDPS : forall F bl LBL k' b k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In k' (LibBlkMap.lrems F bl LBL) -> In b F -> LibBlkMap.bmap bl LBL b = Some k ->
  blk_id k' <> blk_id k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k' b k Hr ND NDL Hk' HbF E; [destruct HbF|]. cbn in Hk'.
  destruct (N.eq_dec b0 b) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b bl LBL k Hr E) as P. apply (Permutation_map blk_id) in P.
    pose proof (Permutation_NoDup (Permutation_sym P) NDL) as ND2. cbn in ND2. inversion ND2 as [|x l NI ND3]; subst.
    intros EQ. apply NI. rewrite <- EQ. apply in_map. exact (lrems_subDPS F _ _ k' Hk').
  - destruct HbF as [HbF|HbF]; [exact (False_ind _ (NE HbF))|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k' b k (LibBlkMap.lrem_brem_rel _ _ _ Hr)
             (LibBlkMap.NoDup_brem _ _ ND) (nodup_ids_lremDPS _ _ _ Hr NDL) Hk' HbF).
    rewrite LibBlkMap.brem_remove. rewrite (LibBlkMap.bmap_rem b0 bl LBL b ND (not_eq_sym NE) Hr). exact E.
Qed.

 
Lemma scr_tail4DPS : forall (LA LA0 : list block) (b4 b3 b2 b1 : block), LA = LA0 ++ [b4; b3; b2; b1] -> scr_tail LA = [b3; b2; b1].
Proof.
  intros LA LA0 b4 b3 b2 b1 E. unfold scr_tail. rewrite E, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

 
Lemma scr_blk_apartDPS {rc : runConstT} : forall st LB LA LBL m b b0 a, RHEAP st (LB ++ LA ++ LBL) m -> In b (scr_tail LA) ->
  (In b0 LBL \/ In b0 (lib_arena LA)) -> blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> ~ (blk_addr b <= a < blk_addr b + blk_size b).
Proof.
  intros st LB LA LBL m b b0 a HP Hb Hb0 R0 R.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hb).
  assert (Hb0L : In b0 (LB ++ LA ++ LBL)).
  { destruct Hb0 as [X|X]; [apply in_or_app; right; apply in_or_app; right; exact X| apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact X]. }
  destruct (bptr_eq_dec (blk_id b) (blk_id b0)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ b b0 ND HbL Hb0L E) as <-.
    destruct Hb0 as [X|X]; [exact (lbl_not_tail st LB LA LBL m b HP X Hb)| exact (lib_arena_not_tail st LB LA LBL m b HP X Hb)].
  - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL Hb0L NE). lia.
Qed.

 
Lemma scr_sep23DPS {rc : runConstT} : forall st (LB LA LBL LA0 : list block) m (b4 b3 b2 b1 : block),
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] ->
  blk_addr b3 + blk_size b3 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b3.
Proof.
  intros st LB LA LBL LA0 m b4 b3 b2 b1 HP ELA. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND4 : List.NoDup (map blk_id [b4; b3; b2; b1])).
  { rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. rewrite ELA, map_app in ND.
    apply NoDup_app_remove_l in ND. exact ND. }
  cbn [map] in ND4. inversion ND4 as [|x4 l4 N4 ND3]. inversion ND3 as [|x3 l3 N3 ND2].
  assert (NE : blk_id b3 <> blk_id b2) by (intros E; apply N3; left; symmetry; exact E).
  eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
    apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto.
Qed.

 
Lemma arena_tail_sepDPS {rc : runConstT} : forall st LB LA LBL m sb bt, RHEAP st (LB ++ LA ++ LBL) m -> In sb (lib_arena LA) -> In bt (scr_tail LA) ->
  blk_addr sb + blk_size sb <= blk_addr bt \/ blk_addr bt + blk_size bt <= blk_addr sb.
Proof.
  intros st LB LA LBL m sb bt HP Hs Hbt.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H1 : In sb (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
  assert (H2 : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
  destruct (bptr_eq_dec (blk_id sb) (blk_id bt)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ sb bt ND H1 H2 E) as <-. exfalso. exact (lib_arena_not_tail st LB LA LBL m sb HP Hs Hbt).
  - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
Qed.

Section DPushSiteProofS.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis tfp_t : forall t t' LA HA a, DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
   
  Hypothesis ZD2 : ZdStmt2DP.zd_lib2DP srep_def trep.
   
  Hypothesis SRDI : deflateSetDictionary_siteOS.SREP_DEF_RDI_S srep_def.
   
  Hypothesis BLKG : blk_deflate_gm_r2.blk_deflate_gm_r2_stmt.
  #[local] Abbreviation LIB := (LibRepP.librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (LibRepP.librepPx srep_def srep_inf trep tfp).

   
  Lemma def_slot_lowDPS : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (LibRepP.bmap (d_blocks d) LBL) HA pv z ds
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrPS.img_lo \/ AddrPS.img_hi <= fst iv))
              (strm_ivls (LibRepP.bmap (d_blocks d) LBL) pv ds)
    /\ (exists sblk, In sblk (pay_arena LA) /\ pv = blk_addr sblk + 16 /\ 16 + 112 <= blk_size sblk).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold LibRepP.slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split.
    - unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZdStmtDP.ZSTRM_SIZE. clear -EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + apply blk_ivls_forallDPS. intros b blk Hb E.
        assert (IN0 : In blk (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact E).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). cbn [fst snd]. clear -R1 R3 R4 R5. lia.
    - exists sblk. split; [exact INsblk| split; [exact EPV| exact SBSZ]].
  Qed.

  

  Lemma trep_munch_outDPS : forall (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z)
      (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z) (O : list (Z * Z)) (lo sp : Z),
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> List.NoDup (map fst (d_blocks d)) ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    ATOP <= lo ->
    forall m' : mem, munch (strm_ivls (LibRepP.bmap (d_blocks d) LBL) pv ds ++ O ++ [(lo, sp)]) m m' -> trep m' (d_t d) LA HA.
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv O lo sp HP LRX ND SLT NTH PWSL OSC ALO m' MU.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (LibRepP.lux_trep LRX) as TR.
    eapply trep_frame; [exact TR|]. intros a Ha.
    assert (ALOW : 0 <= a < ATOP).
    { destruct (trep_fp _ _ _ _ _ TR Ha) as [W1|(b0 & Hb0 & R0)].
      - unfold LibRepP.ihdr_range, PDSL_STATICS in W1. clear -W1 AL. lia.
      - assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia. }
    apply MU. rewrite wa_unsigned by (clear -ALOW AH; lia). apply outside_appDPS; [| apply outside_appDPS].
    - apply outside_strm_ivlsDPS.
      + intros Fs.
        assert (Fs' : LibRepP.fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (rewrite PWSL; exact Fs).
        destruct (LibRepP.lux_apart_strm srep_def srep_inf trep tfp m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT'
                    ltac:(left; rewrite NTH; do 2 eexists; reflexivity) Fs') as (_ & NT & _).
        exact (NT Ha).
      + intros Fb.
        assert (Fb' : LibRepP.fp_blks (LibRepP.bmap (d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a)
          by (rewrite NTH; exact Fb).
        assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
        destruct J0 as (j0 & Hj0 & NE0).
        destruct (LibRepP.lux_apart_blks srep_def srep_inf trep tfp trep_fp m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND
                    SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & _ & NT).
        exact (NT Ha).
    - apply outside_forallDPS. intros iv Hiv Ra.
      pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2).
      assert (HBL : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & _ & R3 & R4 & R5).
      destruct (trep_fp _ _ _ _ _ TR Ha) as [W1|(b0 & Hb0 & R0)].
      + unfold LibRepP.ihdr_range, PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
      + exact (scr_blk_apartDPS st (ac_lb F) LA LBL m B b0 a HP HB (or_intror Hb0) R0 ltac:(lia)).
    - cbn [outside]. split; [lia| exact I].
  Qed.

  

  Lemma xl_not_LBDPS : forall st LB LA LBL m XL b a, RHEAP st (LB ++ LA ++ LBL) m -> libdomS LA LBL XL -> In b LB ->
    blk_addr b <= a < blk_addr b + blk_size b -> ~ XL a.
  Proof.
    intros st LB LA LBL m XL b a HP XLH Hb Ha Xa. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    destruct (XLH a Xa) as [(b2 & Hb2 & Hr2)|[(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)]].
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; right; exact Hb2).
      apply (blocks_apart_contraDPS st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apartDPS LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; left; exact (In_lib_arena _ _ Hb2)).
      apply (blocks_apart_contraDPS st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apartDPS LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; left; exact (In_scr_tail _ _ Hb2)).
      apply (blocks_apart_contraDPS st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apartDPS LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
  Qed.

   
  Lemma presNoneDPS : forall F st LA LBL XL m m' sp,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> sactx_ok F -> libdomS LA LBL XL -> sp <= ac_sp F - S_DS_FRAME ->
    (forall a, XL a -> a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)) ->
    rpres (ac_lb F ++ LA ++ LBL) sp XL m m' -> presS F (fun _ => False) m m'.
  Proof.
    intros F st LA LBL XL m m' sp HP AOK XLH SPL XH PR a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S in *.
    unfold pclientS, plib_wS, GLOBALS_TOP, PLIB_W_LO, PLIB_W_HI, PRELRO_LO in HC.
    destruct HC as [[H1 _]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; lia| intros X; pose proof (XH a X); unfold S_DS_FRAME in *; lia].
    - destruct HC as (b & Hb & Hr). apply PR; [exact Ha| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Hr]|].
      exact (xl_not_LBDPS st (ac_lb F) LA LBL m XL b a HP XLH Hb Hr).
    - apply PR; [exact Ha| right; left; split; [lia| intros R; apply NU; right; left; exact R]|].
      intros X. pose proof (XH a X). lia.
  Qed.

  Theorem deflate_push_siteO_r2_proofS : deflate_push_siteOS_stmt LIB LibRepP.hpP srep_def.
  Proof.
    unfold deflate_push_siteOS_stmt.
    intros F d st m c LA LBL errv slot z ds hn inb cap flush sin sout sp frame
           ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc Q
           LRSD LRBK LRZT LRHN AOK MNL LR DI SLT NTH SCI SCO SINR SOUTR CUR INB IBY INL CAPR FLR
           FRC FRB SP16 SPL DEP GP TP RAE FRM K.
    clear LRSD LRBK LRZT LRHN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB0 & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S, DEFLATE_DEPTH_S, S_DEFLATE in *.
    pose proof MNL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                       & MEMI & ST & AUX & G23 & ASTR).
    destruct LR as [HA LRX].
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nthN slot (pws c) 0 = pv) by reflexivity.
    assert (LOSP : ac_lo F <= ac_sp F - S_DS_FRAME) by (clear - ALO; unfold S_DS_FRAME in *; lia).
    assert (SPR : 0 <= sp < 2^64) by (clear - DEP SPL CE AL AH AAB AB47 ALO; unfold S_DS_FRAME in *; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; exact SPR).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (NDAL : List.NoDup (map blk_id (LA ++ LBL))) by (pose proof NDH as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
    assert (NDL3 : List.NoDup (map blk_id LBL)) by (pose proof NDAL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
    pose proof (proj2 (di_ids _ DI)) as ND.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    pose proof PWSL as PWSLn. rewrite nthN_nth in PWSLn.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
     
    destruct (def_slot_lowDPS F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL) as (SREP & SIV & (sblk & INsblk & EPV & SBSZ)).
    assert (INsblkA : In sblk (lib_arena LA)) by exact (LibRepP.pay_arena_sub _ _ INsblk).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INsblkA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SR1 & SR2 & SR3 & SR4 & SR5).
    assert (SB1 : blk_addr sblk + 16 <= pv) by (clear - EPV; lia).
    assert (SB2 : pv + 112 <= blk_addr sblk + blk_size sblk) by (clear - EPV SBSZ; lia).
    pose proof (LibRepP.lux_trep LRX) as TR.
    assert (ZOK0 : LibRepP.zt_slot_ok (d_t d) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |}).
    { rewrite <- NTHn. exact (LibRepP.lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT'). }
    pose proof ZOK0 as ZOK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok in ZOK. cbn [h_p h_n] in ZOK.
    destruct ZOK as (GZ & DH).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & q1 & q2 & q3 & q4 & A1 & A2 & B3 & B4 & k1 & k2 & k3 & ELA & SCC & K1 & K2 & K3).
    assert (IQ1 : In (q1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IQ2 : In (q2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    assert (IQ3 : In (q3, B3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IQ1) as (R11 & R12 & R13 & R14 & R15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IQ2) as (R21 & R22 & R23 & R24 & R25).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IQ3) as (R31 & R32 & R33 & R34 & R35).
    cbn [blk_addr blk_size fst snd] in R11, R12, R13, R14, R15, R21, R22, R23, R24, R25, R31, R32, R33, R34, R35.
    assert (ESIO : sin = A1 + 16 /\ sout = A2 + 16).
    { pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegsS m _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) SCC) as [X Y].
      pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegsS m _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      pose proof (rw_cells_C8_eqDPS _ _ _ _ SCI X) as EX. pose proof (rw_cells_C8_eqDPS _ _ _ _ SCO Z') as EZ.
      apply (f_equal bv_unsigned) in EX, EZ. rewrite !unsigned_lit in EX, EZ by (clear - SINR SOUTR R11 R14 R21 R24 AH; lia).
      split; assumption. }
    destruct ESIO as [-> ->].
    pose proof (scr_tail4DPS LA LA0 _ _ _ _ ELA) as TL.
    assert (TIN1 : In (q1, A1, 8208) (scr_tail LA)) by (rewrite TL; right; right; left; reflexivity).
    assert (TIN2 : In (q2, A2, 16400) (scr_tail LA)) by (rewrite TL; right; left; reflexivity).
    assert (TIN3 : In (q3, B3, 32784) (scr_tail LA)) by (rewrite TL; left; reflexivity).
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m _ _ _ _ (q2, A2, 16400) HP ELA ltac:(apply in_or_app; right; cbn [In]; right; right; left; reflexivity)) as SEP21. cbn in SEP21.
    pose proof (scr_sep23DPS st (ac_lb F) LA LBL LA0 m _ _ _ _ HP ELA) as SEP32. cbn in SEP32.
    pose proof (arena_tail_sepDPS st (ac_lb F) LA LBL m sblk _ HP INsblkA TIN1) as SEPz1.
    pose proof (arena_tail_sepDPS st (ac_lb F) LA LBL m sblk _ HP INsblkA TIN2) as SEPz2.
    cbn [blk_addr blk_size fst snd] in SEPz1, SEPz2.
    assert (CUR' : zs_cursors m pv (A1 + 16) (zlength inb) (A2 + 16) cap) by exact CUR.
    pose proof (rw_cells_split_CB psegsS m (A2 + 16) [] 16384 k2 [] [Z.to_nat cap; (16384 - Z.to_nat cap)%nat] K2
                  ltac:(cbn [sum_nat]; clear - CAPR; natliaDPS)) as K2'.
    cbn [mk_CB_cells app] in K2'.
    lazymatch type of K2' with rw_cells _ _ _ (CB _ ?u1 :: CB _ ?u2 :: _) => set (ka := u1) in K2'; set (kb := u2) in K2' end.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (A2 + 16) [CB (Z.to_nat cap) ka] [CB (16384 - Z.to_nat cap) kb]) K2') as [KA KB].
    cbn [cells_size csize Nat.add] in KB. rewrite Nat.add_0_r, Z2Nat.id in KB by (clear - CAPR; lia).
    set (L := LibRepP.bmap (d_blocks d) LBL) in *.
     
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(clear - DEP SPL; unfold S_DS_FRAME in *; lia)) as [STlo SThi].
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 sp) ra fc).
    { unfold zd_pre. rewrite USP. split; [exact MEMI|]. split; [exact STlo|]. split; [unfold ZdStmtDP.ZD_STACK_P; clear - DEP; lia|].
      split; [exact SP16|]. split; [exact RAE| exact FRM]. }
    assert (SAP : stk_apart L pv ds (ac_lo F) (Z_to_bv 64 sp)).
    { unfold stk_apart. rewrite USP. eapply Forall_impl; [| exact SIV]. intros [l h] (H1 & H2 & _). cbn [fst snd] in *. right. clear - H2 CE. lia. }
    assert (PVI : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv).
    { inversion SIV as [|iv0 ivs P0 _]. cbn [fst snd] in P0. unfold ZdStmtDP.ZSTRM_SIZE in P0. clear - P0. lia. }
    assert (RDI : ZdRdiDefU.dsk_rdi ds z) by exact (SRDI _ _ _ _ _ _ SREP).
    destruct (DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb cap z) flush) as [ds' zr] eqn:ECALL.
     
    eapply evt_cut.
    { eapply (zd2_deflate _ _ ZD2 L HA LA (d_t d) m FR fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (ac_lo F) pv flush (A1 + 16) (A2 + 16) cap inb z ds ka);
        [ exact SREP | exact TR | exact ZDPRE | exact SAP | exact UR | exact CE | exact PVI | exact CUR' | exact INB | exact IBY
        | clear - INL; lia
        | exact KA | clear - CAPR; lia
        | clear - R25 CAPR; lia | clear - R21; lia | right; clear - R24 CAPR CE; lia
        | unfold Z_NO_FLUSH, Z_TREES; clear - FLR; lia
        | exact (ZdNoGuardU.rdi_deflate_bad_false _ ds z _ _ _ RDI)
        | clear - R11; lia
        | right; clear - R14 INL CE; zlenDPS; lia
        | intros a Ra; split;
          [ intros Fs; unfold LibRepP.fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; clear - Fs Ra SEPz1 SB1 SB2 INL; zlenDPS; lia
          | intros (b0' & blk0 & Hb0 & Hblk0 & R0);
            exact (scr_blk_apartDPS st (ac_lb F) LA LBL m (q1, A1, 8208) blk0 a HP TIN1 ltac:(left; eapply LibRepP.bmap_In; exact Hblk0) R0
                     ltac:(cbn; clear - Ra INL; zlenDPS; lia)) ]
        | intros a Ra; split; [| split];
          [ intros Fs; unfold LibRepP.fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; clear - Fs Ra SEPz2 SB1 SB2 CAPR; lia
          | intros (b0' & blk0 & Hb0 & Hblk0 & R0);
            exact (scr_blk_apartDPS st (ac_lb F) LA LBL m (q2, A2, 16400) blk0 a HP TIN2 ltac:(left; eapply LibRepP.bmap_In; exact Hblk0) R0
                     ltac:(cbn; clear - Ra CAPR; lia))
          | clear - Ra SEP21 INL CAPR; zlenDPS; lia ]
        | rewrite USP; clear - SPL ALO AAB AB47; unfold S_DS_FRAME in *; lia
        | unfold ZdStmtDP.ZSTRM_SIZE; clear - SB2 SR4 AH; lia
        | clear - R14 INL AH; zlenDPS; lia
        | clear - R24 CAPR AH; lia
        | exact (proj1 DH)
        | intros NZ; destruct GZ as [G0|(_ & (N1 & N2) & XLn & _)]; [contradiction| exact (conj N1 (conj N2 XLn))]
        | intros m' MUx; rewrite USP in MUx;
          exact (trep_munch_outDPS F d st m c LA LBL HA slot z ds hn pv [(A2 + 16 - 1, A2 + 16 + cap)] (ac_lo F) sp HP LRX ND SLT NTH PWSL
                   ltac:(constructor; [exists (q2, A2, 16400); split; [exact TIN2| cbn; clear - CAPR; lia]| constructor]) CE m' MUx) ]. }
    intros ms6 PO6. rewrite ECALL in PO6. cbn beta iota in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MU6 & WM6 & MI6 & ST6
                     & SREP6 & CUR6 & (junk' & OUT6) & CONR & OUTR & OUTB & HDRP6).
    rewrite USP in MU6, ST6.
     
    set (W6 := (strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + cap)]) ++ [(ac_lo F, sp)]) in MU6.
    assert (WIV : Forall (fun iv : Z * Z => (fst iv = ac_lo F /\ snd iv = sp)
                    \/ (exists b, In b (ac_lb F ++ LA ++ LBL) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)) W6).
    { subst W6. apply Forall_app. split; [apply Forall_app; split|].
      - unfold strm_ivls. constructor.
        + right. exists sblk. split; [exact INsblkL|]. cbn [fst snd]. unfold ZdStmtDP.ZSTRM_SIZE. clear - SB1 SB2. lia.
        + apply Forall_forall. intros iv Hiv. destruct (blk_ivls_invDPS _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
          right. exists blk. split; [apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Eb| cbn [fst snd]; clear; lia].
      - constructor; [right; exists (q2, A2, 16400); split; [exact IQ2| cbn; clear - CAPR; lia]| constructor].
      - constructor; [left; cbn [fst snd]; split; reflexivity| constructor]. }
    assert (HP6 : RHEAP st (ac_lb F ++ LA ++ LBL) m6).
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m6 _ HP MU6 WM6).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|X]; [left; rewrite X1; exact CE| right; right; exact X]. }
    assert (OFFIMG : Forall (fun iv : Z * Z => snd iv <= AddrPS.img_lo \/ AddrPS.img_hi <= fst iv) W6).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - right. rewrite X1. clear - CE AL AH. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        destruct Q5 as [Q5|Q5]; [left| right]; clear - Q1 Q4 Q5 X1 X2; lia. }
    assert (BELOWSP : Forall (fun iv : Z * Z => snd iv <= sp) W6).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - rewrite X2. clear. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). clear - Q4 X2 CE DEP. lia. }
    assert (ERR6 : rw_cells psegsS m6 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU6| exact WM6|]. apply disj_off_imgDPS; [exact OFFIMG| unfold RERRNO; clear; lia| unfold RERRNO; cbn; clear; lia]. }
    assert (AUX6 : rauxv_ok m6 (ac_ab F)).
    { eapply (rauxv_ok_frame m m6 (ac_ab F) _ AUX MU6 WM6).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)]; unfold RAUXV_CELL.
      - rewrite X1, X2. clear - SPL AAB AB47 ALO CE. unfold S_DS_FRAME in *. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        clear - Q1 Q4 Q5 X1 X2 CE AAB AB47 ALO AL AH SPL. unfold S_DS_FRAME in *. lia. }
    assert (ST6' : stk psegsS m6 (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsS m6 (ac_lo F) sp (ac_sp F)); [exact ST6| |clear - SPL DEP; unfold S_DS_FRAME in *; lia].
      apply (stk_transport_disjoint psegsS _ m m6 sp (ac_sp F) SThi MU6 WM6).
      apply disj_belowDPS. exact BELOWSP. }
    set (XL := fun a => LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a
                        \/ (A2 + 16 <= a < A2 + 16 + cap)).
    assert (XDOM : libdomS LA LBL XL).
    { intros a [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|Ra]].
      - right. left. exists sblk. split; [exact INsblkA|]. unfold LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. clear - Fs SB1 SB2. lia.
      - left. exists blk0. split; [eapply LibRepP.bmap_In; exact Hblk0| exact R0].
      - right. right. exists (q2, A2, 16400). split; [exact TIN2| cbn; clear - Ra CAPR; lia]. }
    assert (XH : forall a, XL a -> a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)).
    { intros a Xa. destruct (XDOM a Xa) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5). clear - Hr Q1 Q4 Q5. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hb))) as (Q1 & Q2 & Q3 & Q4 & Q5). clear - Hr Q1 Q4 Q5. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact (In_scr_tail _ _ Hb))) as (Q1 & Q2 & Q3 & Q4 & Q5). clear - Hr Q1 Q4 Q5. lia. }
    assert (NXF : forall a, ac_lo F <= a -> ~ XL a) by (intros a Ha X; pose proof (XH a X); clear - Ha CE H; lia).
    assert (PR6 : rpres (ac_lb F ++ LA ++ LBL) sp XL m m6).
    { eapply (rpres_of_munch st _ sp (ac_lo F) _ _ m m6 HP MU6 WM6); [| exact CE| clear - CE AL AH; lia].
      subst W6. apply Forall_app. split; [apply Forall_app; split|].
      - unfold strm_ivls. constructor.
        + left. intros a Ra. left. unfold LibRepP.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. unfold ZdStmtDP.ZSTRM_SIZE in Ra. clear - Ra. lia.
        + apply Forall_forall. intros iv Hiv. destruct (blk_ivls_invDPS _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
          left. intros a Ra. right. left. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. cbn [fst snd] in Ra. exact Ra.
      - constructor; [left; intros a Ra; right; right; cbn [fst snd] in Ra; exact Ra| constructor].
      - constructor; [right; cbn [fst snd]; clear; lia| constructor]. }
    assert (PR6w : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m6).
    { eapply rpres_weaken; [exact PR6| exact SPL| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
     
    assert (V6 : VAT psegsS m6 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V| left; unfold S_V_OFF, S_DS_FRAME in *; clear - SPL; lia|].
      intros a Ha. apply NXF. unfold S_V_OFF, S_DS_FRAME in *. clear - Ha SPL ALO DEP. lia. }
    assert (FRC6 : rw_cells psegsS m6 sp frame).
    { eapply rpres_rw_cells; [exact PR6| exact FRC| left; clear; lia|]. intros a Ha. apply NXF. clear - Ha DEP. lia. }
    assert (CH6 : arena_chain psegsS m6 (mv_arena c) (d_arena d) LA).
    { eapply (arena_chain_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w); [exact CH| intros b Hb; exact Hb]. }
    assert (AEF6 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m6 d).
    { eapply (aef_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w); [exact AEF| reflexivity| reflexivity| reflexivity]. }
    assert (SO6 : stdout_file m6 (ps_so st)) by exact (stdout_file_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w _ SO).
    assert (PAY6 : bytes_at psegsS m6 (ac_pay F) (to_bytes (d_prog d))).
    { eapply (bytes_at_LBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w (ac_buf F));
        [exact INB0| clear - IB1 IB2 IB3; unfold zlength in *; lia| clear - IB1 IB2 IB3; unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    assert (CFG6 : bytes_at psegsS m6 (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply (bytes_at_LBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w (ac_buf F));
        [exact INB0| exact IB1| clear - IB1 IB2 IB3; unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    assert (UP6 : stdout_ptr_cells m6) by exact (stdout_ptr_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w UP).
    assert (UR6 : prelro_cells0 m6) by exact (prelro_cells0_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w UR).
    assert (SYS6 : TrampSysStmtS.sys_cells m6 (DslZlibS.zt_sys (d_t d)))
      by exact (sys_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w _ SYS).
    assert (SB6 : sbufs_cellsS m6) by exact (sbufs_cellsS_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR6w SB).
     
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
    assert (SCRapart : forall bt, In bt (scr_tail LA) ->
              Forall (fun iv : Z * Z => blk_addr bt + blk_size bt <= fst iv \/ snd iv <= blk_addr bt) (strm_ivls L pv ds)).
    { intros bt Hbt. unfold strm_ivls. constructor.
      - cbn [fst snd]. unfold ZdStmtDP.ZSTRM_SIZE. pose proof (arena_tail_sepDPS st (ac_lb F) LA LBL m sblk bt HP INsblkA Hbt) as X. clear - X SB1 SB2. lia.
      - apply blk_ivls_forallDPS. intros b0' blk0 Hb0 Hblk0. cbn [fst snd].
        assert (H1 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Hblk0).
        assert (H2 : In bt (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
        destruct (bptr_eq_dec (blk_id blk0) (blk_id bt)) as [E|NE].
        + pose proof (nodup_map_inj blk_id _ blk0 bt NDB H1 H2 E) as <-. exfalso.
          exact (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP ltac:(eapply LibRepP.bmap_In; exact Hblk0) Hbt).
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE) as X. clear - X. lia. }
    assert (TR56 : forall bt A cs, In bt (scr_tail LA) -> blk_addr bt <= A -> A + Z.of_nat (cells_size cs) <= blk_addr bt + blk_size bt ->
                    (A + Z.of_nat (cells_size cs) <= A2 + 16 \/ A2 + 16 + cap <= A) ->
                    rw_cells psegsS m A cs -> rw_cells psegsS m6 A cs).
    { intros bt A cs Hbt HX1 HX2 HO H.
      assert (H2 : In bt (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP H2) as (G1' & _ & _ & G4' & _).
      eapply rw_cells_transport; [exact H| exact MU6| exact WM6|]. apply disj_forallDPS.
      subst W6. apply Forall_app. split; [apply Forall_app; split|].
      - eapply Forall_impl; [| exact (SCRapart bt Hbt)]. intros [l h] X. cbn [fst snd] in *. clear - X HX1 HX2. lia.
      - constructor; [cbn [fst snd]; clear - HO; lia| constructor].
      - constructor; [cbn [fst snd]; clear - HX2 G4' CE; lia| constructor]. }
    assert (TRS6 : forall A cs, rw_cells psegsS m A cs -> AddrPS.img_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrPS.img_hi -> rw_cells psegsS m6 A cs).
    { intros A cs H HX1 HX2. eapply rw_cells_transport; [exact H| exact MU6| exact WM6|]. apply disj_off_imgDPS; [exact OFFIMG| exact HX1| exact HX2]. }
    assert (SCC6 : rw_cells psegsS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]).
    { apply TRS6; [exact SCC| unfold PDSL_STATICS; clear; lia| cbn [cells_size csize Nat.add]; unfold PDSL_STATICS; clear; lia]. }
    assert (SCI6 : rw_cells psegsS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { apply TRS6; [exact SCI| unfold PDSL_STATICS; clear; lia| cbn [cells_size csize Nat.add]; unfold PDSL_STATICS; clear; lia]. }
    assert (SCO6 : rw_cells psegsS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { apply TRS6; [exact SCO| unfold PDSL_STATICS; clear; lia| cbn [cells_size csize Nat.add]; unfold PDSL_STATICS; clear; lia]. }
    assert (K16 : rw_cells psegsS m6 (A1 + 16) [CB 8192 k1]).
    { eapply (TR56 (q1, A1, 8208)); [exact TIN1| cbn; clear; lia| cbn [cells_size csize]; change (Z.of_nat (8192 + 0)) with 8192; cbn; clear; lia
                                    | cbn [cells_size csize]; change (Z.of_nat (8192 + 0)) with 8192; clear - SEP21 CAPR; lia| exact K1]. }
    assert (K36 : rw_cells psegsS m6 (B3 + 16) [CB 32768 k3]).
    { eapply (TR56 (q3, B3, 32784)); [exact TIN3| cbn; clear; lia| cbn [cells_size csize]; change (Z.of_nat (32768 + 0)) with 32768; cbn; clear; lia
                                    | cbn [cells_size csize]; change (Z.of_nat (32768 + 0)) with 32768; clear - SEP32 CAPR; lia| exact K3]. }
    assert (KB6 : rw_cells psegsS m6 (A2 + 16 + cap) [CB (16384 - Z.to_nat cap) kb]).
    { assert (E16 : Z.of_nat (16384 - Z.to_nat cap + 0) = 16384 - cap) by (change 16384%nat with (Z.to_nat 16384); clear - CAPR; lia).
      eapply (TR56 (q2, A2, 16400)); [exact TIN2| cbn; clear - CAPR; lia| cbn [cells_size csize]; rewrite E16; cbn; clear - CAPR; lia
                                    | right; clear; lia| exact KB]. }
    assert (K26 : exists k2', rw_cells psegsS m6 (A2 + 16) [CB 16384 k2']).
    { assert (X : rw_cells psegsS m6 (A2 + 16)
                    ([CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (cap - zlength (zr_output zr))) junk']
                     ++ [CB (16384 - Z.to_nat cap) kb])).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m6 (A2 + 16) _ _)). split; [exact OUT6|].
        cbn [cells_size csize Nat.add]. replace (A2 + 16 + Z.of_nat (length (zr_output zr) + (Z.to_nat (cap - zlength (zr_output zr)) + 0)))
          with (A2 + 16 + cap) by (clear - OUTR CAPR; zlenDPS; lia). exact KB6. }
      pose proof (rw_cells_merge psegsS m6 (A2 + 16) []
                    [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (cap - zlength (zr_output zr))) junk';
                     CB (16384 - Z.to_nat cap) kb] [] X) as Y. cbn [app cells_size csize cells_bytes cbytes] in Y. rewrite !app_nil_r in Y.
      replace (length (zr_output zr) + (Z.to_nat (cap - zlength (zr_output zr)) + (16384 - Z.to_nat cap + 0)))%nat with 16384%nat in Y
        by (first [apply out_split16384DPS | symmetry; apply out_split16384DPS]; [exact OUTR | exact CAPR]).
      eexists; exact Y. }
    destruct K26 as (k2' & K26).
    assert (SCR6 : scratch_ok m6 d LA).
    { unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, q1, q2, q3, q4, A1, A2, B3, B4, k1, k2', k3. split; [exact ELA|].
      split; [exact SCC6|]. split; [exact K16|]. split; [exact K26| exact K36]. }
     
    assert (EGZ : ds_gzhead ds' = ds_gzhead ds) by exact (ZtKeepD.dgm_gzhead _ _ _ _ _ _ ECALL).
    assert (EBLKd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds)
      by exact (deflate_gm_blksDPS _ _ _ _ _ _ ECALL).
    assert (DSTEP : ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) (Z.lor hn DEF_USED) ds').
    { intros D.
      assert (WR : Z.abs (ds_wrap ds') = Z.abs (ds_wrap ds)).
      { lazymatch type of ECALL with DeflateGz.deflate_gm ?g ?s ?cl ?f = _ => pose proof (ZdHdrpApiU.wr_deflate_gm g s cl f) as WR0 end.
        rewrite ECALL in WR0. exact WR0. }
      unfold ZtInvU.def_hdr_ok in D |- *. rewrite EGZ.
      exact (ZdHdrpApiU.DEFF_used_of hn _ ds ds' D HDRP6 WR). }
     
    assert (BLK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { assert (NTHp : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTHn; reflexivity).
      lazymatch type of ECALL with DeflateGz.deflate_gm ?g ?s ?cl ?f = _ =>
        pose proof (BLKG g s z cl f ltac:(clear - FLR; lia) RDI
                      (LibRepP.lux_slot_blk LRX (N.to_nat slot) z ds SLT' NTHp)) as X end.
      rewrite ECALL in X. cbn [fst] in X. exact X. }
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn DEF_USED |}).
    set (d' := sd_h d (set_nthN slot (d_h d) e')).
    assert (HLEN : length (d_h d) = 16%nat) by exact (LibRepP.lux_h16 LRX).
    assert (ZT' : ZtInvU.ztinv d').
    { subst d'. rewrite set_nthN_set_nth. apply LibRepP.ztinv_set; [exact (LibRepP.lux_ztinv srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX)|].
      eapply LibRepP.zt_slot_ok_def_keep; [exact ZOK0| reflexivity| subst e'; reflexivity| exact EGZ| subst e'; cbn [h_n]; exact DSTEP]. }
    assert (PERM' : Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d'))).
    { subst d'. cbn [sd_h d_blocks d_h].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) slot e' ltac:(rewrite HLEN; lia)) as P.
      rewrite NTH in P. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in P. subst e'.
      cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in P. rewrite EBLKd in P.
      apply Permutation_app_inv_r in P. eapply Permutation_trans; [exact (LibRepP.lux_perm LRX)| apply Permutation_sym; exact P]. }
    pose proof (LibRepP.lux_lbl_rel LRX) as LREL.
    assert (FRAME : forall a, in_block (LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (d_blocks d) LBL) a
                    \/ (in_block (lib_arena LA) a /\ ~ (nth (N.to_nat slot) (pws c) 0 <= a < nth (N.to_nat slot) (pws c) 0 + 112))
                    \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m6 (wa a) = m (wa a)).
    { rewrite NTHn, PWSLn. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks]. intros a Ha.
      destruct Ha as [(k' & Hk' & Rk')|[((k' & Hk' & Rk') & NPV)|HS]].
      - pose proof (lrems_subDPS _ _ _ _ Hk') as Hk3.
        assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hk'L) as (Q1 & Q2 & Q3 & Q4 & Q5).
        apply PR6; [clear - Rk' Q1 Q4 AH; lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|Ro]].
        + unfold LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
          apply (blocks_apart_contraDPS st _ m k' sblk a HP Hk'L INsblkL); [| exact Rk'| clear - Fs SB1 SB2; lia].
          intros E. apply (ids_app_apartDPS LA LBL sblk k' NDAL (In_lib_arena _ _ INsblkA) Hk3). rewrite E. reflexivity.
        + assert (Hb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Hblk0).
          exact (blocks_apart_contraDPS st _ m k' blk0 a HP Hk'L Hb0L (lrems_apartDPS _ _ _ _ _ _ LREL ND NDL3 Hk' Hb0 Hblk0) Rk' R0).
        + apply (scr_blk_apartDPS st (ac_lb F) LA LBL m (q2, A2, 16400) k' a HP TIN2 (or_introl Hk3) Rk'). cbn. clear - Ro CAPR. lia.
      - assert (Hk'L : In k' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hk'L) as (Q1 & Q2 & Q3 & Q4 & Q5).
        apply PR6; [clear - Rk' Q1 Q4 AH; lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|Ro]].
        + unfold LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. exact (NPV Fs).
        + assert (Hb3 : In blk0 LBL) by (eapply LibRepP.bmap_In; exact Hblk0).
          assert (Hb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          exact (blocks_apart_contraDPS st _ m k' blk0 a HP Hk'L Hb0L
                   (ids_app_apartDPS LA LBL k' blk0 NDAL (In_lib_arena _ _ Hk') Hb3) Rk' R0).
        + apply (scr_blk_apartDPS st (ac_lb F) LA LBL m (q2, A2, 16400) k' a HP TIN2 (or_intror Hk') Rk'). cbn. clear - Ro CAPR. lia.
      - apply PR6; [unfold PDSL_STATICS in *; clear - HS; lia| right; left; split; [unfold PDSL_STATICS in *; clear - HS; lia|]|].
        + unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS in *; clear - HS; lia.
        + intros X. pose proof (XH a X) as XHa. unfold PDSL_STATICS in *. clear - HS XHa AL AH. lia. }
    assert (SR' : LibRepP.slot_rep srep_def srep_inf m6 (LibRepP.bmap (d_blocks d') LBL) HA LA (nth (N.to_nat slot) (pws c) 0) e').
    { unfold LibRepP.slot_rep. subst e'. cbn [h_kind h_p]. split; [reflexivity|].
      split; [apply LibRepP.lr_hp_some_ok; rewrite PWSLn; clear - SB1 SB2 SR1 SR2 SR3 SR4 SR5 AL AH; lia|]. split.
      - exists sblk. split; [exact INsblk|]. rewrite PWSLn. split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; exact SBSZ].
      - subst d'. cbn [sd_h d_blocks]. rewrite PWSLn. exact SREP6. }
    assert (RF : LIBX m6 d' (pws c) LA LBL HA).
    { refine (LibRepP.lu_refile_strm srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame trep_fp trep_t tfp_t
                m m6 d d' (pws c) LA LBL LBL HA (N.to_nat slot) e' [] [] [] st (ac_lb F) LRX SLT' _ _ _ _ _ _ _ _ _ _ ND ND PERM' ZT' HP FRAME SR' _ BLK').
      - left. exists z, ds. rewrite NTHn. reflexivity.
      - subst d'. cbn [sd_h d_h]. rewrite set_nthN_set_nth. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros x [].
      - reflexivity.
      - reflexivity.
      - exact I.
      - left. exists (zr_strm zr), ds'. reflexivity. }
     
    assert (ASTR6 : astr_okS m6).
    { destruct ASTR as (sa & CKA & OKA). exists sa. split; [| exact OKA].
      eapply rpres_rw_cells; [exact PR6| exact CKA| |].
      - replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity).
        right; left. unfold S_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      - replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity).
        intros a Ha X. pose proof (XH a X) as XHa. unfold S_SC_ASTR in Ha. lia. }
     
    cbv beta iota in K.
    apply (K m6 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc6).
    - exact FRM6.
    - exact RCR.
    - exact CONR.
    - split; [clear; unfold zlength; lia| exact OUTR].
    - exact OUTB.
    - unfold MemInvScNL. split; [exact V6|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH6|]. split; [exact SCR6|].
      split; [exact HP6|]. split; [exact C6B|]. split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|].
      split; [exact SYS6|]. split; [exact SB6|]. split; [exact MI6|]. split; [exact ST6'|]. split; [exact AUX6|].
      split; [exact G23| exact ASTR6].
    - exists HA. exact RF.
    - exact CUR6.
    - assert (X : rw_cells psegsS m6 (A2 + 16) [CB (length (zr_output zr)) (to_bytes (zr_output zr))])
        by exact (proj1 (proj1 (Malloc_ifaceP.rw_cells_app psegsS m6 (A2 + 16) [CB (length (zr_output zr)) (to_bytes (zr_output zr))] _) OUT6)).
      pose proof (rw_cells_bytes_at _ _ _ _ X) as Xb. cbn [cells_bytes cbytes app] in Xb.
      rewrite app_nil_r in Xb. exact Xb.
    - exact SCI6.
    - exact SCO6.
    - exact FRC6.
    - exact (presNoneDPS F st LA LBL XL m m6 sp HP AOK XDOM SPL XH PR6).
  Qed.
End DPushSiteProofS.
