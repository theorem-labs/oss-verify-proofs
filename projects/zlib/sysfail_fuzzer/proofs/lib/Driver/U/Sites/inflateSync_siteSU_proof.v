(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate inflateSync_siteSU_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/KEv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ISyncSrepSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import inflateSync_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


 
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres PA_fr_lib PA_minv PA_supd A_closeXP ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
From stdpp Require list.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc KEv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_facts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateCarrier InflateCarrier14 InflateCarReq InflateInvW InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_minv PA_supd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ZHooksD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
Local Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.    



Module LbRm.
  Import stdpp.list.
  Import LibBlkMap USpPres.
  Lemma bptr_eqb_trueS : forall p q : bptr, bptr_eqb p q = true -> p = q.
  Proof.
    intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
    apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
  Qed.
  Lemma bptr_eqb_reflS : forall p, bptr_eqb p p = true.
  Proof. intros [[r o] z]. unfold bptr_eqb, Specification.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.

  Lemma lb_remove_hitS : forall b LB, lb_remove (blk_id b) (b :: LB) = lb_remove (blk_id b) LB.
  Proof.
    intros b LB. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [| reflexivity].
    exfalso. rewrite bptr_eqb_reflS in Y. exact Y.
  Qed.
  Lemma lb_remove_missS : forall b p LB, blk_id b <> p -> lb_remove p (b :: LB) = b :: lb_remove p LB.
  Proof.
    intros b p LB NE. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [reflexivity|].
    exfalso. apply N. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_trueS in E; contradiction| exact I].
  Qed.
  Lemma lb_remove_notinS : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
  Proof.
    intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
    cbn [map In] in H. rewrite lb_remove_missS by (intros E; apply H; left; exact E). f_equal. apply IH. intros H'. apply H. right. exact H'.
  Qed.
  Lemma lb_remove_inS : forall p b LBL, In b LBL -> blk_id b <> p -> In b (lb_remove p LBL).
  Proof.
    intros p b LBL. induction LBL as [|b0 LBL IH]; intros Hb E; [destruct Hb|].
    destruct (bptr_eqb (blk_id b0) p) eqn:E0.
    - apply bptr_eqb_trueS in E0. subst p. rewrite lb_remove_hitS. destruct Hb as [<-|Hb]; [exfalso; apply E; reflexivity| apply IH; assumption].
    - rewrite lb_remove_missS by (intros E'; rewrite E', bptr_eqb_reflS in E0; discriminate). destruct Hb as [<-|Hb]; [left; reflexivity| right; apply IH; assumption].
  Qed.

   
  Lemma lrem_lb_removeP : forall b (bl : list (N * (bptr * Z))) LBL blk,
    lbl_rel bl LBL -> bmap bl LBL b = Some blk -> List.NoDup (map blk_id LBL) -> lrem b bl LBL = lb_remove (blk_id blk) LBL.
  Proof.
    induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm ND; cbn [lbl_rel bmap lrem] in Hr, Hm |- *; try contradiction; try discriminate Hm.
    cbn [map] in ND. inversion ND as [|x l NI ND']; subst.
    destruct (N.eqb_spec i b) as [->|NE].
    - injection Hm as <-. rewrite lb_remove_hitS. symmetry. apply lb_remove_notinS. exact NI.
    - rewrite lb_remove_missS; [f_equal; apply IH; [tauto| exact Hm| exact ND']|].
      intros E. apply NI. rewrite E. apply in_map. eapply bmap_In. exact Hm.
  Qed.

  

  Lemma rpres_hook_oldP : forall LB LBL p sp X m m',
    rpres (LB ++ lb_remove p LBL) sp X m m' ->
    rpres (LB ++ LBL) sp (fun a => X a \/ exists b, In b LBL /\ blk_id b = p /\ blk_addr b <= a < blk_addr b + blk_size b) m m'.
  Proof.
    intros LB LBL p sp X m m' PR a Ha HC NX. apply PR; [exact Ha| | intros Xa; apply NX; left; exact Xa].
    destruct HC as [HC|[HC|(b & Hb & Hr)]]; [left; exact HC| right; left; exact HC|]. right; right.
    apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [exists b; split; [apply in_or_app; left; exact Hb| exact Hr]|].
    destruct (bptr_eqb (blk_id b) p) eqn:E.
    - apply bptr_eqb_trueS in E. exfalso. apply NX. right. exists b. auto.
    - exists b. split; [| exact Hr]. apply in_or_app. right. apply lb_remove_inS; [exact Hb|].
      intros E'. rewrite E', bptr_eqb_reflS in E. discriminate.
  Qed.
End LbRm.



Lemma stk_rpres_up : forall LB SP hi X (m m' : mem), stk psegsUS m SP hi -> USpPres.rpres LB SP X m m' ->
  (forall a, SP <= a < hi -> ~ X a) -> stk psegsUS m' SP hi.
Proof.
  intros LB SP hi X m m' (S0 & S1 & SK) PR NX. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (SK a Ha) as [W (b & Hb)].
  destruct (PR a ltac:(lia) ltac:(left; lia) (NX a Ha)) as [E W'].
  split; [exact (W' W)|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Cells.
 
Lemma isyncU_rw_cells_C8_eq : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in H1, H2.
  rewrite !app_nil_r in H1, H2.
  assert (E : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8 x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8 y).
  { apply List.nth_error_ext. intros i. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le8 x) as Lx.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le_bytes_to_word_le8 x),
    <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le_bytes_to_word_le8 y), E. reflexivity.
Qed.

 
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry. pose proof (isyncU_rw_cells_C8_eq m A _ _ H1 H2) as E.
  apply (f_equal (@bv_unsigned 64)) in E. rewrite !unsigned_lit in E by lia. exact E.
Qed.



Module ZLeafS.
  Import ITree.Exc.
  Lemma tleaf_bind : forall {A B} (t : itree node A) (f : A -> itree node B) r,
    RDriver_facts.tleaf (ITree.bind node t f) r -> exists x, RDriver_facts.tleaf t x /\ RDriver_facts.tleaf (f x) r.
  Proof.
    intros A B t. induction t as [x|n k IH]; intros f r H; cbn [ITree.bind RDriver_facts.tleaf] in H.
    - exists x. split; [reflexivity| exact H].
    - destruct H as (rsp & H). destruct (IH rsp f r H) as (x & H1 & H2). exists x. split; [| exact H2]. exists rsp. exact H1.
  Qed.
  Lemma tleaf_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) y,
    RDriver_facts.tleaf (ebind t f) (Ok y) -> exists x, RDriver_facts.tleaf t (Ok x) /\ RDriver_facts.tleaf (f x) (Ok y).
  Proof.
    intros A B t f y H. unfold ebind in H. destruct (tleaf_bind _ _ _ H) as ([|x] & H1 & H2); cbn in H2; [discriminate H2|].
    exists x. split; assumption.
  Qed.
  Lemma zliftD_leaf : forall {A} (req garb : Z -> Z -> Z) (mz : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (d : DS) s r s',
    RDriver_facts.tleaf (ZHooksD.zliftD raw_malloc raw_free req garb mz d s) (Ok (r, s')) ->
    exists g, mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (fst r, g).
  Proof.
    intros A req garb mz d s r s' H. unfold ZHooksD.zliftD, bindD, getD, mbind, mret in H. cbn [ebind ITree.bind fst snd] in H.
    destruct (mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]| | | ] eqn:E;
      try (unfold unrD, munr in H; cbn in H; discriminate H).
    exists g. unfold bindD, mbind in H.
    destruct (tleaf_ebind _ _ _ H) as ([[u1 d1] s1] & _ & H2). cbn [fst snd] in H2.
    destruct (tleaf_ebind _ _ _ H2) as ([[u2 d2] s2] & _ & H3). cbn [fst snd] in H3.
    unfold retD, mret in H3. cbn in H3. injection H3 as <- _. reflexivity.
  Qed.
End ZLeafS.



Lemma zt_set_self : forall t : DslZlibS.zt, DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t; reflexivity. Qed.

Section ISyncSiteSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawSU librep srep_inf trep tfp hfp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis SREP_INF_CUR : ISyncSrepSU.SREP_INF_CUR_stmt srep_inf.
  Hypothesis SREP_INF_TIN : ISyncSrepSU.SREP_INF_TIN_stmt srep_inf.
  Hypothesis ZSYNC : ZiStmt2DUE.inflateSync_stmtU_e srep_inf.

   
  Lemma forall_blk_remove_R0 : forall (P : N * (bptr * Z) -> Prop) b (bl : list (N * (bptr * Z))), Forall P bl -> Forall P (blk_remove b bl).
  Proof.
    intros P b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
    inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'| constructor; [exact Hx| apply IH; exact H']].
  Qed.
  Lemma ids_ok_blk_remove_R0 : forall b (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (blk_remove b bl) n.
  Proof.
    intros b bl n [FA ND]. split; [apply forall_blk_remove_R0; exact FA|]. rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact ND.
  Qed.
  Lemma ids_ok_fold_R0 : forall fr (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (fold_right blk_remove bl fr) n.
  Proof. induction fr as [|b fr IH]; intros bl n H; cbn [fold_right]; [exact H| apply ids_ok_blk_remove_R0; apply IH; exact H]. Qed.
  Lemma dinv_hook_R0 : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
  Proof.
    intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
    constructor; cbn; try assumption.
    destruct W; constructor; cbn; try assumption; lia.
  Qed.
  Lemma nodup_app_r_R0 : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
  Proof. intros A l1. induction l1 as [|x l1 IH]; intros l2 H; cbn in H; [exact H|]. inversion H; subst. apply IH; assumption. Qed.
  Lemma nodup_map_inj_R0 : forall {A B} (f : A -> B) l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
  Proof.
    intros A B f l. induction l as [|w l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|w' l' NI ND']; subst.
    destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
    - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
    - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
    - apply IH; assumption.
  Qed.

   
  Lemma hs_rel_same_sR : forall (hp : option DslZlibS.zobj -> Z -> Prop) hs cs i e e',
    hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
    h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
    hs_rel hp (set_nth i hs e') cs.
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
    - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
  Qed.

   
  Lemma lrems_perm : forall F (bl : list (N * (bptr * Z))) LBL, lbl_rel bl LBL -> List.NoDup (map fst bl) ->
    exists R, Permutation (R ++ lrems F bl LBL) LBL /\ (forall b blk, In b F -> bmap bl LBL b = Some blk -> In blk R).
  Proof.
    induction F as [|b F IH]; intros bl LBL Hr ND; cbn [lrems].
    - exists []. split; [apply Permutation_refl| intros b blk []].
    - pose proof (lrem_brem_rel b bl LBL Hr) as Hr'. pose proof (NoDup_brem b bl ND) as ND'.
      destruct (IH _ _ Hr' ND') as (R' & P' & IN').
      assert (KEEP : forall b0, b0 <> b -> bmap (brem b bl) (lrem b bl LBL) b0 = bmap bl LBL b0).
      { intros b0 NE. rewrite brem_remove. apply bmap_rem; [exact ND| exact NE| exact Hr]. }
      destruct (bmap bl LBL b) as [blk|] eqn:Eb.
      + exists (blk :: R'). split.
        * cbn [app]. etransitivity; [apply perm_skip; exact P'| exact (lrem_perm b bl LBL blk Hr Eb)].
        * intros b0 blk0 [<-|Hb0] Hm; [rewrite Eb in Hm; injection Hm as <-; left; reflexivity|].
          destruct (N.eq_dec b0 b) as [->|NE]; [rewrite Eb in Hm; injection Hm as <-; left; reflexivity|].
          right. apply (IN' b0 blk0 Hb0). rewrite (KEEP b0 NE). exact Hm.
      + exists R'. split.
        * etransitivity; [exact P'| rewrite (lrem_none b bl LBL Hr Eb); apply Permutation_refl].
        * intros b0 blk0 [<-|Hb0] Hm; [rewrite Eb in Hm; discriminate Hm|].
          destruct (N.eq_dec b0 b) as [->|NE]; [rewrite Eb in Hm; discriminate Hm|].
          apply (IN' b0 blk0 Hb0). rewrite (KEEP b0 NE). exact Hm.
  Qed.
  Lemma lrems_notin : forall F (bl : list (N * (bptr * Z))) LBL b blk, lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup LBL ->
    In b F -> bmap bl LBL b = Some blk -> ~ In blk (lrems F bl LBL).
  Proof.
    intros F bl LBL b blk Hr ND NDL Hb Hm Hin. destruct (lrems_perm F bl LBL Hr ND) as (R & P & IN).
    apply (nodup_app_both R (lrems F bl LBL) blk); [| exact (IN b blk Hb Hm)| exact Hin].
    eapply Permutation_NoDup; [symmetry; exact P| exact NDL].
  Qed.
  Lemma lrems_sub : forall F (bl : list (N * (bptr * Z))) LBL x, lbl_rel bl LBL -> List.NoDup (map fst bl) ->
    In x (lrems F bl LBL) -> In x LBL.
  Proof.
    intros F bl LBL x Hr ND Hin. destruct (lrems_perm F bl LBL Hr ND) as (R & P & _).
    eapply Permutation_in; [exact P| apply in_or_app; right; exact Hin].
  Qed.
   
  Lemma blk_apart_L : forall st (L : list block) m b1 b2 a, RMalloc_iface.RHEAP st L m -> In b1 L -> In b2 L -> b1 <> b2 ->
    blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2).
  Proof.
    intros st L m b1 b2 a HP H1 H2 NE R1 R2.
    assert (NI : blk_id b1 <> blk_id b2).
    { intros E. apply NE. exact (nodup_map_inj_R0 blk_id L b1 b2 (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) H1 H2 E). }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NI); lia.
  Qed.
  Lemma LA_LBL_apart : forall st (LB LA LBL : list block) m b, RMalloc_iface.RHEAP st (LB ++ LA ++ LBL) m -> In b LA -> In b LBL -> False.
  Proof.
    intros st LB LA LBL m b HP H1 H2. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite !map_app in ND. apply nodup_app_r_R0 in ND.
    exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ H1) (in_map _ _ _ H2)).
  Qed.
  Lemma nodup_app_l_S : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1.
  Proof.
    intros A l1. induction l1 as [|x l1 IH]; intros l2 H; [constructor|]. cbn in H. inversion H as [|y l NI ND]; subst.
    constructor; [intros Hx; apply NI; apply in_or_app; left; exact Hx| exact (IH l2 ND)].
  Qed.
  Lemma nodup_flat_map_in : forall {A B} (f : A -> list B) l e, List.NoDup (flat_map f l) -> In e l -> List.NoDup (f e).
  Proof.
    intros A B f l e. induction l as [|x l IH]; intros ND Hin; [destruct Hin|]. cbn [flat_map] in ND.
    destruct Hin as [<-|Hin]; [exact (nodup_app_l_S _ _ ND)| apply IH; [exact (nodup_app_r_R0 _ _ ND)| exact Hin]].
  Qed.
   
  Lemma perm_refile : forall (bl : list (N * (bptr * Z))) (old new I I' fr : list N),
    Permutation (map fst bl) old -> Permutation (new ++ I) (old ++ I') -> Permutation I (fr ++ I') ->
    (forall b, In b fr -> In b old) -> (length fr <= 1)%nat ->
    Permutation (map fst (fold_right blk_remove bl fr)) new.
  Proof.
    intros bl old new I I' fr P0 P1 P2 INF LF.
    destruct fr as [|bw [|bw' fr']]; cbn [fold_right app length] in *; [| | lia].
    - assert (Q : Permutation (new ++ I') (old ++ I')) by (etransitivity; [apply Permutation_app_head; symmetry; exact P2| exact P1]).
      apply Permutation_app_inv_r in Q. etransitivity; [exact P0| symmetry; exact Q].
    - assert (INB : In bw (map fst bl)) by (eapply Permutation_in; [symmetry; exact P0| apply INF; left; reflexivity]).
      destruct (blk_lookup bw bl) as [pq|] eqn:HL; [| exfalso; exact (blk_lookup_none_notin bw bl HL INB)].
      pose proof (blk_lookup_in_fst bw bl pq HL) as P3.
      assert (Q : Permutation ((bw :: new) ++ I') (old ++ I')).
      { etransitivity; [| exact P1]. cbn [app]. etransitivity; [apply Permutation_middle|]. apply Permutation_app_head. symmetry. exact P2. }
      apply Permutation_app_inv_r in Q.
      assert (Q2 : Permutation (bw :: new) (bw :: map fst (blk_remove bw bl))) by (etransitivity; [exact Q| etransitivity; [symmetry; exact P0| exact P3]]).
      apply Permutation_cons_inv in Q2. symmetry. exact Q2.
  Qed.
   
  Lemma in_set_nth_invS {A} : forall (l : list A) i v x, In x (set_nth i l v) -> x = v \/ In x l.
  Proof.
    induction l as [|y l IH]; intros [|i] v x H; cbn in H; [destruct H| destruct H| |].
    - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
  Qed.
  Lemma ztinv_set_infS : forall (d : DS) i eo z st e' z' st',
    ZtInvU.ztinv d -> In eo (d_h d) -> h_p eo = Some (ZO_inf z st) ->
    h_p e' = Some (ZO_inf z' st') -> (is_head st' = is_head st \/ is_head st' = 0) ->
    InflateCarDef.CAR st' -> InflateCarReq.CARq st' -> InflateCarReq.CARw st' ->
    ZtInvU.ztinv (sd_h d (set_nthN i (d_h d) e')).
  Proof.
    intros d i eo z st e' z' st' H INO EO E' HD C Q W.
    pose proof H as (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH & GZ & ER).
    unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW,
      ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP,
      ZtInvU.GZ_SLOT_MODE, ZtInvU.ZT_ERRNO_RANGE in *.
    cbn [sd_h d_h d_t] in *. rewrite set_nthN_set_nth.
    split; [exact HF|]. split; [exact IB|].
    split. { intros e0 z0 ds Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [rewrite E' in Hp; discriminate Hp| exact (DG e0 z0 ds Hin' Hp)]. }
    split. { intros e0 z0 st0 Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [| exact (IH e0 z0 st0 Hin' Hp)].
             rewrite E' in Hp. injection Hp as <- <-. destruct HD as [HD|HD]; [rewrite HD; exact (IH eo z st INO EO)| left; exact HD]. }
    split; [exact IV|].
    split. { intros e0 z0 st0 Hin Hp NZ. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [| exact (FT e0 z0 st0 Hin' Hp NZ)].
             rewrite E' in Hp. injection Hp as <- <-. destruct HD as [HD|HD]; [rewrite HD in *; exact (FT eo z st INO EO NZ)| contradiction]. }
    split. { intros e0 z0 ds Hin Hp NZ. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [rewrite E' in Hp; discriminate Hp| exact (XL e0 z0 ds Hin' Hp NZ)]. }
    split. { split.
             - intros e0 z0 ds Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [rewrite E' in Hp; discriminate Hp| exact (RD e0 z0 ds Hin' Hp)].
             - intros e0 z0 st0 Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [| exact (RI e0 z0 st0 Hin' Hp)].
               rewrite E' in Hp. injection Hp as <- <-. destruct HD as [HD|HD]; [rewrite HD; exact (RI eo z st INO EO)| left; exact HD]. }
    split. { intros e0 z0 st0 Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [| exact (IC e0 z0 st0 Hin' Hp)].
             rewrite E' in Hp. injection Hp as <- <-. exact (conj C (conj Q W)). }
    split; [exact WB|].
    split. { intros e0 z0 ds Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [rewrite E' in Hp; discriminate Hp| exact (DH e0 z0 ds Hin' Hp)]. }
    split. { intros e0 g Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [rewrite E' in Hp; discriminate Hp| exact (GZ e0 g Hin' Hp)]. }
     
    exact ER.
  Qed.

  Theorem inflateSync_siteSU_proof : inflateSync_siteSU_stmt librep hp.
  Proof using LR_ZSTRM LR_SLOT_INF LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ SREP_INF_CUR SREP_INF_TIN ZSYNC.
    unfold inflateSync_siteSU_stmt.
    intros F d st m c slot hnv z ist inp inb x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC DI SLT NTH SIm IBY IBF ILEN CNI CAI ANR X1E FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & STK & AUX & GZ).    
     
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    assert (HPN : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
     
    destruct (LR_SLOT_INF _ _ _ _ _ _ _ _ LR SLT HPN (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & TREP & CLOSE & _).
    pose proof (LR_BLKS _ _ _ _ _ LR) as (PERM0 & LBR).
    pose proof (LR_ZTINV _ _ _ _ _ LR) as ZI.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *.
    assert (SPDR : 0 <= ac_sp F - SU_DS_FRAME < 2^64) by (unfold SU_DS_FRAME in *; lia).
    assert (SPDU : bv_unsigned (wz (ac_sp F - SU_DS_FRAME)) = ac_sp F - SU_DS_FRAME) by (unfold wz; apply unsigned_lit; exact SPDR).
    assert (HP2 : RHEAP st ((ac_lb F ++ LA) ++ LBL) m) by (rewrite <- app_assoc; exact HP).
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (BR1 & BR2 & BR3 & BR4 & BR5).
    assert (WFC : vmc_wf c).
    { clear - REL WF CH HP V BR1 BR2 BR3 BR4 BR5 IB1 IB2 IB3 INB AL AH.
      eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (PA_fr_lib.arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) SCC) as [SI8 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (SCIN : AddrUS.d_sc_in = PDSL_STATICS + 8) by (unfold PDSL_STATICS; lia).
    rewrite SCIN in SIm.
    pose proof (bytes_at_bound _ _ _ _ IBY) as DB. unfold to_bytes in DB. rewrite length_map in DB.
    assert (EINP : inp = A1 + 16).
    {  
      unfold wz in SIm.
      replace (Z_to_bv 64 inp) with (Z_to_bv 64 (inp mod 2^64)) in SIm by (first [apply Z_to_bv_mod64 | symmetry; apply Z_to_bv_mod64]).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ SIm SI8 ltac:(apply Z.mod_pos_bound; lia) ltac:(clear - Z1 Z4 AH; lia)) as E.
      destruct (Z.eq_dec inp (2^64)) as [E2|N2].
      - subst inp. rewrite Z_mod_same_full in E. clear - E Z1. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    subst inp.
    assert (TL1 : In (p1, A1, 8208) (scr_tail LA)).
    { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    set (pv := nthN slot (pws c) 0) in *.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (HLEN : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
    assert (NTH3 : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTH).
    assert (INE : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} (d_h d)) by (rewrite <- NTH3; apply nth_In; lia).
     
    pose proof ZI as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
    destruct (ICAR _ _ _ INE eq_refl) as (CARs & CQs & CWs).
     
    destruct (LR_ZSTRM _ _ _ _ _ _ _ LR SLT HPN ltac:(right; exists z, ist; reflexivity)) as (sp0 & SA & ST0 & INSA & SA16 & SAT).
    fold pv in SA16, SAT.
    assert (INSAL : In (sp0, SA, ST0) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INSA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INSAL) as (SB1 & SB2 & SB3 & SB4 & SB5). cbn in SB1, SB2, SB3, SB4, SB5.
    pose proof (proj2 (di_ids _ DI)) as ND3.
    pose proof (scr_facts_of st (ac_lb F) LA LBL [(A1 + 16, A1 + 8208)] m HP
                  ltac:(intros iv [<-|[]]; exists (p1, A1, 8208); split; [exact TL1| cbn; clear - Z1 Z4; lia])) as SF.
    set (nst := zlength inb) in *.
    assert (NR : 0 <= nst <= 8192) by (subst nst; zlen; lia).
    assert (INAP : forall a, A1 + 16 <= a < A1 + 16 + nst -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
    { intros a Ha. split.
      - intros Fs. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) (sp0, SA, ST0) (or_introl eq_refl) INSAL
                    (lib_arena_not_tail st (ac_lb F) LA LBL m (sp0, SA, ST0) HP INSA)) as [X|X];
          cbn [fst snd blk_addr blk_size] in X; clear - X Ha Fs SA16 SAT NR; lia.
      - intros (b0 & blk0 & Hb0 & Hblk0 & R0).
        assert (INb : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) blk0 (or_introl eq_refl) INb
                    (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP (bmap_In _ _ _ _ Hblk0))) as [X|X];
          cbn [fst snd] in X; clear - X Ha R0 NR; lia. }
    destruct (SREP_INF_CUR _ _ _ _ _ _ SREP) as (no & ao & CNO & CAO).
     
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      eapply (ZSYNC d st (ac_lb F ++ LA) LBL HA m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv)
        (errv := Z_to_bv 64 (zt_errno (d_t d))) (z := z) (ist := ist) (inb := inb) (inp := A1 + 16)
        (no := bv_unsigned no) (ao := bv_unsigned ao).
      - unfold ZiStmt2DU.zi_hook_pre. rewrite SPDU.
        split; [exact HP2|]. split; [exact LBR|]. split; [exact AEF|].
        split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
        split; [exact (proj1 (Frame.stk_split psegsUS m (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) STK ltac:(unfold SU_DS_FRAME in *; lia)))|].
        split; [exact CE|]. split; [unfold ZiStmtDU.ZI_STACK_U; unfold SU_DS_FRAME in *; lia|].
        split; [unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|]. split; [exact AB47|].
        split; [unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia|].
        split; [reflexivity|]. split; [exact X1E|]. split; [exact FRM|].
        split; [exact (vw_sched32 _ WF)|]. split; [pose proof (vw_alloc_n _ WF); lia|].
        split; [unfold ZiStmt2DU.ZI2_TICKS; unfold ZIS_TICKS_SU in ANR; lia|]. split; [exact (vw_cfg _ WF)|].
        exact (di_ids _ DI).
      - exact CB.
      - exact SREP.
      - exact CQs.
      - exact CWs.
      - exact (proj1 (InflateCarrier.car_wcl_bits _ CARs)).
      - exact (proj2 (InflateCarrier.car_wcl_bits _ CARs)).
      - unfold ZiStmtDU.ZSTRM_SIZE'. clear - SAT SB1 SB2 SB3 SB4 SB5 CE ALO AAB AL AH. unfold SU_DS_FRAME, SU_TR_FRAME in *. lia.
      - exists (sp0, SA, ST0).
        split; [first [ apply in_or_app; left; apply in_or_app; right; apply In_lib_arena; exact INSA
                      | apply in_or_app; right; apply In_lib_arena; exact INSA ]|].
        unfold ZiStmtDU.ZSTRM_SIZE'. cbn. lia.
      - unfold ZiStmt2DU.zi_cursors. rewrite !Z_to_bv_bv_unsigned. unfold wz in CNI, CAI.
        split; [exact CNI|]. split; [exact CAI|]. split; [exact CNO| exact CAO].
      - exact IBY.
      - exact IBF.
      - fold nst. lia.
      - fold nst. exact INAP.
      - fold nst. rewrite SPDU. right; right. exists (p1, A1, 8208).
        split; [first [ apply in_or_app; left; apply in_or_app; right; exact (In_scr_tail _ _ TL1)
                      | apply in_or_app; right; exact (In_scr_tail _ _ TL1) ]| cbn; lia].
      -  
        fold nst. clear - Z1 Z2 Z3 Z4 Z5 NR CE ALO AAB AL AH. unfold SU_DS_FRAME, SU_TR_FRAME in *. lia. }
    cbv beta. intros [[ist' zr] d'] st' ms5 [PO5 LEAF5]. cbv beta iota in PO5.
     
    destruct (ZLeafS.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
    pose proof (ZtKeepQ.isync14_head _ _ _ _ _ _ _ _ _ EZL5) as HD5.
    pose proof (InflateCarrier14.car_sync14 _ _ _ _ _ _ _ _ EZL5 CARs CQs CWs) as CS5.
    pose proof (InflateCarrier14.carw_sync14 _ _ _ _ _ _ _ _ EZL5 CWs) as WS5.
    clear EZL5 LEAF5.
    unfold ZiStmt2DUE.zi_hook_post_e in PO5.
    destruct PO5 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FRR5 & fc5 & m5 & nbl & NL & frl & LBL'
                     & -> & CB5 & FRM5 & RCR & ED' & AN5 & NBF & NBND & LNB & LRL' & LFR & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5
                     & AUX5 & PR5 & PP5).
    destruct PP5 as (-> & EFR & PERM5 & SREP5 & CONS & CUR5 & CQ5).
    destruct NL as [|b0 NL]; [| destruct LNB]. cbn [app] in HP5, ED', SREP5.
    fold nst in CONS, CUR5.
    remember (d_alloc_n d') as n5 eqn:EN5. subst d'.
    set (bl5 := fold_right blk_remove (d_blocks d) frl) in *.
    set (d5h := sd_alloc_n (sd_blocks d bl5) n5) in *.
    rewrite SPDU in ST5, PR5.
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
    destruct (SREP_INF_TIN _ _ _ _ _ _ SREP5) as (TIN6 & TINR).
    pose proof CUR5 as (_ & AI5 & _ & _).
     
    set (XL := fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) in *.
    assert (XDOM : libdom LA LBL XL).
    { intros a [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists (sp0, SA, ST0). split; [exact INSA|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. cbn. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (NDLid : List.NoDup (map blk_id LBL)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as X. rewrite !map_app in X.
      apply nodup_app_r_R0 in X. apply nodup_app_r_R0 in X. exact X. }
    assert (NDL : List.NoDup LBL) by exact (NoDup_map_inv _ _ NDLid).
     
    assert (PR36 : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) XL m m5).
    { destruct frl as [|bw [|bw' fr']]; [| | destruct LFR].
      - rewrite LFR in PR5. eapply rpres_weaken; [exact PR5| lia| intros b Hb; rewrite <- app_assoc; exact Hb| intros a Xa; exact Xa].
      - destruct LFR as (blk & B1 & E1). rewrite E1 in PR5.
        pose proof (LbRm.rpres_hook_oldP (ac_lb F ++ LA) LBL (blk_id blk) _ _ _ _ PR5) as PO.
        eapply rpres_weaken; [exact PO| lia| intros b Hb; rewrite <- app_assoc; exact Hb|].
        intros a [Xa|(b & Hb & Eb & Rb)]; [exact Xa|]. right.
        assert (Hblk : In blk LBL) by (eapply bmap_In; exact B1).
        pose proof (nodup_map_inj_R0 blk_id LBL b blk NDLid Hb Hblk Eb) as ->.
        exists bw, blk. split; [| split; [exact B1| exact Rb]].
        eapply Permutation_in; [symmetry; exact PERM5| left; reflexivity]. }
     
    assert (INCL : incl frl (inf_blks ist)).
    { intros x Hx. rewrite EFR in Hx. unfold inf_blks.
      destruct (is_window_blk ist) as [bw|]; [destruct (is_window_blk ist') as [bw'|]|]; cbn [In oblk] in Hx |- *.
      - destruct Hx.
      - destruct Hx as [<-|[]]. right. left. reflexivity.
      - destruct Hx. }
    assert (LF1 : (length frl <= 1)%nat) by (destruct frl as [|bw [|bw' fr']]; cbn; [lia| lia| destruct LFR]).
    assert (BL5 : bl5 = brems frl (d_blocks d)).
    { subst bl5. destruct frl as [|bw [|bw' fr']]; cbn [fold_right brems]; [reflexivity| rewrite brem_remove; reflexivity| destruct LFR]. }
    assert (LBL5 : LBL' = lrems frl (d_blocks d) LBL).
    { destruct frl as [|bw [|bw' fr']]; [exact LFR| | destruct LFR].
      destruct LFR as (blk & B1 & ->). cbn [lrems]. symmetry. exact (LbRm.lrem_lb_removeP bw (d_blocks d) LBL blk LBR B1 NDLid). }
    assert (NDINF : List.NoDup (inf_blks ist)).
    { assert (X : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PERM0| exact ND3]).
      exact (nodup_flat_map_in (fun e => obj_blks (h_p e)) (d_h d) _ X INE). }
    assert (NFR : forall b, In b (inf_blks ist') -> ~ In b frl).
    { intros b Hb Hf. assert (X : List.NoDup (frl ++ inf_blks ist')) by (eapply Permutation_NoDup; [exact PERM5| exact NDINF]).
      exact (nodup_app_both _ _ b X Hf Hb). }
    assert (INFS : forall b, In b (inf_blks ist') -> In b (inf_blks ist)).
    { intros b Hb. eapply Permutation_in; [symmetry; exact PERM5| apply in_or_app; right; exact Hb]. }
     
    assert (LR6 : librep m5 d5a (pws c) LA LBL').
    { eapply (CLOSE m5 d5a LBL' (zr_strm zr) ist' (zt_sys (d_t d)) (zt_errno (d_t d)) frl [] []).
      - subst d5a d5h e1. cbn [sd_h sd_alloc_n sd_blocks d_h]. rewrite NTH. reflexivity.
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_t]. symmetry. apply zt_set_self.
      - subst d5a d5h. reflexivity.
      - exact INCL.
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks app]. exact BL5.
      - exact LBL5.
      - exact I.
      - exact ND3.
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks]. exact (proj2 (ids_ok_fold_R0 frl _ _ (di_ids _ DI))).
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks d_h].
        apply (perm_refile (d_blocks d) (slots_blks (d_h d)) _ (inf_blks ist) (inf_blks ist') frl PERM0); [| exact PERM5| | exact LF1].
        + pose proof (slots_blks_set_nthN (d_h d) slot e1 ltac:(lia)) as SBP. rewrite NTH in SBP. subst e1. cbn [h_p obj_blks] in SBP. exact SBP.
        + intros b Hb. unfold slots_blks. apply in_flat_map. exists {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}.
          split; [exact INE| cbn [h_p obj_blks]; apply INCL; exact Hb].
      - subst d5a d5h. apply (ztinv_set_infS _ slot _ z ist e1 (zr_strm zr) ist' ZI INE eq_refl); [subst e1; reflexivity| exact HD5| exact CS5| exact CQ5| exact WS5].
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks]. exact SREP5.
      -  
        intros a [(b & Hb & Rb)|[((b & Hb & Rb) & NS)|HS]].
        + assert (HbL : In b LBL) by exact (lrems_sub _ _ _ _ LBR ND3 Hb).
          assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbA) as (R1 & R2 & R3 & R4 & R5).
          refine (proj1 (PR36 a _ _ _)); [clear - R1 R3 R4 Rb AH; lia| right; right; exists b; split; [exact HbA| exact Rb]|].
          intros [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
          * unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs.
            assert (NE : b <> (sp0, SA, ST0)) by (intros ->; exact (LA_LBL_apart _ _ _ _ _ _ HP (In_lib_arena _ _ INSA) HbL)).
            apply (blk_apart_L _ _ _ _ _ a HP HbA INSAL NE Rb). cbn. first [solve [clear - Xs SA16 SAT; lia] | lia].
          * assert (Hblk0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
            assert (NE : b <> blk0) by (intros ->; exact (lrems_notin _ _ _ _ _ LBR ND3 NDL Hb0 Hblk0 Hb)).
            exact (blk_apart_L _ _ _ _ _ a HP HbA Hblk0L NE Rb R0).
        + assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbA) as (R1 & R2 & R3 & R4 & R5).
          refine (proj1 (PR36 a _ _ _)); [clear - R1 R3 R4 Rb AH; lia| right; right; exists b; split; [exact HbA| exact Rb]|].
          intros [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
          * unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. exact (NS Xs).
          * assert (Hblk0' : In blk0 LBL) by (eapply bmap_In; exact Hblk0).
            assert (Hblk0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hblk0').
            assert (NE : b <> blk0) by (intros ->; exact (LA_LBL_apart _ _ _ _ _ _ HP (In_lib_arena _ _ Hb) Hblk0')).
            exact (blk_apart_L _ _ _ _ _ a HP HbA Hblk0L NE Rb R0).
        + refine (proj1 (PR36 a _ _ _)).
          * unfold PDSL_STATICS in HS. lia.
          * right; left. unfold PDSL_STATICS in HS. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
          * intros Xa. pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a Xa) as [_ XH]. unfold PDSL_STATICS in HS. lia.
      -  
        intros a b k Hb Hk Rk.
        assert (Hb0 : In b (inf_blks ist)) by exact (INFS b Hb).
        assert (Ek : bmap (d_blocks d) LBL b = Some k).
        { subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks] in Hk. rewrite BL5, LBL5 in Hk.
          rewrite (bmap_rems frl (d_blocks d) LBL b ND3 (NFR b Hb) LBR) in Hk. exact Hk. }
        assert (HkL : In k LBL) by (eapply bmap_In; exact Ek).
        assert (HkA : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HkL).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HkA) as (R1 & R2 & R3 & R4 & R5).
        split; [| split].
        + intros (b2 & Hb2 & Rb2).
          assert (Hb2L : In b2 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact (lrems_sub _ _ _ _ LBR ND3 Hb2)).
          assert (NE : k <> b2) by (intros <-; exact (lrems_notin _ _ _ _ _ LBR ND3 NDL Hb0 Ek Hb2)).
          exact (blk_apart_L _ _ _ _ _ a HP HkA Hb2L NE Rk Rb2).
        + intros (b2 & Hb2 & Rb2).
          assert (Hb2L : In b2 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb2).
          assert (NE : k <> b2) by (intros <-; exact (LA_LBL_apart _ _ _ _ _ _ HP (In_lib_arena _ _ Hb2) HkL)).
          exact (blk_apart_L _ _ _ _ _ a HP HkA Hb2L NE Rk Rb2).
        + intros HS. unfold PDSL_STATICS in HS. lia. }
     
    assert (STU : stk psegsUS m (ac_sp F - SU_DS_FRAME) (ac_sp F))
      by exact (proj2 (Frame.stk_split psegsUS m (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) STK ltac:(unfold SU_DS_FRAME in *; lia))).
    assert (ST6 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { assert (STU5 : stk psegsUS m5 (ac_sp F - SU_DS_FRAME) (ac_sp F)).
      { eapply stk_rpres_up; [exact STU| exact PR36|]. intros a Ha Xa.
        pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a Xa) as [XH _]. unfold SU_DS_FRAME in *. lia. }
      exact (Frame.stk_merge psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST5 STU5 ltac:(unfold SU_DS_FRAME in *; lia)). }
    assert (V6 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR36| exact V| left; unfold SU_V_OFF, SU_DS_FRAME; lia|].
      intros a Ha Xa. pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a Xa) as [XH _]. unfold SU_V_OFF, SU_DS_FRAME in *. lia. }
    assert (DI5h : dinv d5h).
    { subst d5h. cbn [d_alloc_n sd_alloc_n] in AN5. apply dinv_hook_R0; [exact DI| | unfold ZiStmt2DU.ZI2_TICKS in AN5; unfold ZIS_TICKS_SU in ANR; lia].
      subst bl5. apply ids_ok_fold_R0. eapply ids_ok_mono; [exact (di_ids _ DI)| lia]. }
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF) as VH. rewrite Forall_forall in VH. specialize (VH _ INE). cbn in VH. lia. }
    assert (DI5a : dinv d5a).
    { subst d5a. pose proof (vw_h_len _ (di_wf _ DI5h)) as Hlen.
       
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_set_h;
        [exact DI5h| rewrite length_set_nthN; exact Hlen| | |].
      - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ DI5h))| subst e1; cbn; unfold K_INF; lia].
      - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ DI5h)| subst e1; cbn; unfold K_INF; intros; lia].
      - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ DI5h)| intros bs [E|E]; subst e1; cbn in E; discriminate E]. }
    assert (WF5a : vm_wf d5a) by exact (di_wf _ DI5a).
    assert (REL5a : vm_rel hp (ac_pay F) (ac_cfg F) d5a c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5a. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_sR; [exact HSR| rewrite HLEN; exact SLT'| subst d5h; cbn; exact NTH3| reflexivity| reflexivity|].
      intros pv0 Hp R64. subst e1. cbn [h_p] in Hp |- *. apply LR_HP_SOME. split; [exact (LR_HP_NZ _ _ Hp)| lia]. }
     
    assert (G23 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d5a) h_empty) = Some (ZO_gz g) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d5a) g).
    { intros i g Hi Hg.
      assert (ES : d_steps d5a = d_steps d) by (subst d5a d5h; reflexivity). rewrite ES.
      assert (EH : d_h d5a = set_nthN slot (d_h d) e1) by (subst d5a d5h; reflexivity). rewrite EH in Hg.
      rewrite nthN_nth, set_nthN_set_nth in Hg.
      destruct (Nat.lt_ge_cases (N.to_nat i) (length (set_nth (N.to_nat slot) (d_h d) e1))) as [LT|GE].
      2: { rewrite nth_overflow in Hg by exact GE. unfold h_empty in Hg. cbn in Hg. discriminate Hg. }
      assert (IN : In (nth (N.to_nat i) (set_nth (N.to_nat slot) (d_h d) e1) h_empty) (set_nth (N.to_nat slot) (d_h d) e1))
        by (apply nth_In; exact LT).
      destruct (in_set_nth_invS _ _ _ _ IN) as [EQ|IN'].
      - rewrite EQ in Hg. subst e1. cbn [h_p] in Hg. discriminate Hg.
      - destruct (In_nth _ _ h_empty IN') as (j & Hj & Ej).
        pose proof (vw_h_len _ (di_wf _ DI)) as HL.
        apply (GZ (N.of_nat j) g); [lia|].
        rewrite nthN_nth, Nat2N.id, Ej. exact Hg. }
    assert (MC6 : MemInvSUc librep hp F d5a st' m5 c).
    { assert (PRX : rpres (ac_lb F ++ LA ++ LBL') (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XL) m m5).
      { eapply rpres_weaken; [exact PR5| lia| intros b Hb; rewrite <- app_assoc; exact Hb| intros a X; left; right; exact X]. }
      eapply (A_closeXP.minvc_close_hookX librep hp F d d5a st st' m m5 XL c c LA LBL LBL' LBL' (ac_sp F - SU_DS_FRAME));
        [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PRX | exact XDOM | exact MI5 | exact ST6 | exact SO5
        | rewrite app_assoc; exact HP5 | exact CB5 | exact AEF5 | exact ERR5 | exact AUX5 | exact LR6 | exact V6 | exact REL5a | exact WF5a
        | reflexivity | | | | | first [ exact G23 | split; [ exact G23 | exact ASTRm ] ] ]; subst d5a d5h; reflexivity. }
    assert (PS6 : presSU F (winVSU F) m m5).
    { assert (PRC : rpres (ac_lb F ++ LA ++ LBL') (ac_sp F - SU_DS_FRAME) (fun a => XL a \/ A_closeXP.hook_XP a) m m5).
      { eapply rpres_weaken; [exact PR5| lia| intros b Hb; rewrite <- app_assoc; exact Hb| intros a X; left; exact X]. }
      pose proof (A_closeXP.presSU_callX F st LA LBL LBL' XL m m5 HP AOK PRC XDOM) as PS0.
      intros a Ha HC. apply PS0; [exact Ha|]. unfold pclientSU in *. destruct HC as [[H1 _]|HC]; [left; split; [exact H1| intros []]| right; exact HC]. }
     
    exists u0, u1, u2, k1, k2, k3, k4, k5, k6, k7, u3, u4, u5, u6, FRR5, fc5, m5, frl.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [subst d5h; reflexivity|].
    split; [subst d5h; cbn; unfold ZiStmt2DU.ZI2_TICKS, ZIS_TICKS_SU in *; lia|].
    split; [destruct frl as [|bw [|bw' fr']]; cbn; [lia| lia| destruct LFR]|].
    split; [exact MC6|]. split; [exact PS6|]. split; [exact CONS|].
    split; [unfold wz; exact AI5|].
    split; [unfold wz; exact TIN6| exact TINR].
  Qed.
End ISyncSiteSUProof.
