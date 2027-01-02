(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Export ZdEndStmtAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation hb_ids := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids.
#[local] Abbreviation lb_remove := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.


Section KitS.
  Context {rc : runConstT}.

  Lemma implMDA_getDS : forall {A} RNG (f : DS -> MDA A) (d : DS) s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros A RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma implMDA_modify_retS : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
    evtF psegsAUS RNG (Q (b, f d) s RNG) ms ->
    implMDA RNG (bindD (DslPrimD.modify f) (fun _ => DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms H. unfold bindD, DslPrimD.modify, modifyD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
  Qed.

  Lemma implMDA_liftP_bindS : forall {A B} RNG (ma : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A)
      (f : A -> MDA B) (d : DS) s (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a d) s' Q ms') ->
    implMDA RNG (bindD (liftP ma) f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.
End KitS.

Lemma sd_alloc_n_selfAS : forall (d : DS) X, sd_alloc_n (sd_blocks d X) (d_alloc_n d) = sd_blocks d X.
Proof. intros [] X; reflexivity. Qed.

Lemma deflateEnd_runA : forall (req garb : Z -> Z -> Z) ds zc (g : zghost), Deflate.deflateStateCheck ds = false ->
  Deflate.deflateEnd_m (hooksD req garb) ds zc g
  = Prog.MRet (zret0 (zc_strm zc) (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK),
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZLogFacts.dend_frees ds ++ zg_log g)).
Proof.
  intros req garb ds zc g C. unfold Deflate.deflateEnd_m. rewrite C.
  unfold Deflate.deflateEnd_core, Deflate.try_free, ZLogFacts.dend_frees, ZLogFacts.ofree.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma rev_dend_freesA : forall ds, rev (ZLogFacts.dend_frees ds) = map ZF (de_freesA ds).
Proof.
  intros ds. unfold ZLogFacts.dend_frees, de_freesA, ZLogFacts.ofree, oblkA.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma bmapA_lookup : forall bl LBL b blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  blk_lookup b bl = Some (fst (fst blk), ab3_size blk).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *; try discriminate H; try contradiction.
  destruct Hr as (E1 & E2 & Hr). destruct (i =? b)%N; [injection H as <-; rewrite E1, E2; reflexivity|].
  exact (IH LBL b blk Hr H).
Qed.

Lemma lremA_split : forall bl LBL b blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  exists L1 L2, LBL = L1 ++ blk :: L2 /\ lremA b bl LBL = L1 ++ L2.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *; try discriminate H; try contradiction.
  destruct Hr as (_ & _ & Hr). destruct (i =? b)%N.
  - injection H as <-. exists [], LBL. split; reflexivity.
  - destruct (IH LBL b blk Hr H) as (L1 & L2 & E1 & E2). exists (blk0 :: L1), L2. rewrite E2, E1. split; reflexivity.
Qed.

Lemma filter_notin_idA : forall p (LB : list ablock),
  ~ In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids LB) -> filter (fun b => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p))) LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [filter]. destruct b as [[q|c] a n]; cbn.
  - destruct (N.eqb_spec q p) as [E|NE]; cbn.
    + exfalso. apply H. cbn. left. exact E.
    + f_equal. apply IH. intros X. apply H. cbn. right. exact X.
  - f_equal. apply IH. intros X. apply H. cbn. exact X.
Qed.

Lemma filter_app_idA : forall p (L1 L2 : list ablock),
  filter (fun b => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p))) (L1 ++ L2) = filter (fun b => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p))) L1 ++ filter (fun b => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p))) L2.
Proof.
  intros p L1 L2. induction L1 as [|a L1 IH]; [reflexivity|].
  cbn [app]. destruct a as [[q|c] a0 n]; cbn; try (destruct (N.eqb_spec q p) as [E|NE]; cbn);
    repeat match goal with |- context [decide ?P] => destruct (decide P) as [?|?] end;
    try contradiction;
    first [exact IH | (cbn [app]; f_equal; exact IH) | (exfalso; tauto)].
Qed.

Lemma lb_remove_midA : forall p (L1 L2 : list ablk3) A t (FK : list ablock),
  List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map to_ablock (L1 ++ (p, A, t) :: L2) ++ FK)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p (map to_ablock (L1 ++ (p, A, t) :: L2) ++ FK) = map to_ablock (L1 ++ L2) ++ FK.
Proof.
  intros p L1 L2 A t FK ND. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove.
  rewrite !map_app in *. cbn [map] in *. rewrite <- !app_assoc in *. cbn [app] in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in ND. rewrite !flat_map_app in ND.
  cbn [flat_map to_ablock fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind app] in ND.
  pose proof (List.NoDup_remove_2 _ _ _ ND) as NI. rewrite in_app_iff in NI.
  assert (HD : forall l : list ablock, filter (fun b => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p))) (to_ablock (p, A, t) :: l) = filter (fun b => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p))) l).
  { intros l. cbn. rewrite N.eqb_refl. cbn.
    repeat match goal with |- context [decide ?P] => destruct (decide P) as [?|?] end;
      first [reflexivity | contradiction | (exfalso; tauto)]. }
  rewrite filter_app_idA, HD.
  rewrite !filter_notin_idA; [reflexivity| |].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids. intros X. apply NI. right. exact X.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids. intros X. apply NI. left. exact X.
Qed.

Lemma lb_remove_lremA : forall bl LBL b blk (LO : list ablk3) (FK : list ablock),
  lbl_relA bl LBL -> bmapA bl LBL b = Some blk -> List.NoDup (hb_ids (map to_ablock (LO ++ LBL) ++ FK)) ->
  lb_remove (fst (fst blk)) (map to_ablock (LO ++ LBL) ++ FK) = map to_ablock (LO ++ lremA b bl LBL) ++ FK.
Proof.
  intros bl LBL b blk LO FK Hr H ND.
  destruct (lremA_split bl LBL b blk Hr H) as (L1 & L2 & E1 & E2). rewrite E2. subst LBL.
  destruct blk as [[p A] t]. cbn [fst].
  rewrite app_assoc in ND |- *. rewrite app_assoc.
  exact (lb_remove_midA p (LO ++ L1) L2 A t FK ND).
Qed.

Lemma lbl_relA_remove : forall b bl LBL, lbl_relA bl LBL -> lbl_relA (blk_remove b bl) (lremA b bl LBL).
Proof. intros. apply LibRepAP.lbl_relA_rem. assumption. Qed.

Lemma NoDup_blk_remove : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) ->
  List.NoDup (map fst (blk_remove b bl)).
Proof. intros b bl ND. rewrite <- LibRepAP.bremA_remove. apply LibRepAP.NoDup_bremA. exact ND. Qed.

Section Kit.
  Context {rc : runConstT}.

  Lemma implMDA_modify_then : forall {B} RNG (f : DS -> DS) (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt (f d)) s Q ms -> implMDA RNG (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B RNG f X d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma aunw_lowA : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp + 16 < al_top L ->
    In [PC; bv_unsigned ra] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra [].
  Proof.
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 R. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw.
    left. split; [exact Hsp|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop; lia|].
    split; [cbn; lia|]. split; [exact U2| exact R].
  Qed.
End Kit.
