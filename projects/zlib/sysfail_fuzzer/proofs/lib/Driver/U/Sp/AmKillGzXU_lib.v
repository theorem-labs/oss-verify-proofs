(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AmKillGzXU_lib to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS LibBlkMap GzBoundS ZliftBremsS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells KitFacts DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseHinvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Lemma nthN_set_orK : forall {A} (l : list A) (i j : N) (v d : A),
  nthN j (set_nthN i l v) d = v \/ nthN j (set_nthN i l v) d = nthN j l d.
Proof.
  intros A l. induction l as [|x t IH]; intros i j v d; cbn [set_nthN nthN]; [right; reflexivity|].
  destruct (i =? 0)%N; cbn [nthN]; destruct (j =? 0)%N; auto.
Qed.


Lemma gz23_hclr : forall (d : DS) (i : N),
  (forall j g, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) ->
  forall j g, (j < 16)%N -> h_p (nthN j (d_h (hclr i d)) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps (hclr i d)) g.
Proof.
  intros d i GZ j g Hj Hp. unfold hclr in *. cbn [d_h d_steps sd_h] in Hp |- *.
  destruct (nthN_set_orK (d_h d) i j h_empty h_empty) as [E|E]; rewrite E in Hp; [discriminate Hp| exact (GZ j g Hj Hp)].
Qed.




Lemma nodup_app_rK : forall {B} (l1 l2 : list B), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros B l1. induction l1 as [|a l1 IH]; intros l2 ND; cbn in *; [exact ND|].
  inversion ND as [|y ys NI ND' HY]; subst. exact (IH l2 ND').
Qed.

Lemma nodup_map_injK : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; cbn in *; [contradiction|].
  inversion ND as [|z zs NI ND' HZ]; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.


Lemma nodup_flat_map_inK : forall {A B} (f : A -> list B) (l : list A) x, List.NoDup (flat_map f l) -> In x l ->
  List.NoDup (f x).
Proof.
  intros A B f l x. induction l as [|a l IH]; intros ND Hin; [destruct Hin|]. cbn in ND.
  destruct Hin as [<-|H]; [exact (NoDup_app_remove_r _ _ ND)| exact (IH (NoDup_app_remove_l _ _ ND) H)].
Qed.

Lemma in_set_nthNK : forall {A} (n : N) (l : list A) (v x : A), In x (set_nthN n l v) -> In x l \/ x = v.
Proof.
  intros A n l. revert n. induction l as [|y l IH]; intros n v x H; cbn in H; [destruct H|].
  destruct (n =? 0)%N; destruct H as [H|H].
  - right. symmetry. exact H.
  - left. right. exact H.
  - left. left. exact H.
  - destruct (IH _ _ _ H) as [H'|H']; [left; right; exact H'| right; exact H'].
Qed.


Lemma ztinv_clearK : forall (d d' : DS) i s e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> d_h d' = set_nthN i (d_h d) h_empty ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e ->
  (GzRdErrno.erange (DslZlibS.zt_errno (d_t d)) -> GzRdErrno.erange e) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d'.
Proof.
  intros d d' i s e ZI EH ET HE.
  destruct ZI as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12).
  lazymatch type of I12 with _ /\ _ => destruct I12 as [I12 ER0] | _ => idtac end.
  assert (EHd : forall x, In x (d_h d') -> In x (d_h d) \/ x = h_empty)
    by (intros x Hx; rewrite EH in Hx; exact (in_set_nthNK _ _ _ _ Hx)).
  assert (TH : DslZlibS.zt_heads (d_t d') = DslZlibS.zt_heads (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TI : DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TN : DslZlibS.zt_next_hid (d_t d') = DslZlibS.zt_next_hid (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TIH : DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TW : DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv. split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split]]]]]]]]]].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HDR_IDS_FRESH in *. rewrite TH, TN. exact I1.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IBUF_IDS in *. rewrite TI, TH. exact I2.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_NUL in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I3 x z ds Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_IDS in *. rewrite TH. intros x z st Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I4 x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IHDR_VIEW in *. rewrite TIH, TI. exact I5.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_FIT in *. rewrite TH. intros x z st Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I6 x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_XLEN in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I7 x z ds Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HEAD_ROLES in *. rewrite TI. destruct I8 as [I8a I8b]. split.
    + intros x z ds Hx Hp. destruct (EHd x Hx) as [Hy| ->]; [exact (I8a x z ds Hy Hp)| discriminate Hp].
    + intros x z st Hx Hp. destruct (EHd x Hx) as [Hy| ->]; [exact (I8b x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_CAR in *. intros x z st Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I9 x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.WIN_BYTES in *. rewrite TW. exact I10.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_HDRP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I11 x z ds Hy Hp)| discriminate Hp].
  - lazymatch goal with |- _ /\ _ => split; [| red; rewrite ET; exact (HE ER0)] | |- _ => idtac end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE in *. intros x g Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I12 x g Hy Hp)| discriminate Hp].
Qed.


Lemma lbl_rel_idsK : forall bl (A B : list block), LibBlkMap.lbl_rel bl A -> LibBlkMap.lbl_rel bl B ->
  map blk_id A = map blk_id B.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|x A] [|y B] HA HB; cbn [LibBlkMap.lbl_rel map] in HA, HB |- *;
    try contradiction; try reflexivity.
  destruct HA as (E1 & _ & HA'). destruct HB as (E2 & _ & HB'). f_equal; [congruence| exact (IH A B HA' HB')].
Qed.

Lemma in_lremK : forall b bl (LBL : list block) k, In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  intros b. induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn [LibBlkMap.lrem] in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH _ _ H)].
Qed.

Lemma in_lremsK : forall F bl (LBL : list block) k, In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|].
  exact (in_lremK b bl LBL k (IH _ _ _ H)).
Qed.

Lemma nodup_lremK : forall b bl (LBL : list block), LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL R ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL blk R E) as P.
    pose proof (Permutation_NoDup (Permutation_sym (Permutation_map blk_id P)) ND) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. exact (proj2 N1).
  - rewrite (LibBlkMap.lrem_none b bl LBL R E). exact ND.
Qed.

Lemma lrems_notK : forall F bl (LBL : list block) k b, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In k (LibBlkMap.lrems F bl LBL) -> In b F -> LibBlkMap.bmap bl LBL b <> Some k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k b R NF NL Hk Hb BM; [destruct Hb|].
  cbn [LibBlkMap.lrems] in Hk. destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b0 bl LBL k R BM) as P.
    pose proof (Permutation_NoDup (Permutation_sym (Permutation_map blk_id P)) NL) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. destruct N1 as [NI _].
    apply NI. apply in_map. exact (in_lremsK F (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k Hk).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k b (LibBlkMap.lrem_brem_rel b0 bl LBL R)
             (LibBlkMap.NoDup_brem b0 bl NF) (nodup_lremK b0 bl LBL R NL) Hk Hb).
    rewrite LibBlkMap.brem_remove. rewrite (LibBlkMap.bmap_rem b0 bl LBL b NF NE R). exact BM.
Qed.

Lemma incl_ids_eqK : forall (A B : list block), map blk_id A = map blk_id B -> List.NoDup (map blk_id B) ->
  (forall k, In k A -> In k B) -> A = B.
Proof.
  intros A B E ND I.
  assert (L : length A = length B) by (rewrite <- (length_map blk_id A), <- (length_map blk_id B), E; reflexivity).
  destruct A as [|a0 A0]; [destruct B; [reflexivity| cbn in L; discriminate L]|].
  apply (nth_ext (a0 :: A0) B a0 a0 L). intros n Hn.
  assert (IA : In (nth n (a0 :: A0) a0) B) by (apply I; apply nth_In; exact Hn).
  assert (IB : In (nth n B a0) B) by (apply nth_In; rewrite <- L; exact Hn).
  apply (nodup_map_injK blk_id B _ _ ND IA IB).
  rewrite <- (map_nth blk_id (a0 :: A0) a0 n), <- (map_nth blk_id B a0 n), E. reflexivity.
Qed.

Lemma lbl_after_closeK : forall (F : list N) bl (LBL LBL' : list block),
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.lbl_rel (LibBlkMap.brems F bl) LBL' -> List.NoDup (map blk_id LBL') ->
  (forall k, In k LBL -> In k LBL' \/ exists b, In b F /\ LibBlkMap.bmap bl LBL b = Some k) ->
  LBL' = LibBlkMap.lrems F bl LBL.
Proof.
  intros F bl LBL LBL' R NF NL R' NL' KEEP. symmetry.
  apply incl_ids_eqK; [| exact NL'|].
  - exact (lbl_rel_idsK _ _ _ (LibBlkMap.lbl_rel_rems F bl LBL R) R').
  - intros k Hk. destruct (KEEP k (in_lremsK F bl LBL k Hk)) as [H|(b & Hb & Hm)]; [exact H|].
    exfalso. exact (lrems_notK F bl LBL k b R NF NL Hk Hb Hm).
Qed.


Lemma set_nth_set_nthK : forall {A} (l : list A) i x y, set_nth i (set_nth i l x) y = set_nth i l y.
Proof. intros A l. induction l as [|a l IH]; intros [|i] x y; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_nthK : forall {A} (l : list A) i d, set_nth i l (nth i l d) = l.
Proof. intros A l. induction l as [|a l IH]; intros [|i] d; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma pws_nthK : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
Proof. intros c j. unfold pws. exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) j). Qed.


Lemma in_blk_removeK : forall b (bl : list (N * (bptr * Z))) x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bl) -> In x bl.
Proof.
  intros b. induction bl as [|[b' pq] bl IH]; intros x H; cbn in H; [exact H|].
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH x H)].
Qed.

Lemma in_bremsK : forall F (bl : list (N * (bptr * Z))) x, In x (LibBlkMap.brems F bl) -> In x bl.
Proof.
  induction F as [|b F IH]; intros bl x H; cbn [LibBlkMap.brems] in H; [exact H|].
  pose proof (IH _ _ H) as H1. rewrite LibBlkMap.brem_remove in H1. exact (in_blk_removeK b bl x H1).
Qed.

 
Lemma GZ_HINV_CLOSEOK_CU :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_at DUSImg.psegsUS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC.
Proof.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.gz_hinv_closeok_of.
  - intros m L p g H. exact (proj1 H).
  - intros m L p g H. destruct H as [H _]. exact H.
Qed.

Section KillGz.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation GZPRE := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP LibBlkMap.lbl_rel
                                   (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) rauxv_ok RATP prelro_cells0).
  #[local] Abbreviation GZPOST := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP USpPres.rpres LibBlkMap.lbl_rel
                                    (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU rauxv_ok).


  Lemma minvsk_nl_hclr : forall F i pv (d : DS) s m c LA LBL,
    MemInvSUKc librep hp F i pv d s m c LA LBL -> dinv d ->
    MemInvSUcNL hp F (hclr i d) s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))
    /\ librep m d (set_nthN i (pws c) pv) LA LBL.
  Proof.
    intros F i pv d s m c LA LBL MK DI.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    pose proof (di_wf _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot d i DI)) as WFh.
    split; [| exact LR].
    refine (conj V (conj REL (conj WFh (conj CH (conj SCR (conj HP (conj BRK (conj AEF (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj UP (conj UR (conj SYS (conj SB (conj MEMI (conj ST (conj AUX
             _
             ))))))))))
             ))))))))))
             )).
    lazymatch goal with
    | |- _ /\ _ => exact (conj (gz23_hclr d i GZ) ASTRm)
    | |- _ => exact (gz23_hclr d i GZ)
    end.
  Qed.


  Lemma minv_gz_call_pre_kill : forall (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp D TICKS : Z) (ra : word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> dinv d -> d_alloc_n d + TICKS < 2^31 ->
    0 <= D -> ac_lo F + D <= sp -> sp <= ac_sp F -> sp mod 16 = 0 -> 0 <= TICKS <= ARM_TICKS_MAX ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    GZPRE D TICKS m s d (ac_lb F ++ LA) LBL ra (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F).
  Proof.
    intros F d s m c LA LBL sp D TICKS ra fc AOK MI LBR DI RMT D0 DLO DHI SP16 TR RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ARM_STACK_SU, ARM_TICKS_MAX, SU_DS_FRAME, SU_TR_FRAME in *.
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre,
      TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit sp) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split.
    - split; [rewrite <- app_assoc; exact HP|].
      split; [exact LBR|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
      split; [split; [exact ERR| split; unfold RERRNO; lia]|].
      split; [unfold SchedRepSU.sched_repSU; exact AEF|].
      split; [exact ALO| exact BRK].
    - split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact PRE|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [lia|].
      split; [exact WC|].
      exact IDS.
  Qed.


  Lemma minv_of_gz_call_post_kill : forall (F : actxSU) (d d' : DS) (s s' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block)
      (X : Z -> Prop) (sp : Z) (fc' : bv 32),
    suactx_ok F -> ac_lo F <= sp <= ac_sp F ->
    MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    GZPOST (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL X (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) ->
    (forall a, X a -> in_block LBL a) ->
    GzArmCallSU.zlift_exitU d d' -> 0 <= d_alloc_n d' < 2^31 -> ps_so s' = ps_so s ->
    MemInvSUcNL hp F d' s' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
    /\ presSU F (fun a => a < sp) m m'
    /\ magree psegsUS (fun a => sp <= a) m m'
    /\ magree psegsUS (fun a => in_block (ac_lb F ++ LA) a) m m'
    /\ frm0 fc' /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d').
  Proof.
    intros F d d' s s' m m' c LA LBL LBL' X sp fc' AOK SPR MI POST XIN ZE AN SO.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.
    destruct POST as ((MEMI' & STK' & AUX' & HP' & LBR' & RP & SYSC' & ERR' & SCHED' & KL) & (FC' & BRK') & ND' & IDS').
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *.
    rewrite (unsigned_lit sp) in STK', RP by lia.
    rewrite (unsigned_lit RATP) in ERR' by (unfold RATP; lia).
    replace (RATP + -164) with RERRNO in ERR' by (unfold RATP, RERRNO; lia).
    pose proof (rpres_magree _ _ _ _ _ RP) as AG. clear RP.
    assert (BR : forall b, In b ((ac_lb F ++ LA) ++ LBL) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. eapply RMalloc_ifaceP.RHEAP_block_range_proof; [exact HP|]. rewrite <- app_assoc in Hb. exact Hb. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB. rewrite app_assoc in NDB.
    assert (XR : forall a, X a -> a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)).
    { intros a Xa. destruct (XIN a Xa) as (b & Ib & Ra).
      destruct (BR b ltac:(apply in_or_app; right; exact Ib)) as (_ & _ & _ & R4 & R5). lia. }
    assert (XD : forall b a, In b (ac_lb F ++ LA) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ X a).
    { intros b a Ib Ra Xa. destruct (XIN a Xa) as (b2 & Ib2 & Ra2).
      pose proof (nodup_app_ids _ _ _ _ NDB Ib Ib2) as NE.
      assert (I1 : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Ib).
      assert (I2 : In b2 (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; right; exact Ib2).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I1 I2 NE); lia. }
    assert (XS : forall a, GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a ->
                 (AddrUS.img_lo <= a < AddrUS.img_hi) /\ plib_wSU a).
    { intros a HX. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU,
        PAEF_BLOCK, PAEF_EXT in HX.
      rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia).
      unfold plib_wSU, PLIB_W_LO, PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia. }
    assert (K1 : forall a, sp <= a ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)).
    { intros a Ha. split; [left; exact Ha|]. intros [Xa|Sa].
      - destruct (XR a Xa) as [X1 _]. lia.
      - destruct (XS a Sa) as [[_ S2] _]. lia. }
    assert (K2 : forall b a, In b (ac_lb F ++ LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)).
    { intros b a Ib Ra. split.
      - right; right. exists b. split; [apply in_or_app; left; exact Ib| exact Ra].
      - intros [Xa|Sa]; [exact (XD b a Ib Ra Xa)|].
        destruct (BR b ltac:(apply in_or_app; left; exact Ib)) as (_ & _ & _ & _ & R5).
        destruct (XS a Sa) as [[S1 S2] _]. lia. }
    assert (K3 : forall a, AddrUS.seg2_lo <= a < AddrUS.img_hi -> ~ ralloc_static a ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)).
    { intros a H1 H2 H3. split; [right; left; split; [exact H1| exact H2]|].
      intros [Xa|Sa]; [| exact (H3 Sa)]. destruct (XR a Xa) as [_ [X2|X2]]; lia. }
    assert (EA : d_arena d' = d_arena d) by (rewrite ZE; destruct d; reflexivity).
    assert (EP : d_prog d' = d_prog d) by (rewrite ZE; destruct d; reflexivity).
    assert (EC : d_cfg d' = d_cfg d) by (rewrite ZE; destruct d; reflexivity).
    assert (ET : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d')))
                                                (DslZlibS.zt_errno (d_t d'))).
    { etransitivity; [exact (f_equal d_t ZE)|]. destruct d; reflexivity. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c) by (rewrite ZE; destruct d; exact REL).
    assert (WF' : vm_wf d') by (rewrite ZE; destruct d; destruct WF; constructor; cbn; try assumption; exact AN).
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_magree; [exact AG| exact V|]. intros a Ha. apply K1. unfold SU_V_OFF in Ha. lia. }
    assert (CH' : arena_chain psegsUS m' (mv_arena c) (d_arena d') LA).
    { rewrite EA. eapply arena_chain_magree; [exact AG| exact CH|]. intros b a Ib Ra. apply (K2 b a); [| exact Ra].
      apply in_or_app; right; exact Ib. }
    assert (SC' : scratch_ok m' d' LA).
    { destruct SC as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCS & J1 & J2 & J3).
      unfold scratch_ok. rewrite ET.
      destruct (zt_flags_set (d_t d) (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d'))) as (Z1 & Z2 & Z3 & Z4).
      rewrite Z1, Z2, Z3, Z4. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (IN : forall p A sz, In (p, A, sz) [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                   In (p, A, sz) (ac_lb F ++ LA)) by (intros p A sz Hi; apply in_or_app; right; rewrite ELA; apply in_or_app; right; exact Hi).
      split. { eapply rw_cells_magree; [exact AG| exact SCS|]. intros a Ha. unfold PDSL_STATICS in Ha. cbn in Ha. k3 K3. }
      split. { eapply rw_cells_magree; [exact AG| exact J1|]. intros a Ha.
               replace (Z.of_nat (cells_size [CB 8192 j1])) with 8192 in Ha by (vm_compute; reflexivity).
               apply (K2 (p1, A1, 8208) a); [apply IN; cbn; tauto| cbn; lia]. }
      split. { eapply rw_cells_magree; [exact AG| exact J2|]. intros a Ha.
               replace (Z.of_nat (cells_size [CB 16384 j2])) with 16384 in Ha by (vm_compute; reflexivity).
               apply (K2 (p2, A2, 16400) a); [apply IN; cbn; tauto| cbn; lia]. }
      eapply rw_cells_magree; [exact AG| exact J3|]. intros a Ha.
      replace (Z.of_nat (cells_size [CB 32768 j3])) with 32768 in Ha by (vm_compute; reflexivity).
      apply (K2 (p3, A3, 32784) a); [apply IN; cbn; tauto| cbn; lia]. }
    assert (SOF' : stdout_file m' (ps_so s')).
    { rewrite SO. destruct SOF as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| exact F4]]].
      - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. cbn in Ha. k3 K3.
      - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. cbn in Ha. k3 K3. }
    assert (LTB : forall l, Z.of_nat (length (to_bytes l)) = zlength l) by (intros l; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    assert (ZP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (ZC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    assert (PAY' : bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply bytes_at_magree; [exact AG| exact PAY|]. intros a Ha. rewrite LTB in Ha.
      apply (K2 (ac_buf F) a); [apply in_or_app; left; exact INB| lia]. }
    assert (CFG' : bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply bytes_at_magree; [exact AG| exact CFG|]. intros a Ha. rewrite LTB in Ha.
      apply (K2 (ac_buf F) a); [apply in_or_app; left; exact INB| lia]. }
    assert (SOP' : stdout_ptr_cells m').
    { destruct SOP as [U1 U2]. unfold PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply rw_cells_magree; [exact AG| exact U1|]. intros a Ha. cbn in Ha. unfold PGOT_STDOUT in Ha. k3 K3.
      - eapply rw_cells_magree; [exact AG| exact U2|]. intros a Ha. cbn in Ha. unfold PSTDOUT_CONST in Ha. k3 K3. }
    assert (PRE' : prelro_cells0 m').
    { intros a Ha. rewrite <- (PRE a Ha). unfold PRELRO_LO, PRELRO_HI in Ha.
      assert (KA : rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
                   /\ ~ (X a \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)) by k3 K3.
      destruct (AG a ltac:(lia) KA) as [E _]. exact E. }
    assert (SB' : sbufs_cellsSU m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsSU, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply rw_cells_magree; [exact AG| exact S1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity). k3 K3.
      - exists fb. eapply rw_cells_magree; [exact AG| exact S2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity). k3 K3.
      - exists sa. eapply rw_cells_magree; [exact AG| exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity). k3 K3.
      - exists sw. eapply rw_cells_magree; [exact AG| exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity). k3 K3. }
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [_ STH].
      pose proof (stk_magree _ _ _ _ _ AG STH (fun a Ha => K1 a ltac:(lia))) as STH'.
      exact (stk_merge psegsUS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(lia)). }

    assert (PR : presSU F (fun a => a < sp) m m').
    { intros a Ha HC. unfold pclientSU, SU_DS_FRAME in HC.
      destruct HC as [[H1 H2]|[(b & Ib & Rb)|[H1 H2]]].
      - exact (AG a Ha (K1 a ltac:(lia))).
      - exact (AG a Ha (K2 b a ltac:(apply in_or_app; left; exact Ib) Rb)).
      - apply AG; [exact Ha|]. apply K3.
        + unfold PRELRO_LO, GLOBALS_TOP in H1. exact H1.
        + intros RS. apply H2. unfold plib_wSU. right; left; exact RS.
        + intros SX. apply H2. exact (proj2 (XS a SX)). }
    assert (MAG : magree psegsUS (fun a => sp <= a) m m') by (intros a Ha Hs; exact (AG a Ha (K1 a Hs))).
    assert (MAGB : magree psegsUS (fun a => in_block (ac_lb F ++ LA) a) m m')
      by (intros a Ha (b & Ib & Rb); exact (AG a Ha (K2 b a Ib Rb))).
    rewrite <- app_assoc in HP'.
    split; [| split; [exact PR| split; [exact MAG| split; [exact MAGB| split; [exact FC'| split; [exact ND'| exact IDS']]]]]].
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact B2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact B3).
    refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj BRK' (conj SCHED' (conj SOF' (conj PAY'
             (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR' (conj SOP' (conj PRE' (conj SYSC' (conj SB' (conj MEMI'
             (conj ST' (conj AUX' _)))))))))))))))))))))).
    rewrite ZE. destruct d.
    lazymatch goal with
    | |- _ /\ _ =>
        split; [ exact GZB
               | destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                 unfold SU_SC_ASTR in CK |- *; eapply rw_cells_magree; [exact AG| exact CK|]; intros a Ha;
                 replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity); k3 K3 ]
    | |- _ => exact GZB
    end.
  Qed.



  Lemma drop_frameK : forall (LB LA LBL : list block) (bl : list (N * (bptr * Z))) (FB : list N) (X : Z -> Prop) s m m3 SP,
    RHEAP s (LB ++ LBL) m -> (forall b, In b LA -> In b LB) ->
    LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
    USpPres.rpres (LB ++ LBL) SP
      (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a) m m3 ->
    (forall a, X a -> exists b k, In b FB /\ LibBlkMap.bmap bl LBL b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    forall a, in_block (LibBlkMap.lrems FB bl LBL) a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) ->
      m3 (wa a) = m (wa a).
  Proof.
    intros LB LA LBL bl FB X s m m3 SP HP SUB R NF RP XG a Ha.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
    assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite map_app in NDB; exact (nodup_app_rK _ _ NDB)).
    assert (CHN : forall a, 0 <= a < 2^64 -> rclient_addr (LB ++ LBL) SP a ->
                  ~ (X a \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a) ->
                  m3 (wa a) = m (wa a)).
    { intros a0 A0 HC HX. destruct (RP a0 A0 HC HX) as [E3 _]. exact E3. }
    assert (XS : forall a, GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a ->
                 AddrUS.img_lo <= a < AddrUS.img_hi).
    { intros a0 HX. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU,
        PAEF_BLOCK, PAEF_EXT in HX.
      rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia). unfold RATP in HX. lia. }
    assert (KH : forall k a, In k (LB ++ LBL) -> blk_addr k <= a < blk_addr k + blk_size k ->
                 (forall b k', In b FB -> LibBlkMap.bmap bl LBL b = Some k' -> k <> k') ->
                 m3 (wa a) = m (wa a)).
    { intros k a0 Ik Rk NG. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik) as (R1 & R2 & R3 & R4 & R5).
      apply CHN.
      - lia.
      - right; right. exists k. split; [exact Ik| exact Rk].
      - intros [Xa|Sa].
        + destruct (XG a0 Xa) as (b & k' & Hb & Hm & Rk').
          pose proof (NG b k' Hb Hm) as NE.
          assert (IK2 : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hm)).
          assert (NI : blk_id k <> blk_id k').
          { intros E. apply NE. exact (nodup_map_injK blk_id (LB ++ LBL) k k' NDB Ik IK2 E). }
          destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' HP Ik IK2 NI); lia.
        + pose proof (XS a0 Sa). lia. }
    destruct Ha as [(k & Hk & Rk)|[(k & Hk & Rk)|Hs]].
    - apply (KH k a); [apply in_or_app; right; exact (in_lremsK _ _ _ _ Hk)| exact Rk|].
      intros b k' Hb Hm E. subst k'. exact (lrems_notK FB bl LBL k b R NF NDL Hk Hb Hm).
    - apply PA_fr_lib.In_lib_arena in Hk. pose proof (SUB k Hk) as IkB.
      apply (KH k a); [apply in_or_app; left; exact IkB| exact Rk|].
      intros b k' Hb Hm E. subst k'.
      assert (IK2 : In k LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Hm).
      exact (GzArmCallSUf.nodup_app_ids LB LBL k k NDB IkB IK2 eq_refl).
    - unfold PDSL_STATICS in Hs. apply CHN.
      + lia.
      + right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      + intros [Xa|Sa].
        * destruct (XG a Xa) as (b & k' & Hb & Hm & Rk').
          assert (IK2 : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hm)).
          destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IK2) as (R1 & R2 & R3 & R4 & R5). lia.
        * unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT in Sa.
          rewrite (unsigned_lit RATP) in Sa by (unfold RATP; lia). unfold RATP in Sa. lia.
  Qed.
End KillGz.
