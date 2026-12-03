(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SU_A58_k0 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From Stdlib Require Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_minvT PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS GzStateP GzCallP GzCloseS GzCloseHinvP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap ZHooksS GzRunS GzRunNoWf GzCloseRunS GzCloseRunQ GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf GzCloseRunNoWf ZliftBremsS HclearListS GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslSpec.ZLiftSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU GzCallConcU GzRepsC tr_hget_SU tr_hget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_slot_forget_SU U_slot_forget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof SU_A35_note SU_A35_lib SU_A36_proof SU_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hget0_siteSU_proof note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A58_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_case.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).



Lemma bmap_inj58U : forall (bl : list (N * (bptr * Z))) (LBL : list block) b1 b2 k, List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL b1 = Some k -> LibBlkMap.bmap bl LBL b2 = Some k -> b1 = b2.
Proof.
  induction bl as [|[b' x] bl IH]; intros [|blk LBL] b1 b2 k ND H1 H2; cbn in H1, H2; try discriminate.
  cbn in ND. inversion ND as [|y ys NI ND' HY]; subst.
  destruct (N.eqb_spec b' b1) as [E1|E1]; destruct (N.eqb_spec b' b2) as [E2|E2].
  - congruence.
  - injection H1 as <-. exfalso. apply NI. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ H2).
  - injection H2 as <-. exfalso. apply NI. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ H1).
  - exact (IH LBL b1 b2 k ND' H1 H2).
Qed.

Lemma nodup_app_out58U : forall {B} (l1 l2 : list B) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros B l1. induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; cbn in *; [contradiction|].
  inversion ND as [|y ys NI ND' HY]; subst.
  destruct H1 as [<-|H1].
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.

Lemma bptr_dec58U : forall x y : bptr, {x = y} + {x <> y}.
Proof.
  intros [[a1 a2] a3] [[b1 b2] b3].
  destruct (N.eq_dec a1 b1) as [E1|E1]; [destruct (Z.eq_dec a2 b2) as [E2|E2]; [destruct (Z.eq_dec a3 b3) as [E3|E3]|]|].
  - left. subst. reflexivity.
  - right. intro E. injection E. intros. congruence.
  - right. intro E. injection E. intros. congruence.
  - right. intro E. injection E. intros. congruence.
Qed.

Lemma nodup_map_inj58U : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; cbn in *; [contradiction|].
  inversion ND as [|z zs NI ND' HZ]; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Lemma nodup_app_r58U : forall {B} (l1 l2 : list B), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros B l1. induction l1 as [|a l1 IH]; intros l2 ND; cbn in *; [exact ND|].
  inversion ND as [|y ys NI ND' HY]; subst. exact (IH l2 ND').
Qed.

Lemma nodup_flat_map_two58U : forall {A B} (f : A -> list B) (l : list A) (d0 : A) i j x, List.NoDup (flat_map f l) ->
  (i < length l)%nat -> (j < length l)%nat -> In x (f (nth i l d0)) -> In x (f (nth j l d0)) -> i = j.
Proof.
  intros A B f l d0. induction l as [|a l IH]; intros i j x ND Hi Hj Xi Xj; cbn in *; [lia|].
  destruct i as [|i]; destruct j as [|j]; [reflexivity| | |].
  - exfalso. apply (nodup_app_out58U _ _ x ND Xi). apply in_flat_map. exists (nth j l d0). split; [apply nth_In; lia| exact Xj].
  - exfalso. apply (nodup_app_out58U _ _ x ND Xj). apply in_flat_map. exists (nth i l d0). split; [apply nth_In; lia| exact Xi].
  - f_equal. apply (IH i j x); [exact (nodup_app_r58U _ _ ND)| lia| lia| exact Xi| exact Xj].
Qed.

Lemma nthN_set_or58U : forall {A} (l : list A) (i j : N) (v d : A),
  nthN j (set_nthN i l v) d = v \/ nthN j (set_nthN i l v) d = nthN j l d.
Proof.
  intros A l. induction l as [|x t IH]; intros i j v d; cbn [set_nthN nthN]; [right; reflexivity|].
  destruct (i =? 0)%N; cbn [nthN]; destruct (j =? 0)%N; auto.
Qed.

Lemma in_set_nthN58U : forall {A} (n : N) (l : list A) (v x : A), In x (set_nthN n l v) -> In x l \/ x = v.
Proof.
  intros A n l. revert n. induction l as [|y l IH]; intros n v x H; cbn in H; [destruct H|].
  destruct (n =? 0)%N; destruct H as [H|H].
  - right. symmetry. exact H.
  - left. right. exact H.
  - left. left. exact H.
  - destruct (IH _ _ _ H) as [H'|H']; [left; right; exact H'| right; exact H'].
Qed.

 
Lemma gz23_clear58U : forall (d d' : DS) (i : N),
  (forall j g, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) ->
  d_h d' = set_nthN i (d_h d) h_empty -> d_steps d' = d_steps d ->
  forall j g, (j < 16)%N -> h_p (nthN j (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g.
Proof.
  intros d d' i GZ EH ES j g Hj Hp. rewrite ES. rewrite EH in Hp.
  destruct (nthN_set_or58U (d_h d) i j h_empty h_empty) as [E|E]; rewrite E in Hp; [discriminate Hp| exact (GZ j g Hj Hp)].
Qed.

 
Lemma ztinv_clear58U : forall (d d' : DS) i s e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d ->
  d_h d' = set_nthN i (d_h d) h_empty ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e -> GzRdErrno.erange e ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d'.
Proof.
  intros d d' i s e ZI EH ET HE.
  destruct ZI as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13).
  assert (EHd : forall x, In x (d_h d') -> In x (d_h d) \/ x = h_empty)
    by (intros x Hx; rewrite EH in Hx; exact (in_set_nthN58U _ _ _ _ Hx)).
  assert (TH : DslZlibS.zt_heads (d_t d') = DslZlibS.zt_heads (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TI : DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TN : DslZlibS.zt_next_hid (d_t d') = DslZlibS.zt_next_hid (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TIH : DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TW : DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv.
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]].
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
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_HDRP,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I11 x z ds Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE in *. intros x g Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I12 x g Hy Hp)| discriminate Hp].
  -  
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE. rewrite ET. exact HE.
Qed.

Lemma slots_blks_clear58U : forall (h : list (handle DslZlibS.zobj)) (i : N), (N.to_nat i < length h)%nat ->
  Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nthN i h h_empty))
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (set_nthN i h h_empty)).
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
  induction h as [|y h IH]; intros i Hi; cbn [length] in Hi; [lia|].
  cbn [nthN set_nthN flat_map]. destruct (N.eqb_spec i 0) as [->|NZ].
  - cbn [flat_map]. apply Permutation_refl.
  - cbn [flat_map].
    pose proof (IH (N.pred i) ltac:(rewrite N2Nat.inj_pred; lia)) as P.
    eapply perm_trans; [apply Permutation_app_head; exact P|].
    rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma rem1_cons_perm58U : forall b (l : list N), In b l -> Permutation l (b :: GzRunS.gz_rem1 b l).
Proof.
  intros b l. induction l as [|a l IH]; intros H; [destruct H|]. cbn [GzRunS.gz_rem1].
  destruct (N.eqb_spec a b) as [->|NE]; [apply Permutation_refl|].
  destruct H as [E|H]; [exfalso; exact (NE E)|].
  eapply perm_trans; [apply perm_skip; exact (IH H)| apply perm_swap].
Qed.

Lemma in_rem1_ne58U : forall b c (l : list N), c <> b -> In c l -> In c (GzRunS.gz_rem1 b l).
Proof.
  intros b c l NE. induction l as [|a l IH]; intros H; [destruct H|]. cbn [GzRunS.gz_rem1].
  destruct (N.eqb_spec a b) as [->|NEa].
  - destruct H as [E|H]; [exfalso; exact (NE (eq_sym E))| exact H].
  - destruct H as [E|H]; [left; exact E| right; exact (IH H)].
Qed.

Lemma ids_brems_perm58U : forall (own : list N) (BL : list (N * (bptr * Z))), List.NoDup own ->
  (forall b, In b own -> In b (map fst BL)) ->
  Permutation (map fst BL) (own ++ map fst (LibBlkMap.brems own BL)).
Proof.
  induction own as [|b own IH]; intros BL ND HIN; cbn [app LibBlkMap.brems]; [apply Permutation_refl|].
  inversion ND as [|b' own' NI ND' HB]; subst.
  eapply perm_trans; [apply (rem1_cons_perm58U b); apply HIN; left; reflexivity|].
  rewrite <- ZliftBremsS.ids_brem. apply perm_skip. apply IH; [exact ND'|].
  intros c Hc. rewrite ZliftBremsS.ids_brem. apply in_rem1_ne58U; [intros E; subst c; exact (NI Hc)| apply HIN; right; exact Hc].
Qed.

Lemma perm_drop58U : forall (h : list (handle DslZlibS.zobj)) (bl : list (N * (bptr * Z))) i g,
  (N.to_nat i < length h)%nat -> h_p (nthN i h h_empty) = Some (ZO_gz g) -> List.NoDup (GzStateS.gz_blks g) ->
  Permutation (map fst bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h) ->
  Permutation (map fst (LibBlkMap.brems (GzStateS.gz_blks g) bl))
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (set_nthN i h h_empty)).
Proof.
  intros h bl i g HL HP ND P.
  pose proof (slots_blks_clear58U h i HL) as P2. rewrite HP in P2.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_gz g))) with (GzStateS.gz_blks g) in P2.
  assert (HIN : forall b, In b (GzStateS.gz_blks g) -> In b (map fst bl)).
  { intros b Hb. apply (Permutation_in _ (Permutation_sym P)).
    apply (Permutation_in _ (Permutation_sym P2)). apply in_or_app. left. exact Hb. }
  pose proof (ids_brems_perm58U _ _ ND HIN) as P1.
  apply (Permutation_app_inv_l (GzStateS.gz_blks g)).
  eapply perm_trans; [apply Permutation_sym; exact P1|].
  eapply perm_trans; [exact P| exact P2].
Qed.

Lemma lbl_rel_ids58U : forall bl (A B : list block), LibBlkMap.lbl_rel bl A -> LibBlkMap.lbl_rel bl B ->
  map blk_id A = map blk_id B.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|x A] [|y B] HA HB; cbn [LibBlkMap.lbl_rel map] in HA, HB |- *;
    try contradiction; try reflexivity.
  destruct HA as (E1 & _ & HA'). destruct HB as (E2 & _ & HB'). f_equal; [congruence| exact (IH A B HA' HB')].
Qed.

Lemma in_lrem58U : forall b bl (LBL : list block) k, In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  intros b. induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn [LibBlkMap.lrem] in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH _ _ H)].
Qed.

Lemma in_lrems58U : forall F bl (LBL : list block) k, In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|].
  exact (in_lrem58U b bl LBL k (IH _ _ _ H)).
Qed.

Lemma nodup_lrem58U : forall b bl (LBL : list block), LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL R ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL blk R E) as P.
    pose proof (Permutation_NoDup (Permutation_sym (Permutation_map blk_id P)) ND) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. exact (proj2 N1).
  - rewrite (LibBlkMap.lrem_none b bl LBL R E). exact ND.
Qed.

Lemma lrems_not58U : forall F bl (LBL : list block) k b, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In k (LibBlkMap.lrems F bl LBL) -> In b F -> LibBlkMap.bmap bl LBL b <> Some k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k b R NF NL Hk Hb BM; [destruct Hb|].
  cbn [LibBlkMap.lrems] in Hk. destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b0 bl LBL k R BM) as P.
    pose proof (Permutation_NoDup (Permutation_sym (Permutation_map blk_id P)) NL) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. destruct N1 as [NI _].
    apply NI. apply in_map. exact (in_lrems58U F (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k Hk).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k b (LibBlkMap.lrem_brem_rel b0 bl LBL R)
             (LibBlkMap.NoDup_brem b0 bl NF) (nodup_lrem58U b0 bl LBL R NL) Hk Hb).
    rewrite LibBlkMap.brem_remove. rewrite (LibBlkMap.bmap_rem b0 bl LBL b NF NE R). exact BM.
Qed.

Lemma incl_ids_eq58U : forall (A B : list block), map blk_id A = map blk_id B -> List.NoDup (map blk_id B) ->
  (forall k, In k A -> In k B) -> A = B.
Proof.
  intros A B E ND I.
  assert (L : length A = length B) by (rewrite <- (length_map blk_id A), <- (length_map blk_id B), E; reflexivity).
  destruct A as [|a0 A0]; [destruct B; [reflexivity| cbn in L; discriminate L]|].
  apply (nth_ext (a0 :: A0) B a0 a0 L). intros n Hn.
  assert (IA : In (nth n (a0 :: A0) a0) B) by (apply I; apply nth_In; exact Hn).
  assert (IB : In (nth n B a0) B) by (apply nth_In; rewrite <- L; exact Hn).
  apply (nodup_map_inj58U blk_id B _ _ ND IA IB).
  rewrite <- (map_nth blk_id (a0 :: A0) a0 n), <- (map_nth blk_id B a0 n), E. reflexivity.
Qed.

 
Lemma lbl_after_close58U : forall (F : list N) bl (LBL LBL' : list block),
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.lbl_rel (LibBlkMap.brems F bl) LBL' -> List.NoDup (map blk_id LBL') ->
  (forall k, In k LBL -> In k LBL' \/ exists b, In b F /\ LibBlkMap.bmap bl LBL b = Some k) ->
  LBL' = LibBlkMap.lrems F bl LBL.
Proof.
  intros F bl LBL LBL' R NF NL R' NL' KEEP. symmetry.
  apply incl_ids_eq58U; [| exact NL'|].
  - exact (lbl_rel_ids58U _ _ _ (LibBlkMap.lbl_rel_rems F bl LBL R) R').
  - intros k Hk. destruct (KEEP k (in_lrems58U F bl LBL k Hk)) as [H|(b & Hb & Hm)]; [exact H|].
    exfalso. exact (lrems_not58U F bl LBL k b R NF NL Hk Hb Hm).
Qed.

Lemma map_set_nth58U : forall {A B} (f : A -> B) i (l : list A) v, map f (set_nth i l v) = set_nth i (map f l) (f v).
Proof. intros A B f. induction i as [|i IH]; intros [|x l] v; cbn; try reflexivity. f_equal. apply IH. Qed.

 
Lemma pws_clear58U : forall (c : vmc) (s : N), (N.to_nat s < length (mv_h c))%nat ->
  pws (set_h c (HclearListS.hclear_list (mv_h c) (N.to_nat s))) = set_nthN s (pws c) 0.
Proof.
  intros c s SL. unfold pws. cbn [mv_h set_h].
  rewrite (HclearListS.hclear_list_set_nth (mv_h c) (N.to_nat s) SL), map_set_nth58U, set_nthN_set_nth. reflexivity.
Qed.



Lemma drop_frame58U {rc : runConstT} : forall (LB LA LBL : list block) (bl : list (N * (bptr * Z))) (FB : list N) (X : Z -> Prop)
    s (m m3 m4 : word -> option byte) SP x,
  RHEAP s (LB ++ LBL) m -> (forall b, In b LA -> In b LB) ->
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  USpPres.rpres (LB ++ LBL) SP
    (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RATP) a) m m3 ->
  (forall a, X a -> exists b k, In b FB /\ LibBlkMap.bmap bl LBL b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k) ->
  ATOP <= x -> munch [(x, x + 24)] m3 m4 -> wmono psegsUS m3 m4 ->
  forall a, in_block (LibBlkMap.lrems FB bl LBL) a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) ->
    m4 (wa a) = m (wa a).
Proof.
  intros LB LA LBL bl FB X s m m3 m4 SP x HP SUB R NF RP XG AX MU1 WM1 a Ha.
  pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
  assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite map_app in NDB; exact (nodup_app_r58U _ _ NDB)).
  assert (CHN : forall a, 0 <= a < 2^64 -> rclient_addr (LB ++ LBL) SP a ->
                ~ (X a \/ GzCallP.gz_xsys AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RATP) a) ->
                ~ (x <= a < x + 24) -> m4 (wa a) = m (wa a)).
  { intros a0 A0 HC HX H1. destruct (RP a0 A0 HC HX) as [E3 _].
    destruct (DrvAgree.magree_of_munch psegsUS _ _ _ MU1 WM1 a0 A0 (conj H1 I)) as [E4 _].
    congruence. }
  assert (KH : forall k a, In k (LB ++ LBL) -> blk_addr k <= a < blk_addr k + blk_size k ->
               (forall b k', In b FB -> LibBlkMap.bmap bl LBL b = Some k' -> k <> k') ->
               m4 (wa a) = m (wa a)).
  { intros k a0 Ik Rk NG. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik) as (R1 & R2 & R3 & R4 & R5).
    apply CHN.
    - lia.
    - right; right. exists k. split; [exact Ik| exact Rk].
    - intros [Xa|Sa].
      + destruct (XG a0 Xa) as (b & k' & Hb & Hm & Rk').
        pose proof (NG b k' Hb Hm) as NE.
        assert (IK2 : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hm)).
        assert (NI : blk_id k <> blk_id k').
        { intros E. apply NE. exact (nodup_map_inj58U blk_id (LB ++ LBL) k k' NDB Ik IK2 E). }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' HP Ik IK2 NI); lia.
      + exact (GzRheapLawsU.gz_heap_apart_xsys_U s _ m a0 HP (ex_intro _ k (conj Ik Rk)) Sa).
    - lia. }
  destruct Ha as [(k & Hk & Rk)|[(k & Hk & Rk)|Hs]].
  - apply (KH k a); [apply in_or_app; right; exact (in_lrems58U _ _ _ _ Hk)| exact Rk|].
    intros b k' Hb Hm E. subst k'. exact (lrems_not58U FB bl LBL k b R NF NDL Hk Hb Hm).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hk. pose proof (SUB k Hk) as IkB.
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
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IK2) as (R1 & R2 & R3 & R4 & R5). lia.
      * unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT in Sa.
        rewrite (unsigned_lit RATP) in Sa by (unfold RATP; lia). unfold RATP in Sa. lia.
    + lia.
Qed.

 
Module Fmt58U.
  Import Strings.String.
  Open Scope string_scope.
  Definition FMT58U : list Z := str "gz_close v=%u rc=%d closed=%d fds=%d" ++ [10; 0].
  Definition line58U (v : N) (r cl nf : Z) : list Z :=
    s"gz_close v=" ++ udecN v ++ s" rc=" ++ sdecZ r ++ s" closed=" ++ sdecZ cl ++ s" fds=" ++ sdecZ nf ++ nl.
  Lemma renders58U : forall (v : N) (r cl nf : Z), Z.of_N v < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= cl < 2^31 ->
    -2^31 <= nf < 2^31 -> renders FMT58U [PA_u (Z.of_N v); PA_i r; PA_i cl; PA_i nf] (line58U v r cl nf).
  Proof. intros v r cl nf V R C NF. unfold FMT58U, line58U, nl. pp_line. Qed.
End Fmt58U.

Lemma fmt58U_static : Pf_iface.fmt_static S58_FMT Fmt58U.FMT58U = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls58U : forall v r cl nf,
  fp_calls (length Fmt58U.FMT58U) Fmt58U.FMT58U [PA_u (Z.of_N v); PA_i r; PA_i cl; PA_i nf] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma udecN_small58U : forall v : N, (v < 3)%N -> udecN v = [48 + Z.of_N v].
Proof.
  intros v H. assert (E : (v = 0 \/ v = 1 \/ v = 2)%N) by lia.
  destruct E as [E|[E|E]]; subst v; vm_compute; reflexivity.
Qed.

Lemma line58U_len : forall v r cl nf, (v < 3)%N -> 1 <= zlength (Fmt58U.line58U v r cl nf) <= 239.
Proof.
  intros v r cl nf VR. unfold Fmt58U.line58U, zlength, nl. rewrite (udecN_small58U v VR). cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length r) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length cl) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length nf) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ r). generalize dependent (sdecZ cl). generalize dependent (sdecZ nf). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma line58U_bytes : forall v r cl nf, (v < 3)%N -> Forall (fun ch => 0 <= ch < 256) (Fmt58U.line58U v r cl nf).
Proof.
  intros v r cl nf VR. unfold Fmt58U.line58U, nl. rewrite (udecN_small58U v VR).
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma args58U_static : forall (v : N) r cl nf (x16 x17 : word), (v < 3)%N -> -2^31 <= r < 2^31 -> -2^31 <= cl < 2^31 ->
  -2^31 <= nf < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 (Z.of_N v); Z_to_bv 64 r; Z_to_bv 64 cl; Z_to_bv 64 nf; x16; x17] ++ [])
    [PA_u (Z.of_N v); PA_i r; PA_i cl; PA_i nf].
Proof.
  intros v r cl nf x16 x17 VR R C NF. cbn [app Pf_iface.args_static].
  split; [cbn [Pf_iface.arg_static]; split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
  split; [apply SU_A35_note.arg_i35; exact R|]. split; [apply SU_A35_note.arg_i35; exact C|].
  split; [apply SU_A35_note.arg_i35; exact NF| exact I].
Qed.

 
Local Open Scope dmd_scope.
Definition tail58U_m (v : N) (r cl : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  t <- tget ;;
  znote ps_so set_so_ps (Fmt58U.line58U v r cl (SysState.sysm_nfds (DslZlibS.zt_sys t))) ;;;
  ret (if r =? 0 then DSL_OK else DSL_LIBERR).
Local Close Scope dmd_scope.

Lemma mf_sd_h58U : forall (d : DS) hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs H. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma ticks_small58U : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros t T0 TB; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks]; [lia|].
  rewrite IH by lia. rewrite ZliftBremsS.m32_small by lia. lia.
Qed.

Lemma dinv_chd58U : forall (d : DS), dinv d -> dinv (SU_A37_proof.chd_m d).
Proof. intros d DI. exact (SU_A36_proof.dinv_chd36 d DI). Qed.

Lemma S58_ENTRY_arm : SU_ARM_ENTRY 58 = S58_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
Lemma d1E58U : forall (d : DS),
  SU_A58_case.d1_58U d = sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d).
Proof.
  intros d. unfold SU_A58_case.d1_58U.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
    [destruct d; reflexivity| reflexivity].
Qed.

 
Lemma xk_munch58U : forall (lo : Z) (W : list (Z * Z)) (m m' : word -> option byte),
  AddrUS.img_hi <= lo -> munch W m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => lo <= fst iv) W ->
  ExitKitUS.exit_kitSU m -> ExitKitUS.exit_kitSU m'.
Proof.
  intros lo W m m' IL MU WM FW K. apply (ExitKitUS.exit_kitSU_munch W m m' MU WM); [| exact K].
  intros a Ha. pose proof (ExitKitUS.exit_kit_cells_imgSU a Ha) as (R & _).
  clear - FW R IL. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion FW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| exact (IH F2)].
Qed.



Definition body58U : option (N * handle DslZlibS.zobj) -> N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  ltac:(let t := eval cbv beta delta [GzCloseArmS.op_gz_close] in
          (GzCloseArmS.op_gz_close (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps) in
        lazymatch t with
        | bindD _ (fun w => bindD _ (fun v => @?K w v)) => exact K
        end).

Section SU58K0.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_DROP_GZ : LR_DROP_GZ_lawSU librep.
  Hypothesis Z58S : zstepS 58%N = GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK58S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 58%N.
  Hypothesis BKK58S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 58%N.
  Hypothesis GZCLOSE : @GzCloseSU.gzclose_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis GZCLOSE_R : @GzCloseSU.gzclose_r_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_r
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis GZCLOSE_W : @GzCloseSU.gzclose_w_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_w
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis NFDS : TrampSysStmtSU.tramp_sysm_nfdsSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.

   
  Definition arm58U_body (F : actxSU) (d : DS) : Prop :=
    ltac:(let t := eval cbv beta delta [arm_stmtSUx] in
            (arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 58%N) in
          lazymatch t with
          | forall (F0 : actxSU) (d0 : DS), @?B F0 d0 => let b := eval cbv beta in (B F d) in exact b
          end).

  Lemma arm58U_of_body : (forall F d, arm58U_body F d) ->
    arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 58%N.
  Proof using. intros H. exact H. Qed.

  

  Lemma hget58U : forall (F : actxSU) (d : DS) st (m : mem) c (old : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 128) [C8 old] ->
    implM psegsUS (dsl_hget Lz K_GZ d) st
      (fun r st' ms' => exists (y1 y11 y12 y13 y14 y15 : word) (m' : mem),
         ms' = MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 x8 x9
                       (Z_to_bv 64 (match fst r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end)) y11 y12 y13 y14 y15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS)
         /\ st' = st /\ snd r = sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)
         /\ fst r = match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N (SU_A58_case.b0_58U d) mod 16)%N K_GZ
                            (d_h (SU_A58_case.d1_58U d)) with
                    | Some s => Some (s, nthN s (d_h (SU_A58_case.d1_58U d)) h_empty)
                    | None => None
                    end
         /\ MemInvSUc librep hp F (snd r) st' m' (set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
         /\ 0 <= (match fst r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) < 2^64
         /\ match fst r with
            | None => rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) [C8 old]
            | Some (slot, e) => (slot < 16)%N /\ e = nthN slot (d_h d) h_empty /\ 0 < nthN slot (pws c) 0
                /\ hp (h_p e) (nthN slot (pws c) 0) /\ (exists g, h_p e = Some (ZO_gz g)) /\ 0 <= h_n e < 2^64
                /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 (h_n e))]
            end
         /\ munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
                   (ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 128 + 8);
                   (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m'
         /\ wmono psegsUS m m')
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 K_GZ)
               (Z_to_bv 64 (ac_sp F - SU_DS_FRAME + 128)) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_HP_NZ LR_KINDS LR_VM.
    intros F d st m c old x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK MC CW.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRh] | _ => idtac end.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0.
    destruct WF0 as [WP W2 WPL W4 WCUR W6 W7 W8 W9 W10 W11 W12 W13 W14 W15 W16 W17 W18 W19 W20 W21 WHL W23 W24 W25 W26 W27].
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    unfold SU_A58_case.b0_58U, SU_A58_case.d1_58U.
    set (sp := ac_sp F - 352) in *.
    assert (PC0 : 0 <= d_pc d) by lia.
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (d1 := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1)).
    assert (D1 : d1 = sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)).
    { unfold d1. destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
        [destruct d; reflexivity| reflexivity]. }
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    set (MS0 := MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 K_GZ)
                     (Z_to_bv 64 (sp + 128)) x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m
                    (seg_rom psegsUS)).
    unfold dsl_hget.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 16)%N, d1) /\ s' = st /\ ms' = MS0).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' = MS0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    apply implMD_pure.
    assert (DH1 : d_h d1 = d_h d) by (rewrite D1; destruct d; reflexivity).
    assert (WFC : vmc_wf c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_head_range st _ m _ _ _ CH HP
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.VAT_lengths _ _ _ V)). }
    set (pl := to_bytes (d_prog d)).
    assert (U8V : u8_val c pl = b0).
    { unfold u8_val, b0, pl. rewrite E3, E5.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.zbyte_at_to_bytes; [exact WP| exact PC0]. }
    assert (U8PC : u8_pc c = (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) by (unfold u8_pc; rewrite E3, E5; reflexivity).
    assert (BRG : match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N K_GZ (d_h d1) with
                  | None => H_hget.hget_scan (mv_h c) b0 16 K_GZ = None
                  | Some s => (s < 16)%N /\ H_hget.hget_scan (mv_h c) b0 16 K_GZ = Some (nth (N.to_nat s) (mv_h c) hzero)
                              /\ h_kind (nthN s (d_h d) h_empty) = K_GZ
                  end).
    { rewrite DH1. change (N.to_nat (DSL_HANDLES Lz)) with 16%nat. change 0%N with (Z.to_N 0).
      pose proof (hget0_siteSU_proof.hscan_hget_scanSU hp 16 0 b0 K_GZ (d_h d) (mv_h c) HSR WHL B0R ltac:(lia)) as X.
      rewrite Z.add_0_r in X. exact X. }
    assert (VA8 : (ac_sp F + SU_V_OFF) mod 8 = 0) by (unfold SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    assert (SPV : sp <= ac_sp F + SU_V_OFF) by (unfold sp, SU_V_OFF; lia).
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(unfold sp; lia)) as [STL STH].
    assert (U8RO : u8ro psegsUS m (mv_prog c) pl) by (unfold u8ro, pl; rewrite E1; exact PAY).
    assert (PLL : Z.of_nat (length pl) = mv_prog_len c) by (unfold pl; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length, E2; reflexivity).
    assert (U8P : u8_pre (ac_sp F + SU_V_OFF) c pl).
    { unfold u8_pre. split; [exact WFC|]. split; [exact VA8|]. rewrite PLL, E1, E2, E3, E5.
      unfold SU_V_OFF, VSIZE in *. unfold zlength in *. repeat split; lia. }
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; lia).
    assert (WBW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sp + 128, sp + 128 + 8); (sp - 32, sp)]
                    (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold sp, SU_V_OFF; lia. }
    assert (PCB : d_op_off d <= (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) <= d_fe d).
    { destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
    unfold MS0.
    eapply evt_mono.
    { assert (KR : 0 <= K_GZ < 2^31) by (unfold K_GZ; lia).
      assert (OAP : 0 < sp + 128) by (unfold sp; clear - ALO ARS AL AR; lia).
      assert (OA8 : (sp + 128) mod 8 = 0) by (unfold sp; clear - A16; Z.div_mod_to_equations; lia).
      assert (OAV : sp + 128 + 8 <= ac_sp F + SU_V_OFF \/ ac_sp F + SU_V_OFF + VSIZE <= sp + 128)
        by (left; unfold sp, SU_V_OFF; lia).
      assert (OAS : sp + 128 + 8 <= sp - 32 \/ sp <= sp + 128) by (right; lia).
      assert (OAG : sp + 128 + 8 <= mv_prog c \/ mv_prog c + mv_prog_len c <= sp + 128)
        by (right; unfold sp; clear - PLO ARS; lia).
      assert (LO32 : ac_lo F + 32 <= sp) by (unfold sp; clear - ARS; lia).
      exact (tr_hget_SU_proof.tr_hget_SU_proof sp (ac_sp F + SU_V_OFF) (sp + 128) old c pl K_GZ (ac_lo F) m FR fc
               x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               V U8RO MEMI U8P KR CW OAP OA8 OAV OAS OAG STL LO32 SPV PLO). }
    intros ms' (y1 & y11 & y12 & y13 & y14 & y15 & m' & -> & MU & WM & MI' & V' & _ & STK' & OC').
    rewrite U8PC in V'.
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F))
      by (eapply SU_A36_proof.stk_wmono36; [exact ST| exact WM| exact IMGH| clear - ATR AB47; lia]).
    assert (MINV : MemInvSUc librep hp F (sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) st m'
                     (set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d _ st m m' _ c _);
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact ST'| exact V'
              | (apply SU_A37_proof.vm_rel_sd_pc; exact REL) | (apply SU_A37_proof.vm_wf_sd_pc; [exact WF| exact PCB])
              | reflexivity | (destruct d; reflexivity) | apply Z.le_refl | (destruct d; apply Z.le_refl) | lia ]. }
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N K_GZ (d_h d1)) as [slot|] eqn:HS.
    - destruct BRG as (SL & SC & HKE0).
      cbn [fst snd].
      exists y1, y11, y12, y13, y14, y15, m'.
      assert (SLL : (N.to_nat slot < length (mv_h c))%nat) by (rewrite (wf_h_len c WFC); unfold NHANDLES; lia).
      assert (A0 : H_hget.hget_p (H_hget.hget_res c pl K_GZ) = nthN slot (pws c) 0).
      { unfold H_hget.hget_res. rewrite U8V, SC. rewrite (hget0_siteSU_proof.pws_nthN_hppU c slot SLL).
        destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n]. reflexivity. }
      rewrite A0.
      assert (A1 : H_hget.hget_n (H_hget.hget_res c pl K_GZ) old
                   = Z_to_bv 64 (snd (nth (N.to_nat slot) (mv_h c) hzero))).
      { unfold H_hget.hget_res. rewrite U8V, SC. destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n]. reflexivity. }
      rewrite A1 in OC'.
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
      rewrite (hget0_siteSU_proof.pws_nthN_hppU c slot SLL).
      destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n] eqn:EC.
      try rewrite EC in OC'. try rewrite EC in HR.
      cbn in HR. destruct HR as (HK & HPP & PR & HN).
      cbn [fst snd] in *. rewrite ?DH1.
      set (e := nthN slot (d_h d) h_empty) in *.
      assert (EE : e = nth (N.to_nat slot) (d_h d) h_empty) by (unfold e; apply nthN_nth).
      assert (EIN : In e (d_h d)) by (rewrite EE; apply nth_In; rewrite WHL; lia).
      rewrite <- EE in HPP, HN.
      pose proof (proj1 (LR_KINDS m d (pws c) LA LBL LR) e EIN) as (KD & KI & K0 & KHP & KRW & KZB & KGZ & KFD).
      destruct (proj1 KGZ HKE0) as (g & HPG).
      assert (P0 : 0 < p) by (rewrite HPG in HPP; exact (LR_HP_NZ _ _ HPP)).
      pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e EIN) as (_ & HNR).
      assert (HNE : h_n e = n) by (clear - HN; congruence).
      split; [reflexivity|].
      split; [reflexivity|]. split; [exact D1|]. split; [reflexivity|].
      split; [rewrite D1; exact MINV|].
      split; [lia|].
      split; [| split; [exact MU| exact WM]].
      split; [exact SL|]. split; [reflexivity|]. split; [exact P0|]. split; [exact HPP|].
      split; [exists g; exact HPG|]. split; [exact HNR|].
      rewrite HNE. exact OC'.
    - cbn [fst snd].
      exists y1, y11, y12, y13, y14, y15, m'.
      assert (A0 : H_hget.hget_p (H_hget.hget_res c pl K_GZ) = 0) by (unfold H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      assert (A1 : H_hget.hget_n (H_hget.hget_res c pl K_GZ) old = old) by (unfold H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      rewrite A0. rewrite A1 in OC'.
      split; [reflexivity|].
      split; [reflexivity|]. split; [exact D1|]. split; [reflexivity|].
      split; [rewrite D1; exact MINV|].
      split; [lia|].
      split; [exact OC'|].
      split; [exact MU| exact WM].
  Qed.

  

  Lemma gz_slot_unique58U : forall s (m : mem) (d : DS) ps LA LBL X i j gi gj,
    librep m d ps LA LBL -> List.NoDup (map fst (d_blocks d)) -> RHEAP s (X ++ LBL) m ->
    (i < 16)%N -> (j < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz gi) -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz gj) ->
    nthN i ps 0 = nthN j ps 0 -> i = j.
  Proof using LR_BLKS LR_KINDS.
    intros s m d ps LA LBL X i j gi gj LR ND RH Hi Hj Gi Gj PE.
    destruct (LR_KINDS m d ps LA LBL LR) as (_ & GZ & _).
    destruct (LR_BLKS m d ps LA LBL LR) as (PERM & _).
    destruct (GZ i gi Hi Gi) as (RI & _). destruct (GZ j gj Hj Gj) as (RJ & _).
    rewrite PE in RI.
    destruct RI as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & (ki & Ki & Ai & Si) & _).
    destruct RJ as (pa' & ma' & ia' & oa' & nx' & st' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1' & pad2' & zr1'
                    & zr2' & (kj & Kj & Aj & Sj) & _).
    assert (NDL : List.NoDup (map blk_id LBL)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as N0. rewrite map_app in N0. exact (nodup_app_r58U _ _ N0). }
    pose proof (LibBlkMap.bmap_In _ _ _ _ Ki) as IKi. pose proof (LibBlkMap.bmap_In _ _ _ _ Kj) as IKj.
    assert (KE : ki = kj).
    { destruct (bptr_dec58U (blk_id ki) (blk_id kj)) as [E|NE].
      - exact (nodup_map_inj58U blk_id LBL ki kj NDL IKi IKj E).
      - exfalso.
        assert (I1 : In ki (X ++ LBL)) by (apply in_or_app; right; exact IKi).
        assert (I2 : In kj (X ++ LBL)) by (apply in_or_app; right; exact IKj).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof s (X ++ LBL) m ki kj RH I1 I2 NE) as [D|D]; lia. }
    subst kj.
    pose proof (bmap_inj58U _ _ _ _ _ NDL Ki Kj) as SE.
    pose proof (Permutation_NoDup PERM ND) as NDS.
    assert (IL : forall k g, h_p (nthN k (d_h d) h_empty) = Some (ZO_gz g) -> (N.to_nat k < length (d_h d))%nat).
    { intros k g G. rewrite nthN_nth in G. destruct (Nat.lt_ge_cases (N.to_nat k) (length (d_h d))) as [L|L]; [exact L|].
      rewrite nth_overflow in G by exact L. cbn in G. discriminate. }
    apply N2Nat.inj.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
    apply (nodup_flat_map_two58U (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e))
             (d_h d) h_empty (N.to_nat i) (N.to_nat j) (GzStateS.gz_self gi) NDS (IL _ _ Gi) (IL _ _ Gj)).
    - rewrite nthN_nth in Gi. cbv beta. rewrite Gi. cbn. try unfold GzStateS.gz_blks. cbn. left. reflexivity.
    - rewrite nthN_nth in Gj. cbv beta. rewrite Gj, SE. cbn. try unfold GzStateS.gz_blks. cbn. left. reflexivity.
  Qed.

  

  Lemma minvnl_reframeH58U : forall F (d d' : DS) st (m m' : mem) W (c c' : vmc) (LA LBL : list block) errv,
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv ->
    munch W m m' -> wmono psegsUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' ->
    stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d ->
    d_alloc_n d' = d_alloc_n d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvSUcNL hp F d' st m' c' LA LBL errv.
  Proof using.
    intros F d d' st m m' W c c' LA LBL errv AOK NL MU WM WB MI' ST' V' REL' WF' EAR EA ET EP EC ES EN G23'.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI
                    & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRn] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    assert (CH' : arena_chain psegsUS m' (mv_arena c') (d_arena d') LA).
    { rewrite EAR, EA. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_frame st (ac_lb F ++ LA ++ LBL));
        [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
      intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    assert (SCR' : scratch_ok m' d' LA).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL));
        [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_scratchW; [exact WB| exact CE]].
      intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    assert (AEF' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d').
    { unfold aef_cells in *. rewrite EC, ES, EN. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    assert (SO' : stdout_file m' (ps_so st)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]).
    assert (PAY' : bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F));
        [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
      unfold zlength in *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
    assert (CFG' : bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F));
        [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
      unfold zlength in *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
    assert (IB2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact IB2).
    assert (IB3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact IB3).
    assert (ERR' : rw_cells psegsUS m' RERRNO [C4 errv]).
    { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    assert (UP' : stdout_ptr_cells m') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]).
    assert (UR' : prelro_cells0 m') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]).
    assert (SYS' : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d'))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
    assert (SB' : sbufs_cellsSU m') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]).
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    refine (conj V' (conj REL' (conj WF' (conj CH' (conj SCR' (conj HP' (conj C6B (conj AEF' (conj SO' (conj PAY' (conj CFG'
          (conj IB1 (conj IB2' (conj IB3' (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST' (conj AUX'
          _)))))))))))))))))))))).
    lazymatch goal with
    | |- _ /\ _ =>
          split; [ exact G23'
                   | destruct ASTRn as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                     unfold SU_SC_ASTR in CK |- *;
                     eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
                     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB|];
                     replace (Z.of_nat (cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 saK])) with 40001
                       by (vm_compute; reflexivity);
                     clear - CE AL; lia ]
    | |- _ => exact G23'
    end.
  Qed.

   
  Lemma h_rel_empty58U : h_rel hp h_empty (0, 0, 0).
  Proof using LR_HP_NONE.
    unfold h_rel. cbn. repeat split; try lia. apply (proj2 (LR_HP_NONE 0)). reflexivity.
  Qed.

  

  Lemma forget58U : forall (F : actxSU) (d3 d4 : DS) (st3 st4 : PState) (m3 m4 : mem) (c : vmc) (LA LBL3 LBL4 : list block)
      (slot : N) (g : GzStateS.gzst) (X : Z -> Prop) (Q : machine_state -> Prop)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> vmc_wf c ->
    librep m3 d3 (pws c) LA LBL3 -> RHEAP st3 (ac_lb F ++ LA ++ LBL3) m3 -> List.NoDup (map fst (d_blocks d3)) ->
    (slot < 16)%N -> h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g) ->
    MemInvSUcNL hp F d4 st4 m4 c LA LBL4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d4))) ->
    GzArmCallSU.zlift_exitU d3 d4 -> d_blocks d4 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d3) ->
    GzRdErrno.erange (DslZlibS.zt_errno (d_t d4)) ->    
    LBL4 = LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d3) LBL3 ->
    USpPres.rpres ((ac_lb F ++ LA) ++ LBL3) (ac_sp F - SU_DS_FRAME)
      (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RATP) a) m3 m4 ->
    (forall a, X a -> exists b k, In b (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d3) LBL3 b = Some k
                                  /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    (forall (m5 : mem) (y5 y6 y10 y13 y14 y15 y16 y17 : word),
       MemInvSUc librep hp F (sd_h d4 (forget_slot slot (d_h d4))) st4 m5
         (set_h c (HclearListS.hclear_list (mv_h c) (N.to_nat slot))) ->
       munch [(ac_sp F + SU_V_OFF + VH_OFF + 24 * Z.of_N slot, ac_sp F + SU_V_OFF + VH_OFF + 24 * Z.of_N slot + 24)] m4 m5 ->
       wmono psegsUS m4 m5 -> presSU F (winArmSU F) m4 m5 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_SF) x2 x3 x4 y5 y6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 y10 (Z_to_bv 64 5)
                             (Z_to_bv 64 (nthN slot (pws c) 0)) y13 y14 y15 y16 y17 (Z_to_bv 64 1) x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
                        FR (Z_to_bv 64 S58_TAIL) fc None m5 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 x10 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 (nthN slot (pws c) 0)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     FR (Z_to_bv 64 S58_FORGET) fc None m4 (seg_rom psegsUS)).
  Proof using LR_BLKS LR_DROP_GZ LR_HP_NONE LR_HP_NZ LR_KINDS LR_ZTINV.
    intros F d3 d4 st3 st4 m3 m4 c LA LBL3 LBL4 slot g X Q x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK WFC LR3 HP3 NDID SL HPG NL4 ZX DB4 ER4 LBL4E RP XG K.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof NL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & C6B4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4
                       & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & G234).
    lazymatch type of G234 with _ /\ _ => destruct G234 as [G234 ASTR4] | _ => idtac end.
    destruct (SU_A37_proof.zlift_exit_fields38 d3 d4 ZX) as (DH43 & DA43 & DS43 & DT43).
    pose proof REL4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR
                        & _ & _).
    pose proof (wf_h_len c WFC) as HLC. unfold NHANDLES in HLC.
    pose proof (vw_h_len _ WF4) as HL4. rewrite DH43 in HL4.
    assert (SLL : (N.to_nat slot < length (mv_h c))%nat) by (rewrite HLC; lia).
    set (pv := nthN slot (pws c) 0) in *.
     
    assert (SLOTM : forall j gj, (j < 16)%N -> h_p (nthN j (d_h d3) h_empty) = Some (ZO_gz gj) ->
                      exists n, nth_error (mv_h c) (N.to_nat j) = Some (5, nthN j (pws c) 0, n)).
    { intros j gj Hj Gj.
      assert (JL : (N.to_nat j < length (mv_h c))%nat) by (rewrite HLC; lia).
      pose proof (hs_rel_nth hp (d_h d4) (mv_h c) (N.to_nat j) h_empty hzero HSR ltac:(rewrite DH43, HL4; lia)) as HR.
      rewrite (hget0_siteSU_proof.pws_nthN_hppU c j JL).
      rewrite (nth_error_nth' (mv_h c) hzero JL).
      destruct (nth (N.to_nat j) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR |- *.
      destruct HR as (HK & _ & _ & _).
      assert (EJ : In (nthN j (d_h d3) h_empty) (d_h d3)) by (rewrite nthN_nth; apply nth_In; lia).
      pose proof (proj1 (LR_KINDS m3 d3 (pws c) LA LBL3 LR3) _ EJ) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      assert (KJ : h_kind (nthN j (d_h d3) h_empty) = K_GZ) by (apply (proj2 KGZ); exists gj; exact Gj).
      assert (KJ' : h_kind (nth (N.to_nat j) (d_h d3) h_empty) = 5) by (rewrite <- nthN_nth; exact KJ).
      rewrite DH43 in HK. assert (K5 : k = 5) by congruence. subst k. exists n. rewrite K5. reflexivity. }
    unfold S58_FORGET. eapply ss58_fg.
    eapply (U_slot_forget_SU_proof.U_slot_forget_SU_proof Q (ac_sp F + SU_V_OFF) 5 pv c m4 FR fc).
    - exact V4.
    - exact WFC.
    - unfold SU_V_OFF. clear - A16. Z.div_mod_to_equations. lia.
    - unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. clear - ALO ARS AL AR. lia.
    - unfold VSIZE, SU_V_OFF, SU_TR_FRAME in *. clear - ATR AB47. lia.
    - exact MEMI4.
    - lia.
    - unfold pv. rewrite (hget0_siteSU_proof.pws_nthN_hppU c slot SLL).
      pose proof (proj1 (Forall_forall _ _) (wf_h c WFC) _ (nth_In (mv_h c) hzero SLL)) as HW.
      destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n]. cbn in HW |- *. unfold zi31, zu64 in HW. lia.
    -  
      intros NO. exfalso. apply (NO (Z.of_N slot)); [lia|]. unfold U_slot_forget_SU.slot_is.
      replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia.
      exact (SLOTM slot g SL HPG).
    -  
      intros i Hi SI NB m5 y10 y13 y14 y15 y16 y17 y5 y6 V5 MU5 WM5 MI5.
      assert (JS : i = Z.of_N slot).
      { destruct SI as (n & SI).
        assert (IL : (Z.to_nat i < length (mv_h c))%nat) by (rewrite HLC; lia).
        pose proof (hs_rel_nth hp (d_h d4) (mv_h c) (Z.to_nat i) h_empty hzero HSR ltac:(rewrite DH43, HL4; lia)) as HR.
        rewrite (nth_error_nth' (mv_h c) hzero IL) in SI. injection SI as SI.
        rewrite SI in HR. cbn in HR. destruct HR as (HK & HPP & _ & _).
        rewrite DH43 in HK, HPP.
        set (ej := nth (Z.to_nat i) (d_h d3) h_empty) in *.
        assert (EJ : In ej (d_h d3)) by (unfold ej; apply nth_In; lia).
        pose proof (proj1 (LR_KINDS m3 d3 (pws c) LA LBL3 LR3) _ EJ) as (_ & _ & _ & _ & _ & _ & KGZ & _).
        destruct (proj1 KGZ ltac:(rewrite <- HK; reflexivity)) as (gj & Gj).
        assert (ENj : nthN (Z.to_N i) (d_h d3) h_empty = ej) by (unfold ej; rewrite nthN_nth; f_equal; lia).
        assert (PWj : nthN (Z.to_N i) (pws c) 0 = pv).
        { rewrite (hget0_siteSU_proof.pws_nthN_hppU c (Z.to_N i) ltac:(lia)).
          replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia. rewrite SI. reflexivity. }
        assert (UQ : Z.to_N i = slot).
        { apply (gz_slot_unique58U st3 m3 d3 (pws c) LA LBL3 (ac_lb F ++ LA) (Z.to_N i) slot gj g LR3 NDID);
            [rewrite <- app_assoc; exact HP3| lia| exact SL| rewrite ENj; exact Gj| exact HPG| rewrite PWj; reflexivity]. }
        rewrite <- UQ. lia. }
      subst i. replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) in V5 by lia.
      set (c5 := set_h c (HclearListS.hclear_list (mv_h c) (N.to_nat slot))) in *.
      assert (V5' : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5) by exact V5. clear V5.
      set (d5 := sd_h d4 (forget_slot slot (d_h d4))) in *.
      set (SA := ac_sp F + SU_V_OFF + VH_OFF + 24 * Z.of_N slot) in *.
      assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
      assert (STK5 : stk psegsUS m5 (ac_lo F) (ac_sp F))
        by (eapply SU_A36_proof.stk_wmono36; [exact ST4| exact WM5| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
      assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(SA, SA + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold SA, VH_OFF, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *;
          clear - SL ALO ARS; lia. }
      assert (C5E : c5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_hset.hset_c c slot 0 0 0).
      { unfold c5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_hset.hset_c. rewrite (HclearListS.hclear_list_set_nth (mv_h c) (N.to_nat slot) SLL). reflexivity. }
      assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5).
      { rewrite C5E. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_hset.vm_rel_hset hp (ac_pay F) (ac_cfg F) d4 c slot h_empty 0 0 0 REL4 h_rel_empty58U). }
      assert (WF5 : vm_wf d5).
      { unfold d5. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.vm_wf_set_h; [exact WF4| |].
        - unfold forget_slot. rewrite length_set_nthN. exact (vw_h_len _ WF4).
        - unfold forget_slot. rewrite set_nthN_set_nth.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact (vw_h _ WF4)| cbn; lia]. }
      assert (DH5 : d_h d5 = set_nthN slot (d_h d3) h_empty) by (unfold d5; cbn; unfold forget_slot; rewrite DH43; reflexivity).
      assert (NL5 : MemInvSUcNL hp F d5 st4 m5 c5 LA LBL4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5)))).
      { apply (minvnl_reframeH58U F d4 d5 st4 m4 m5 [(SA, SA + 24)] c c5 LA LBL4 _ AOK NL4 MU5 WM5 WB MI5 STK5 V5' REL5 WF5);
          try reflexivity.
        apply (gz23_clear58U d4 d5 slot G234); [unfold d5; reflexivity| reflexivity]. }
       
      destruct (LR_BLKS m3 d3 (pws c) LA LBL3 LR3) as (PERM3 & LREL3).
      assert (NDG : List.NoDup (GzStateS.gz_blks g)).
      { pose proof (Permutation_NoDup PERM3 NDID) as NDS.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
        pose proof (GzInHeapS.nodup_flat_map_in _ _
                      (fun e0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e0)) _
                      (nthN slot (d_h d3) h_empty) ltac:(rewrite nthN_nth; apply nth_In; lia) NDS) as H.
        cbv beta in H. rewrite HPG in H. exact H. }
      assert (LR5 : librep m5 d5 (pws c5) LA LBL4).
      { unfold c5. rewrite (pws_clear58U c slot SLL), LBL4E.
        apply (LR_DROP_GZ m3 m5 d3 d5 (pws c) LA LBL3 slot g (DslZlibS.zt_sys (d_t d4)) (DslZlibS.zt_errno (d_t d4)) LR3 SL HPG
                 DH5 DT43 DA43 DB4 NDID).
        - change (d_blocks d5) with (d_blocks d4). rewrite DB4, DH5.
          apply perm_drop58U; [rewrite HL4; lia| exact HPG| exact NDG| exact PERM3].
        - exact (ztinv_clear58U d3 d5 slot _ _ (LR_ZTINV _ _ _ _ _ LR3) DH5 DT43 ER4).
        - intros a Ha.
          eapply (drop_frame58U (ac_lb F ++ LA) LA LBL3 (d_blocks d3) (GzStateS.gz_blks g) X st3 m3 m4 m5 _ SA);
            [rewrite <- app_assoc; exact HP3| intros b Hb; apply in_or_app; right; exact Hb| exact LREL3| exact NDID
            | exact RP| exact XG| | exact MU5| exact WM5| exact Ha].
          unfold SA, VH_OFF, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. clear - ALO ARS AL SL. lia. }
      assert (MC5 : MemInvSUc librep hp F d5 st4 m5 c5).
      { apply (proj2 (MemInvSUc_NL librep hp F d5 st4 m5 c5)). exists LA, LBL4. split; [exact NL5| exact LR5]. }
      assert (PR45 : presSU F (winArmSU F) m4 m5).
      { eapply SU_A36_proof.presSU_of_munch36; [| | | exact MU5| exact WM5|].
        - intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
            as (_ & _ & _ & R4 & _). clear - R4 Hr ALO AL. lia.
        - clear - ALO AL AR. unfold GLOBALS_TOP. lia.
        - unfold ARM_STACK_SU in *. clear - ARS. lia.
        -  
          repeat constructor; cbn [fst snd] in *; unfold winVSU, SA, VH_OFF, SU_V_OFF, SU_DS_FRAME in *; clear - H SL; lia. }
      rewrite (ret_pc_even S58_RET_SF) by (unfold S58_RET_SF; cbn; lia).
      apply ss58_fr.
      exact (K m5 y5 y6 y10 y13 y14 y15 y16 y17 MC5 MU5 WM5 PR45).
  Qed.

  

  Lemma tail58U : forall (F : actxSU) (d0 d : DS) (m0 : mem) (sv : list word) (st : PState) (m : mem) (c : vmc)
      (lc : list byte) (v : N) (r cl k : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c -> length sv = 13%nat ->
    rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) ([CB 248 lc] ++ map C8 sv) ->
    presSU F (winArmSU F) m0 m -> mf k d0 d -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    (v < 3)%N -> -2^31 <= r < 2^31 -> 0 <= cl <= 1 ->
    implM psegsUS (tail58U_m v r cl d) st (arm_postSU librep hp F 58 d0 m0 sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               (Z_to_bv 64 (Z.of_N v)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 cl) (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26
               x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S58_TAIL) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_FRAME_S LR_VM NFDS NOTE.
    intros F d0 d m0 sv st m c lc v r cl k x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
           x31 FR fc AOK MC LSV FRM PR0 MF0 K0 KO OB FC VR RR CLR.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRt] | _ => idtac end.
    assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
    assert (TSYSB : TrampSysStmt.SYS_END AddrUS.d_fabsent <= ac_lo F) by (unfold TrampSysStmt.SYS_END; clear - IMGH; lia).
     
    unfold tail58U_m.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_t.
    pose proof NFDS as NF.
    unfold TrampSysStmtSU.tramp_sysm_nfdsSU_stmt, TrampSysStmt.tramp_sysm_nfds_stmt, TrampSysStmt.sysm_getter_stmt in NF.
    assert (USP : bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) = ac_sp F - SU_DS_FRAME).
    { apply unsigned_lit. unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *. clear - ALO ARS ATR AB47 AL AR. lia. }
    eapply evt_mono.
    { eapply NF with (m := m) (s := DslZlibS.zt_sys (d_t d)) (lo := ac_lo F).
      unfold TrampSysStmt.sys_pre. rewrite USP.
      split; [| split; [| split; [| split; [| split]]]].
      - exact SYS.
      - destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST
                    ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [S4 _]. exact S4.
      - unfold ARM_STACK_SU, SU_DS_FRAME in *. lia.
      - exact MEMI.
      - left. unfold ARM_STACK_SU, SU_DS_FRAME in *. clear - TSYSB ARS. lia.
      - rewrite unsigned_lit by (unfold RATP; lia). unfold RATP. lia. }
    intros ms5 PO5. unfold TrampSysStmt.sys_post in PO5.
    destruct PO5 as (w0 & w1 & w2 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & m5
                     & -> & MU5 & WM5 & MI5 & ST5 & SYS5).
    rewrite USP in MU5. cbn [app] in MU5.
    rewrite (ret_pc_even S58_RET_NFDS) by (unfold S58_RET_NFDS; cbn; lia).
    assert (STK5 : stk psegsUS m5 (ac_lo F) (ac_sp F))
      by (eapply SU_A36_proof.stk_wmono36; [exact ST| exact WM5| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MU5| exact WM5|].
      rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. clear - TSYSB ARS. lia. }
    assert (MC5 : MemInvSUc librep hp F d st m5 c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvT.minvc_step_tsys librep hp LR_FRAME_S LR_VM F d d st m m5
                [(ac_sp F - SU_DS_FRAME - 0, ac_sp F - SU_DS_FRAME)] c c);
        first [ exact AOK | exact MC | exact WM5 | exact MI5 | exact STK5 | exact SYS5 | exact V5 | exact REL | exact WF
              | reflexivity
              | (apply SU_A35_proof.munch_swap35; exact MU5)
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                 clear - ARS; lia)
              | (match goal with |- ?G => idtac "TAIL_MC5_LEFT" G end; fail 1) ]. }
    assert (FRM5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) ([CB 248 lc] ++ map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact FRM| exact MU5| exact WM5|].
      pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV. cbn [cells_size app csize].
      cbn [disjoint_from]. unfold SU_DS_FRAME in *. clear - CSV TSYSB ARS. unfold ARM_STACK_SU in *. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_nf. apply evt_done.
    unfold tget. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    set (nf := SysState.sysm_nfds (DslZlibS.zt_sys (d_t d))) in *.
    assert (NFR : -2^31 <= nf < 2^31)
      by (pose proof (SU_A35_lib.nfds_range35 (DslZlibS.zt_sys (d_t d))) as NR; unfold nf; unfold SysState.NFD in NR;
          clear - NR; lia).
    assert (VZ : Z.of_N v < 3) by lia.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d st m5 c
                Fmt58U.FMT58U (Fmt58U.line58U v r cl nf) [PA_u (Z.of_N v); PA_i r; PA_i cl; PA_i nf]
                S58_FMT [] ([CB 248 lc] ++ map C8 sv));
        first [ exact AOK | exact MC5 | exact FRM5 | exact FC | exact OB
              | (pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                 unfold SU_DS_FRAME in *; clear - CSV; lia)
              | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
              | (unfold SU_DS_FRAME; clear; lia)
              | (unfold SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; clear - ARS; lia)
              | (cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *;
                 clear - ALO ARS ATR AB47 AL AR; lia)
              | exact fmt58U_static
              | (apply args58U_static; [exact VR| exact RR| clear - CLR; lia| exact NFR])
              | (apply Fmt58U.renders58U; clear - VZ RR CLR NFR; lia)
              | apply fp_calls58U
              | (apply line58U_len; exact VR)
              | (apply line58U_bytes; exact VR)
              | (unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia)
              | (match goal with |- ?G => idtac "TAIL_NOTE_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6
                     & -> & FC6 & Ed6 & MC6 & FRM6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6, MC6. subst d6.
     
    rewrite (ret_pc_even S58_RET_NOTE) by (unfold S58_RET_NOTE; cbn; lia).
    apply implMD_ret.
    eapply (ss58_x _ r m6 FR6 fc6); [exact RR|].
    apply evt_done.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6].
    match type of SV6 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV6 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
    assert (PR56 : presSU F (winArmSU F) m m5).
    { eapply (SU_A35_proof.presSU_tsys35 F (winArmSU F) m m5 (ac_sp F - SU_DS_FRAME)); [| | exact MU5| exact WM5].
      + intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & _ & R5). clear - R5 Hr. lia.
      + unfold ARM_STACK_SU, SU_DS_FRAME in *. clear - TSYSB ARS. lia. }
    assert (PR06 : presSU F (winArmSU F) m0 m6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply SU_A36_proof.presSU_monoG; [exact PR6| intros q X; left; exact X]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR0| exact PR56]. }
    assert (MF6 : mf (k + 1) d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (Fmt58U.line58U v r cl nf) d)).
    { eapply mf_trans; [exact MF0| | exact K0| lia].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [pose proof (line58U_len v r cl nf VR); lia| exact (proj1 (proj2 (vw_cur _ WF)))]. }
    unfold arm_postSU. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|].
    split; [exact FC6|].
    split; [destruct (r =? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
    split; [eexists; exact MC6|].
    split; [exact SV6|].
    split; [exact LO6|].
    split; [exact PR06|].
    eapply mf_arm_frame; [exact MF6| exact KO].
  Qed.

  

  Lemma call58U_K0 : forall (F : actxSU) (d d3 : DS) (st : PState) (m m3 : mem) (c3 : vmc) (sv : list word)
      (slot : N) (e : handle DslZlibS.zobj) (g : GzStateS.gzst) (pv : Z)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d3 st m3 c3 -> dinv d3 -> arm_room d -> mf 0 d d3 ->
    presSU F (winArmSU F) m m3 -> length sv = 13%nat ->
    rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) -> frm0 fc -> ExitKitUS.exit_kitSU m3 ->
    (slot < 16)%N -> e = nthN slot (d_h d3) h_empty -> h_p e = Some (ZO_gz g) -> nthN slot (pws c3) 0 = pv ->
    implM psegsUS (body58U (Some (slot, e)) 0%N d3) st
      (arm_postSU librep hp F 58 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 S58_RET_GZC) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 0) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 AddrUS.f_gzclose) fc None m3 (seg_rom psegsUS)).
  Proof using GZCLOSE LR_BLKS LR_DROP_GZ LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM LR_ZTINV NFDS NOTE.
    intros F d d3 st m m3 c3 sv slot e g pv x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
           x30 x31 FR fc AOK MC3 DI3 ROOM MF3 PR03 LSV SV3 FRM XK3 SL EE HPE PVE.
    subst pv.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof (mf_alloc_n _ _ _ MF3) as MA3. pose proof (mf_out_bytes _ _ _ MF3) as MO3.
    pose proof (mf_pc _ _ _ MF3) as MP3. pose proof (mf_fe _ _ _ MF3) as MFE3.
    pose proof MC3 as MC3'. apply (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3)) in MC3'.
    destruct MC3' as (LA & LBL & NL3 & LR3).
    pose proof NL3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3
                       & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
    lazymatch type of G233 with _ /\ _ => destruct G233 as [G233 ASTR3] | _ => idtac end.
    destruct (LR_BLKS m3 d3 (pws c3) LA LBL LR3) as (PERM3 & LREL3).
    destruct (LR_KINDS m3 d3 (pws c3) LA LBL LR3) as (_ & KG3 & _).
    assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPE).
    pose proof (KG3 slot g SL HPG3) as HINV.
    assert (NDID : List.NoDup (map fst (d_blocks d3))) by exact (proj2 (di_ids _ DI3)).
    assert (NDK3 : List.NoDup (map blk_id LBL)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as N0. rewrite !map_app in N0.
      exact (nodup_app_r58U _ _ (nodup_app_r58U _ _ N0)). }
    assert (EIN : In e (d_h d3)) by (rewrite EE, nthN_nth; apply nth_In; rewrite (vw_h_len _ WF3); lia).
    assert (NDG : List.NoDup (GzStateS.gz_blks g)).
    { pose proof (Permutation_NoDup PERM3 NDID) as NDS.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
      pose proof (GzInHeapS.nodup_flat_map_in _ _
                    (fun e0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e0)) _ e EIN NDS) as H.
      cbv beta in H. rewrite HPE in H. exact H. }
     
    pose proof HINV as ((pa & ma & ia & oa & nx & sk & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k0 & Kk & Ak & Sk) & _ & _ & _ & _ & _ & Hrg & _) & _).
    assert (K0L : In k0 LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Kk).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror K0L))))) as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PTR : 0 < nthN slot (pws c3) 0 /\ nthN slot (pws c3) 0 mod 8 = 0).
    { rewrite <- Ak. split; [exact KR1|]. clear - KR2. Z.div_mod_to_equations. lia. }
    assert (PVR : 0 <= nthN slot (pws c3) 0 < 2^64) by (clear - Ak KR1 KR3 KR4 AR; lia).
     
    assert (OKG : GzCloseRunS.gzclose_ok g).
    { exact (GzCloseHinvP.gz_hinv_closeok_of DUSImg.psegsUS
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
               (fun _ _ _ _ H => proj1 H) (fun _ _ _ _ H => proj1 H) m3 _ _ g HINV NDG). }
    destruct (GzCloseRunQ.gzclose_run_nowf_s32 GzCompRunNoWf.gz_comp_run_L_nowf GzCompRunNoWf.gz_comp_run_bufs_nowf
                GzCompRunNoWf.gz_zero_run_fine_nowf g OKG (ZHooksS.gs0 d3) eq_refl)
      as (ra0 & gh & MR & GS32 & GCFG & EVOK & GTK & NTK & RQ & PK & KEPT).
    pose proof (proj2 (proj2 XK3)) as LOC3.
     
    unfold body58U. cbv beta iota. rewrite HPE. cbv beta iota zeta.
    unfold GzCloseArmS.gzc_call, GzCloseArmS.gzc_closes. change ((0 =? 0)%N) with true. cbn [orb]. cbv iota.
     
    eapply implMD_bind.
    { eapply ZliftSExitP.implMD_tallP.
      - eapply GZCLOSE with (LB := ac_lb F ++ LA) (LBL := LBL) (p := nthN slot (pws c3) 0) (lo := ac_lo F) (B := ac_ab F).
        + apply unsigned_lit. exact PVR.
        + exact PTR.
        + unfold GzCloseS.gzclose_pre. split; [| split].
          * eapply (GzArmCallSU.minv_gz_call_pre_roomU librep hp F d3 st m3 c3 LA LBL (ac_sp F - SU_DS_FRAME)
                      GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S);
              first [ exact AOK | exact NL3 | exact LR3 | exact LR_BLKS | exact DI3 | exact FRM | exact LOC3
                    | (clear - MA3 RM2; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia)
                    | (unfold GzCloseS.GZCLOSE_STACK_S; clear; lia)
                    | (unfold GzCloseS.GZCLOSE_STACK_S, ARM_STACK_SU in *; clear - ARS; lia)
                    | (unfold GzArmCallSU.gzarm_spU; clear; lia)
                    | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                    | (unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX; clear; lia)
                    | (unfold S58_RET_GZC; vm_compute; reflexivity)
                    | (match goal with |- ?G => idtac "K0_PRE_LEFT" G end; fail 1) ].
          * exact HINV.
          * exact (GzInHeapS.gz_in_heap_slotS d3 [] LBL slot g HPG3 NDID PERM3 LREL3 NDK3).
      - exact (ZliftSExitP.zliftS_exit _ ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) d3 ra0 gh st MR). }
    intros r0 d4 st4 ms4 (POST & EA & (ps & PSL & D4E) & SO4).
    cbn [fst snd] in EA, D4E, SO4.
    unfold GzCloseS.gzclose_post_s in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m4 & LBL4
                      & EMS & GCP & KEEP4).
    subst ms4.
     
    pose proof (vw_alloc_n _ WF3) as WA3.
    assert (TK4 : d_alloc_n d4 = d_alloc_n d3 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh))).
    { rewrite D4E. change (d_alloc_n (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d3)) with (ZHooksS.gs_tick gh).
      rewrite GTK. change (ZHooksS.gs_tick (ZHooksS.gs0 d3)) with (d_alloc_n d3).
      apply ticks_small58U; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - WA3 NTK MA3 RM2; lia. }
    assert (AB4 : 0 <= d_alloc_n d4 < 2^31)
      by (rewrite TK4; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - WA3 NTK MA3 RM2; lia).
    assert (D4B : d_blocks d4 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d3)).
    { rewrite D4E.
      change (d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d3))
        with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply (rev (ZHooksS.gs_log gh)) ps (d_blocks d3)).
      apply (ZliftBremsS.rapply_brems_kept0_log (GzStateS.gz_blks g) (d_blocks d3) (d_alloc_n d3) (ZHooksS.gs_log gh) ps NDG).
      - intros b Hb. apply (Permutation_in _ (Permutation_sym PERM3)).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks. apply in_flat_map. exists e.
        split; [exact EIN| cbv beta; rewrite HPE; exact Hb].
      - exact NDID.
      - intros x Hx. apply in_map_iff in Hx. destruct Hx as (y & <- & Hy).
        exact (proj1 (Forall_forall _ _) (proj1 (di_ids _ DI3)) y Hy).
      - clear - WA3. lia.
      - exact EVOK.
      - exact PSL.
      - unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. clear - WA3 NTK MA3 RM2. lia.
      - exact (proj1 KEPT). }
    assert (ZX : GzArmCallSU.zlift_exitU d3 d4) by (rewrite D4E; unfold GzArmCallSU.zlift_exitU; reflexivity).
    pose proof GCP as ((MEMIp & STKp & AUXp & HPp & LBRp & RPp & SYSCp & ERRp & SCHEDp & KLp) & XPp & NDp & IDSp).
    assert (NDK4 : List.NoDup (map blk_id LBL4)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPp) as N0. rewrite map_app in N0.
      exact (nodup_app_r58U _ _ N0). }
    assert (LBL4E : LBL4 = LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d3) LBL).
    { apply lbl_after_close58U; [exact LREL3| exact NDID| exact NDK3| rewrite <- D4B; exact LBRp| exact NDK4| exact KEEP4]. }
     
    assert (SI : In (GzStateS.gz_self g) (GzStateS.gz_blks g)) by (unfold GzStateS.gz_blks; cbn [app]; left; reflexivity).
    assert (XG : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL) (nthN slot (pws c3) 0) g a
                            \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL) [GzStateS.gz_self g] a) ->
                 exists b k, In b (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d3) LBL b = Some k
                             /\ blk_addr k <= a < blk_addr k + blk_size k).
    { intros a [[Ha|(b & k & Hb & Hne & Hk & Hr)]|(b & k & Hb & Hk & Hr)].
      - exists (GzStateS.gz_self g), k0. split; [exact SI|]. split; [exact Kk|]. clear - Ha Ak Sk. lia.
      - exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - exists b, k. split; [destruct Hb as [<-|[]]; exact SI|]. split; [exact Hk| exact Hr]. }
    assert (XIN : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL) (nthN slot (pws c3) 0) g a
                             \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL) [GzStateS.gz_self g] a) ->
                  in_block LBL a).
    { intros a Ha. destruct (XG a Ha) as (b & k & _ & Hk & Hr). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
     
    destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d3 d4 st st4 m3 m4 c3 LA LBL LBL4 _ (ac_sp F - SU_DS_FRAME) fc' AOK
                ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; clear - ARS; lia) NL3 GCP XIN ZX AB4 SO4)
      as (NL4 & PR34 & AG34 & FRM4 & NDB4 & IDS4).
     
    assert (RR : -2^31 <= r0 < 2^31).
    { destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GERR & _).
      pose proof (proj2 KEPT GERR) as X. clear - X EA. subst. lia. }
    assert (WFC3 : vmc_wf c3).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact INB)) as BR.
      unfold rblock_range in BR. unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3); unfold zlength in *; try lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_head_range st _ m3 _ _ _ CH3 HP3
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.VAT_lengths _ _ _ V3)). }
    rewrite (unsigned_lit (ac_sp F - SU_DS_FRAME)) in RPp
      by (unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; clear - ALO ARS ATR AB47 AL AR; lia).
     
    cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
    set (d5 := sd_h d4 (forget_slot slot (d_h d4))).
     
    rewrite (ret_pc_even S58_RET_GZC) by (unfold S58_RET_GZC; cbn; lia).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_r0.
    eapply (forget58U F d3 d4 st st4 m3 m4 c3 LA LBL LBL4 slot g);
      [exact AOK| exact WFC3| exact LR3| exact HP3| exact NDID| exact SL| exact HPG3| exact NL4| exact ZX| exact D4B
      | (assert (GE4 : ZHooksS.gs_errno gh = DslZlibS.zt_errno (d_t d4)) by (rewrite D4E; reflexivity); rewrite <- GE4; refine (GzWrErrno.gzclose_m_errno ZHooksD.G0 g (ZHooksS.gs0 d3) ra0 gh _ MR); destruct (LR_ZTINV _ _ _ _ _ LR3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER3); exact ER3)
      | exact LBL4E| exact RPp| exact XG| ].
    intros m5 y5 y6 y10 y13 y14 y15 y16 y17 MC5 MU5 WM5 PR45.
    apply evt_done.
     
    pose proof MC5 as (LA5 & LBL5 & V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & CBK5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25
                       & IB35 & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & G235).
    lazymatch type of G235 with _ /\ _ => destruct G235 as [G235 ASTR5] | _ => idtac end.
    destruct (SU_A36_proof.locals_carve36 m5 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST5
                ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; clear - ARS; lia) ltac:(unfold SU_DS_FRAME; clear; lia))
      as (lc & LC5).
    pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
    assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU5| exact WM5|
        rewrite CSV; cbn [disjoint_from]; unfold VH_OFF, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - SL; lia].
      eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m4); [exact AG34| exact SV3|].
      intros a Ha. cbv beta. rewrite CSV in Ha. unfold SU_DS_SAVES_OFF in Ha. clear - Ha. lia. }
    assert (FRM5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) ([CB 248 lc] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [CB 248 lc] (map C8 sv))). split; [exact LC5|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia)
      end.
      exact SV5. }
    assert (PR05 : presSU F (winArmSU F) m m5).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR03|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR34| exact PR45]. }
    assert (PC34 : d_pc d4 = d_pc d3 /\ d_fe d4 = d_fe d3 /\ d_out_bytes d4 = d_out_bytes d3).
    { rewrite ZX. split; [reflexivity| split; reflexivity]. }
    assert (MF5 : mf (0 + (15 + 0)) d d5).
    { eapply mf_trans; [exact MF3| | clear; lia| clear; lia].
      eapply mf_trans; [| | clear; lia| clear; lia].
      - apply (SU_A36_proof.zlift_mf36 d3 d4 15 ZX); [clear; lia| |].
        + rewrite TK4. unfold GzCloseM.GZCLOSE_TICKS_S in NTK. clear - NTK. lia.
        + clear - MP3 MFE3. lia.
      - unfold d5. apply mf_sd_h58U. clear - PC34 MP3 MFE3. lia. }
    assert (OB5 : d_out_bytes d5 + 239 < 2^63).
    { change (d_out_bytes d5) with (d_out_bytes d4). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
      clear - PC34 MO3 RM3. lia. }
    eapply (tail58U F d d5 m sv st4 m5 _ lc 0%N r0 1 (0 + (15 + 0)));
      first [ exact AOK | exact MC5 | exact LSV | exact FRM5 | exact PR05 | exact MF5 | exact OB5 | exact FRM4 | exact RR
            | (clear; lia)
            | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)
            | (match goal with |- ?G => idtac "K0_TAIL_LEFT" G end; fail 1) ].
  Qed.

  

  Lemma core58U_K0 : forall (F : actxSU) (d : DS), SU_A58_case.case58U_k0 d -> arm58U_body F d.
  Proof using GZCLOSE LR_BLKS LR_DROP_GZ LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM LR_ZTINV NFDS NOTE Z58S.
    intros F d CASE. unfold arm58U_body.
    intros st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    unfold SU_A58_case.case58U_k0 in CASE.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
    assert (GT : GLOBALS_TOP <= ac_lo F) by (clear - ALO AL AR; unfold GLOBALS_TOP; lia).
    assert (LS : ac_lo F <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU in *; clear - ARS; lia).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_lo F).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr ALO. lia. }
    pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((58 =? 27)%N) with false. change ((28 <=? 58)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    lazymatch type of FSZ with _ -> _ /\ _ => rename FSZ into FSZab; pose proof (fun HL => proj1 (FSZab HL)) as FSZ | _ => idtac end. rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z58S. unfold GzCloseArmS.op_gz_close.
    rewrite S58_ENTRY_arm.
     
    destruct (SU_A36_proof.locals_C8_36 psegsUS m _ loc LOC) as (lx & ly & w8 & Llx & Lly & SPL).
    assert (CW : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 128) [C8 w8]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m _ _ 1 1 SPL) as X. cbn in X. exact X. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold wz.
    eapply (ss58_s0 _ (ac_sp F - SU_DS_FRAME) w8 m); [exact MEMI| exact CW|].
    intros m1 CZ MU1 WM1 MI1. apply evt_done.
    assert (STK1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply SU_A36_proof.stk_wmono36; [exact ST| exact WM1| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MU1| exact WM1|].
      rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME; clear; lia. }
    assert (MC1 : MemInvSUc librep hp F d st m1 c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 _ c c);
        first [ exact AOK | exact MC | exact MU1 | exact WM1 | exact MI1 | exact STK1 | exact V1 | exact REL | exact WF
              | reflexivity | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                 clear - ARS; lia)
              | (match goal with |- ?G => idtac "K0_MC1_LEFT" G end; fail 1) ]. }
    eapply implMD_bind.
    { eapply (hget58U F d st m1 c (Z_to_bv 64 0)); [exact AOK| exact MC1| exact CZ]. }
    cbv beta. intros w d2' st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & _ & MC2 & A0R & FOUND & MU2 & WM2).
    cbn [fst snd] in ED, MC2, A0R, FOUND |- *. subst d2'.
    rewrite (ret_pc_even S58_RET_HGET) by (unfold S58_RET_HGET; cbn; lia).
    assert (PVE : exists pv, pv = match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) by (eexists; reflexivity).
    destruct PVE as (pv & EPV). rewrite <- EPV in A0R |- *.
    set (pcn := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    pose proof (vw_cur _ WF) as CUR.
    assert (PCN : d_op_off d <= pcn <= d_fe d /\ d_pc d <= pcn) by (unfold pcn; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_s1. apply evt_done.
    eapply (SU_A37_proof.choice_stepSU librep hp LR_FRAME LR_VM 3%N _ F (sd_pc d pcn) st m2 (set_pc c pcn) _
              (ac_sp F - SU_DS_FRAME)); [exact AOK| exact MC2|].
    intros m3 z11 z12 z13 MC3 MU3 WM3 PR3 B1R MF3. cbv beta.
    rewrite (ret_pc_even S58_RET_U8) by (unfold S58_RET_U8; cbn; lia).
    change ((3 =? 0)%N) with false. cbv iota.
    set (d2 := sd_pc d pcn) in *. set (c2 := set_pc c pcn) in *.
    set (d3 := SU_A37_proof.chd_m d2) in *. set (c3 := set_pc c2 (u8_pc c2)) in *.
     
    assert (B1E : SU_A37_proof.chb_m d2 = SU_A58_case.b1_58U d).
    { unfold SU_A58_case.b1_58U. rewrite d1E58U. reflexivity. }
    assert (V0 : (Z.to_N (SU_A37_proof.chb_m d2) mod 3)%N = 0%N).
    { apply N2Z.inj. rewrite SU_A37_proof.choice_val by lia. rewrite B1E. exact CASE. }
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
    lazymatch type of G233 with _ /\ _ => destruct G233 as [G233 ASTR3] | _ => idtac end.
    assert (DI3 : dinv d3) by (apply SU_A36_proof.dinv_chd36; apply SU_A36_proof.dinv_sd_pc36; [exact DI| lia]).
    assert (MF03 : mf (0 + 0) d d3)
      by (apply (mf_trans 0 0 d d2 d3); [apply SU_A37_proof.mf_sd_pc; lia| exact MF3| lia| lia]).
    assert (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3|
        rewrite CSV; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; clear; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|
        rewrite CSV; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; clear; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU1| exact WM1|
        rewrite CSV; cbn [disjoint_from]; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; clear; lia]. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans|].
      - eapply SU_A36_proof.presSU_of_munch36; [exact KB| exact GT| exact LS| exact MU1| exact WM1|].
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
          unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia.
      - eapply SU_A36_proof.presSU_of_munch36; [exact KB| exact GT| exact LS| exact MU2| exact WM2|].
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
          unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia.
      - eapply SU_A36_proof.presSU_monoG; [exact PR3| intros q X; left; exact X]. }
    assert (XK3 : ExitKitUS.exit_kitSU m3).
    { apply (xk_munch58U (ac_lo F) _ m2 m3 IMGH MU3 WM3);
        [repeat constructor; cbn [fst]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; clear - ARS; lia|].
      apply (xk_munch58U (ac_lo F) _ m1 m2 IMGH MU2 WM2);
        [repeat constructor; cbn [fst]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; clear - ARS; lia|].
      apply (xk_munch58U (ac_lo F) _ m m1 IMGH MU1 WM1);
        [repeat constructor; cbn [fst]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; clear - ARS; lia| exact XK]. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    destruct w as [[slot e]|].
    -  
      cbv iota in EPV, FOUND. subst pv.
      destruct FOUND as (SL & EE & P0 & HPP & (g & HPE) & HNR & CW2).
      assert (CW3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 (h_n e))]).
      { eapply (rw_cells_transport psegsUS); [exact CW2| exact MU3| exact WM3|].
        cbn [cells_size csize disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME. clear. lia. }
      eapply (ss58_s2 _ (ac_sp F - SU_DS_FRAME) _ (SU_A37_proof.chb_m d2) (h_n e) m3);
        [exact A0R| exact B1R| exact HNR| exact MEMI3| exact CW3| | | | |].
      + intros PZ. exfalso. clear - PZ P0. lia.
      + intros _ _ q11 q12. apply evt_done. rewrite V0.
        assert (DH3 : d_h d3 = d_h d) by (unfold d3; rewrite (proj1 (proj2 (SU_A37_proof.chd_fields d2))); reflexivity).
        eapply (call58U_K0 F d d3 st m m3 c3 sv slot e g (nthN slot (pws c) 0));
          first [ exact AOK | exact MC3 | exact DI3 | exact ROOM | exact MF03 | exact PRA3 | exact LSV | exact SV3 | exact FRM
                | exact XK3 | exact SL | exact HPE | reflexivity | (rewrite DH3; exact EE)
                | (match goal with |- ?G => idtac "K0_CALL_LEFT" G end; fail 1) ].
      + intros _ VB _ q11 q12. exfalso. rewrite B1E in VB. clear - VB CASE. lia.
      + intros _ VB _ q11 q12. exfalso. rewrite B1E in VB. clear - VB CASE. lia.
      + intros _ VB q11 q12. exfalso. rewrite B1E in VB. clear - VB CASE. lia.
    -  
      cbv iota in EPV, FOUND. subst pv.
      assert (CW3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 0)]).
      { eapply (rw_cells_transport psegsUS); [exact FOUND| exact MU3| exact WM3|].
        cbn [cells_size csize disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME. clear. lia. }
      eapply (ss58_s2 _ (ac_sp F - SU_DS_FRAME) 0 (SU_A37_proof.chb_m d2) 0 m3);
        [clear; lia| exact B1R| clear; lia| exact MEMI3| exact CW3| | | | |].
      + intros _. apply evt_done. cbv beta iota. apply implMD_ret. apply evt_done.
        destruct (SU_A36_proof.locals_carve36 m3 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST3 LS
                    ltac:(unfold SU_DS_FRAME; clear; lia)) as (lc3 & LC3).
        unfold arm_postSU. do 31 eexists.
        split; [reflexivity|]. split; [exact FRM|]. split; [cbv [DSL_SKIP]; clear; lia|].
        split; [eexists; exact MC3|]. split; [exact SV3|]. split; [exact LC3|]. split; [exact PRA3|].
        eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia].
      + intros PNZ. exfalso. exact (PNZ eq_refl).
      + intros PNZ. exfalso. exact (PNZ eq_refl).
      + intros PNZ. exfalso. exact (PNZ eq_refl).
      + intros PNZ. exfalso. exact (PNZ eq_refl).
  Qed.
End SU58K0.
