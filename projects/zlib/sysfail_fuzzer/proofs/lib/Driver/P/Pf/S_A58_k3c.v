(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate S_A58_k3c to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import tr_hget_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require tr_hget_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A58_walks GzArmCallP GzArmCallPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzCallP SchedRepS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap ZliftBremsS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzCloseRunNoWf GzCloseRunS GzCloseRunQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmtS GzCloseHinvP GzInHeapS ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From Stdlib Require Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A58_case.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.


#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Lemma set_pc_wf58 : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (set_pc v x).
Proof. intros v x W X. destruct W; split; cbn; try assumption. Qed.



Lemma wfc_chpc58 : forall c, vmc_wf c -> vmc_wf (set_pc c (chpc c)).
Proof.
  intros c W. apply set_pc_wf58; [exact W|].
  pose proof (wf_frame_end c W) as R. pose proof (wf_pc c W) as R1. unfold zu64 in R, R1. unfold chpc.
  destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c)); lia.
Qed.

Lemma pc_step_eq : forall (d : DS) (c : vmc), mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  (if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1)) = sd_pc d (chpc c).
Proof.
  intros d c E3 E5. unfold chpc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
    [rewrite hget0_siteS_proof.sd_pc_same; reflexivity| reflexivity].
Qed.


Lemma bmap_inj58 : forall (bl : list (N * (bptr * Z))) (LBL : list block) b1 b2 k, List.NoDup (map blk_id LBL) ->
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

Lemma nodup_app_out58 : forall {B} (l1 l2 : list B) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros B l1. induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; cbn in *; [contradiction|].
  inversion ND as [|y ys NI ND' HY]; subst.
  destruct H1 as [<-|H1].
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.

Lemma bptr_dec58 : forall x y : bptr, {x = y} + {x <> y}.
Proof.
  intros [[a1 a2] a3] [[b1 b2] b3].
  destruct (N.eq_dec a1 b1) as [E1|E1]; [destruct (Z.eq_dec a2 b2) as [E2|E2]; [destruct (Z.eq_dec a3 b3) as [E3|E3]|]|].
  - left. subst. reflexivity.
  - right. intro E. injection E. intros. congruence.
  - right. intro E. injection E. intros. congruence.
  - right. intro E. injection E. intros. congruence.
Qed.

Lemma nthN_nth58 : forall {A} (n : N) (l : list A) (d : A), nthN n l d = nth (N.to_nat n) l d.
Proof.
  intros A n l. revert n. induction l as [|x t IH]; intros n d.
  - destruct (N.to_nat n); reflexivity.
  - cbn [nthN]. destruct (N.eqb_spec n 0) as [->|NZ]; [reflexivity|].
    rewrite IH, N2Nat.inj_pred. destruct (N.to_nat n) as [|k] eqn:E; [exfalso; apply NZ; lia| reflexivity].
Qed.

Lemma nodup_map_inj58 : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; cbn in *; [contradiction|].
  inversion ND as [|z zs NI ND' HZ]; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Lemma nodup_app_r58 : forall {B} (l1 l2 : list B), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros B l1. induction l1 as [|a l1 IH]; intros l2 ND; cbn in *; [exact ND|].
  inversion ND as [|y ys NI ND' HY]; subst. exact (IH l2 ND').
Qed.


Lemma nodup_flat_map_two : forall {A B} (f : A -> list B) (l : list A) (d0 : A) i j x, List.NoDup (flat_map f l) ->
  (i < length l)%nat -> (j < length l)%nat -> In x (f (nth i l d0)) -> In x (f (nth j l d0)) -> i = j.
Proof.
  intros A B f l d0. induction l as [|a l IH]; intros i j x ND Hi Hj Xi Xj; cbn in *; [lia|].
  destruct i as [|i]; destruct j as [|j]; [reflexivity| | |].
  - exfalso. apply (nodup_app_out58 _ _ x ND Xi). apply in_flat_map. exists (nth j l d0). split; [apply nth_In; lia| exact Xj].
  - exfalso. apply (nodup_app_out58 _ _ x ND Xj). apply in_flat_map. exists (nth i l d0). split; [apply nth_In; lia| exact Xi].
  - f_equal. apply (IH i j x); [exact (nodup_app_r58 _ _ ND)| lia| lia| exact Xi| exact Xj].
Qed.





Lemma nthN_set_or58 : forall {A} (l : list A) (i j : N) (v d : A),
  nthN j (set_nthN i l v) d = v \/ nthN j (set_nthN i l v) d = nthN j l d.
Proof.
  intros A l. induction l as [|x t IH]; intros i j v d; cbn [set_nthN nthN]; [right; reflexivity|].
  destruct (i =? 0)%N; cbn [nthN]; destruct (j =? 0)%N; auto.
Qed.


Lemma gz23_clear58 : forall (d d' : DS) (i : N),
  (forall j g, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) ->
  d_h d' = set_nthN i (d_h d) h_empty -> d_steps d' = d_steps d ->
  forall j g, (j < 16)%N -> h_p (nthN j (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g.
Proof.
  intros d d' i GZ EH ES j g Hj Hp. rewrite ES. rewrite EH in Hp.
  destruct (nthN_set_or58 (d_h d) i j h_empty h_empty) as [E|E]; rewrite E in Hp; [discriminate Hp| exact (GZ j g Hj Hp)].
Qed.

Lemma in_set_nthN58 : forall {A} (n : N) (l : list A) (v x : A), In x (set_nthN n l v) -> In x l \/ x = v.
Proof.
  intros A n l. revert n. induction l as [|y l IH]; intros n v x H; cbn in H; [destruct H|].
  destruct (n =? 0)%N; destruct H as [H|H].
  - right. symmetry. exact H.
  - left. right. exact H.
  - left. left. exact H.
  - destruct (IH _ _ _ H) as [H'|H']; [left; right; exact H'| right; exact H'].
Qed.


Lemma ztinv_clear58 : forall (d d' : DS) i s e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> d_h d' = set_nthN i (d_h d) h_empty ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e -> GzRdErrno.erange e -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d'.
Proof.
  intros d d' i s e ZI EH ET HE.
  destruct ZI as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13).
  assert (EHd : forall x, In x (d_h d') -> In x (d_h d) \/ x = h_empty)
    by (intros x Hx; rewrite EH in Hx; exact (in_set_nthN58 _ _ _ _ Hx)).
  assert (TH : DslZlibS.zt_heads (d_t d') = DslZlibS.zt_heads (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TI : DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TN : DslZlibS.zt_next_hid (d_t d') = DslZlibS.zt_next_hid (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TIH : DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TW : DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv. split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split]]]]]]]]]]].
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
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE in *. intros x g Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I12 x g Hy Hp)| discriminate Hp].
  -  
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE. rewrite ET. exact HE.
Qed.


Lemma slots_blks_clear58 : forall (h : list (handle DslZlibS.zobj)) (i : N), (N.to_nat i < length h)%nat ->
  Permutation.Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nthN i h h_empty)) ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (set_nthN i h h_empty)).
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks. induction h as [|y h IH]; intros i Hi; cbn [length] in Hi; [lia|].
  cbn [nthN set_nthN flat_map]. destruct (N.eqb_spec i 0) as [->|NZ].
  - cbn [flat_map]. apply Permutation.Permutation_refl.
  - cbn [flat_map].
    pose proof (IH (N.pred i) ltac:(rewrite N2Nat.inj_pred; lia)) as P.
    eapply Permutation.perm_trans; [apply Permutation.Permutation_app_head; exact P|].
    rewrite !app_assoc. apply Permutation.Permutation_app_tail. apply Permutation.Permutation_app_comm.
Qed.

Lemma rem1_cons_perm58 : forall b (l : list N), In b l -> Permutation.Permutation l (b :: GzRunS.gz_rem1 b l).
Proof.
  intros b l. induction l as [|a l IH]; intros H; [destruct H|]. cbn [GzRunS.gz_rem1].
  destruct (N.eqb_spec a b) as [->|NE]; [apply Permutation.Permutation_refl|].
  destruct H as [E|H]; [exfalso; exact (NE E)|].
  eapply Permutation.perm_trans; [apply Permutation.perm_skip; exact (IH H)| apply Permutation.perm_swap].
Qed.

Lemma in_rem1_ne58 : forall b c (l : list N), c <> b -> In c l -> In c (GzRunS.gz_rem1 b l).
Proof.
  intros b c l NE. induction l as [|a l IH]; intros H; [destruct H|]. cbn [GzRunS.gz_rem1].
  destruct (N.eqb_spec a b) as [->|NEa].
  - destruct H as [E|H]; [exfalso; exact (NE (eq_sym E))| exact H].
  - destruct H as [E|H]; [left; exact E| right; exact (IH H)].
Qed.


Lemma ids_brems_perm58 : forall (own : list N) (BL : list (N * (bptr * Z))), List.NoDup own ->
  (forall b, In b own -> In b (map fst BL)) ->
  Permutation.Permutation (map fst BL) (own ++ map fst (LibBlkMap.brems own BL)).
Proof.
  induction own as [|b own IH]; intros BL ND HIN; cbn [app LibBlkMap.brems]; [apply Permutation.Permutation_refl|].
  inversion ND as [|b' own' NI ND' HB]; subst.
  eapply Permutation.perm_trans; [apply (rem1_cons_perm58 b); apply HIN; left; reflexivity|].
  rewrite <- ZliftBremsS.ids_brem. apply Permutation.perm_skip. apply IH; [exact ND'|].
  intros c Hc. rewrite ZliftBremsS.ids_brem. apply in_rem1_ne58; [intros E; subst c; exact (NI Hc)| apply HIN; right; exact Hc].
Qed.


Lemma kit_cells_lo58 : forall a, ExitKitP.exit_kit_cellsP a -> a < AddrPS.img_hi.
Proof.
  intros a Ha. unfold ExitKitP.exit_kit_cellsP, RDriver_ctx.rstat_addr, RDriver_ctx.stderr_addr, ExitKitP.locale_tlsP, RATP in Ha.
  lia.
Qed.


Lemma fscan_none58 : forall k i kind p hs j, S_A58_walks.fscan k i kind p hs = None -> i <= j < i + Z.of_nat k ->
  hkd (nth (Z.to_nat j) hs hzero) = kind -> hpp (nth (Z.to_nat j) hs hzero) = p -> False.
Proof.
  induction k as [|k IH]; intros i kind p hs j H R K P; [lia|]. cbn [S_A58_walks.fscan] in H.
  destruct ((hkd (nth (Z.to_nat i) hs hzero) =? kind) && (hpp (nth (Z.to_nat i) hs hzero) =? p))%bool eqn:E; [discriminate|].
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite K, P, !Z.eqb_refl in E. discriminate.
  - exact (IH (i + 1) kind p hs j H ltac:(lia) K P).
Qed.



Module Fmt58.
  Import Strings.String.
  Open Scope string_scope.
  Definition FMT_gz_closeS : list Z := str "gz_close v=%u rc=%d closed=%d fds=%d" ++ [10; 0].
  Definition close_lineS (v : N) (r cl nf : Z) : list Z :=
    s"gz_close v=" ++ udecN v ++ s" rc=" ++ sdecZ r ++ s" closed=" ++ sdecZ cl ++ s" fds=" ++ sdecZ nf ++ nl.
  Lemma line_gz_closeS : forall (v : N) (r cl nf : Z), Z.of_N v < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= cl < 2^31 ->
    -2^31 <= nf < 2^31 ->
    renders FMT_gz_closeS [PA_u (Z.of_N v); PA_i r; PA_i cl; PA_i nf] (close_lineS v r cl nf).
  Proof. intros v r cl nf V R C NF. unfold FMT_gz_closeS, close_lineS, nl. pp_line. Qed.
End Fmt58.


Lemma ticks_small58 : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros t T0 TB; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
  rewrite IH by lia. rewrite ZliftBremsS.m32_small by lia. lia.
Qed.

Lemma cells_size_mapC8 : forall (l : list word), cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn; [reflexivity| rewrite IH; lia]. Qed.


Lemma h58_bounds : forall v payload, vmc_wf v ->
  0 <= S_A58_walks.h58_f v payload < 2^64 /\ 0 <= S_A58_walks.h58_n v payload < 2^64.
Proof.
  intros v payload W. unfold S_A58_walks.h58_f, S_A58_walks.h58_n.
  destruct (mscan 16 0 (chb v payload) 5 (mv_h v)) as [s|] eqn:M; [| lia].
  destruct (mscan_range _ _ _ _ _ _ M) as [SR _].
  pose proof (wf_h_len v W) as HL. pose proof (wf_h v W) as HW.
  assert (IN : In (nth (Z.to_nat s) (mv_h v) hzero) (mv_h v)) by (apply nth_In; rewrite HL; unfold NHANDLES; lia).
  pose proof (proj1 (Forall_forall _ _) HW _ IN) as HE.
  destruct (nth (Z.to_nat s) (mv_h v) hzero) as [[k p] n]. cbn in HE |- *. unfold zi31, zu64 in HE. lia.
Qed.



Lemma lbl_rel_ids58 : forall bl (A B : list block), LibBlkMap.lbl_rel bl A -> LibBlkMap.lbl_rel bl B ->
  map blk_id A = map blk_id B.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|x A] [|y B] HA HB; cbn [LibBlkMap.lbl_rel map] in HA, HB |- *;
    try contradiction; try reflexivity.
  destruct HA as (E1 & _ & HA'). destruct HB as (E2 & _ & HB'). f_equal; [congruence| exact (IH A B HA' HB')].
Qed.

Lemma in_lrem58 : forall b bl (LBL : list block) k, In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  intros b. induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn [LibBlkMap.lrem] in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH _ _ H)].
Qed.

Lemma in_lrems58 : forall F bl (LBL : list block) k, In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|].
  exact (in_lrem58 b bl LBL k (IH _ _ _ H)).
Qed.

Lemma nodup_lrem58 : forall b bl (LBL : list block), LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL R ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL blk R E) as P.
    pose proof (Permutation.Permutation_NoDup (Permutation.Permutation_sym (Permutation.Permutation_map blk_id P)) ND) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. exact (proj2 N1).
  - rewrite (LibBlkMap.lrem_none b bl LBL R E). exact ND.
Qed.

Lemma lrems_not58 : forall F bl (LBL : list block) k b, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In k (LibBlkMap.lrems F bl LBL) -> In b F -> LibBlkMap.bmap bl LBL b <> Some k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k b R NF NL Hk Hb BM; [destruct Hb|].
  cbn [LibBlkMap.lrems] in Hk. destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b0 bl LBL k R BM) as P.
    pose proof (Permutation.Permutation_NoDup (Permutation.Permutation_sym (Permutation.Permutation_map blk_id P)) NL) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. destruct N1 as [NI _].
    apply NI. apply in_map. exact (in_lrems58 F (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k Hk).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k b (LibBlkMap.lrem_brem_rel b0 bl LBL R)
             (LibBlkMap.NoDup_brem b0 bl NF) (nodup_lrem58 b0 bl LBL R NL) Hk Hb).
    rewrite LibBlkMap.brem_remove. rewrite (LibBlkMap.bmap_rem b0 bl LBL b NF NE R). exact BM.
Qed.

Lemma incl_ids_eq58 : forall (A B : list block), map blk_id A = map blk_id B -> List.NoDup (map blk_id B) ->
  (forall k, In k A -> In k B) -> A = B.
Proof.
  intros A B E ND I.
  assert (L : length A = length B) by (rewrite <- (length_map blk_id A), <- (length_map blk_id B), E; reflexivity).
  destruct A as [|a0 A0]; [destruct B; [reflexivity| cbn in L; discriminate L]|].
  apply (nth_ext (a0 :: A0) B a0 a0 L). intros n Hn.
  assert (IA : In (nth n (a0 :: A0) a0) B) by (apply I; apply nth_In; exact Hn).
  assert (IB : In (nth n B a0) B) by (apply nth_In; rewrite <- L; exact Hn).
  apply (nodup_map_inj58 blk_id B _ _ ND IA IB).
  rewrite <- (map_nth blk_id (a0 :: A0) a0 n), <- (map_nth blk_id B a0 n), E. reflexivity.
Qed.

Lemma lbl_after_close58 : forall (F : list N) bl (LBL LBL' : list block),
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.lbl_rel (LibBlkMap.brems F bl) LBL' -> List.NoDup (map blk_id LBL') ->
  (forall k, In k LBL -> In k LBL' \/ exists b, In b F /\ LibBlkMap.bmap bl LBL b = Some k) ->
  LBL' = LibBlkMap.lrems F bl LBL.
Proof.
  intros F bl LBL LBL' R NF NL R' NL' KEEP. symmetry.
  apply incl_ids_eq58; [| exact NL'|].
  - exact (lbl_rel_ids58 _ _ _ (LibBlkMap.lbl_rel_rems F bl LBL R) R').
  - intros k Hk. destruct (KEEP k (in_lrems58 F bl LBL k Hk)) as [H|(b & Hb & Hm)]; [exact H|].
    exfalso. exact (lrems_not58 F bl LBL k b R NF NL Hk Hb Hm).
Qed.


Lemma map_set_nth58 : forall {A B} (f : A -> B) i (l : list A) v, map f (set_nth i l v) = set_nth i (map f l) (f v).
Proof. intros A B f. induction i as [|i IH]; intros [|x l] v; cbn; try reflexivity. f_equal. apply IH. Qed.

Lemma pws_clear58 : forall (c : vmc) (j : Z), (Z.to_nat j < length (mv_h c))%nat ->
  pws (set_h c (S_A58_walks.hclear_list (mv_h c) (Z.to_nat j))) = set_nthN (Z.to_N j) (pws c) 0.
Proof.
  intros c j JL. unfold pws.
  change (mv_h (set_h c (S_A58_walks.hclear_list (mv_h c) (Z.to_nat j)))) with (HclearListS.hclear_list (mv_h c) (Z.to_nat j)).
  rewrite (HclearListS.hclear_list_set_nth (mv_h c) (Z.to_nat j) JL), map_set_nth58, set_nthN_set_nth, Z_N_nat.
  reflexivity.
Qed.


Lemma perm_drop58 : forall (h : list (handle DslZlibS.zobj)) (bl : list (N * (bptr * Z))) i g,
  (N.to_nat i < length h)%nat -> h_p (nthN i h h_empty) = Some (ZO_gz g) -> List.NoDup (GzStateS.gz_blks g) ->
  Permutation.Permutation (map fst bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h) ->
  Permutation.Permutation (map fst (LibBlkMap.brems (GzStateS.gz_blks g) bl)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (set_nthN i h h_empty)).
Proof.
  intros h bl i g HL HP ND P.
  pose proof (slots_blks_clear58 h i HL) as P2. rewrite HP in P2.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_gz g))) with (GzStateS.gz_blks g) in P2.
  assert (HIN : forall b, In b (GzStateS.gz_blks g) -> In b (map fst bl)).
  { intros b Hb. apply (Permutation.Permutation_in _ (Permutation.Permutation_sym P)).
    apply (Permutation.Permutation_in _ (Permutation.Permutation_sym P2)). apply in_or_app. left. exact Hb. }
  pose proof (ids_brems_perm58 _ _ ND HIN) as P1.
  apply (Permutation.Permutation_app_inv_l (GzStateS.gz_blks g)).
  eapply Permutation.perm_trans; [apply Permutation.Permutation_sym; exact P1|].
  eapply Permutation.perm_trans; [exact P| exact P2].
Qed.


Definition pw58 (x a : Z) : Prop :=
  ~ (x <= a < x + 24) /\ ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent).

Definition pw58g (x spl spv a : Z) : Prop := pw58 x a /\ ~ (spl <= a < spv).


Definition hide58 (P : Prop) : Prop := P.
Lemma hide58_intro : forall P : Prop, P -> hide58 P.
Proof. intros P H. exact H. Qed.


Lemma len_filter_le58 : forall {A} (f : A -> bool) (l : list A), (length (List.filter f l) <= length l)%nat.
Proof. intros A f l. induction l as [|x l IH]; cbn [List.filter length]; [lia| destruct (f x); cbn [length]; lia]. Qed.

Lemma nfds_range58 : forall s, 0 <= SysState.sysm_nfds s <= 64.
Proof.
  intros s. unfold SysState.sysm_nfds, SysState.nfds_open.
  pose proof (len_filter_le58 (fun d => negb (SysState.d_used d =? 0)) (firstn (Z.to_nat SysState.NFD) (SysState.s_fds s))) as L.
  rewrite length_firstn in L. unfold SysState.NFD in L |- *. change (Z.to_nat 64) with 64%nat in L |- *.
  generalize dependent (List.filter (fun d => negb (SysState.d_used d =? 0)) (firstn 64 (SysState.s_fds s))).
  intros l L. lia.
Qed.


Lemma udecN0_58 : udecN 0 = [48]. Proof. vm_compute. reflexivity. Qed.
Lemma sdecZ1_58 : sdecZ 1 = [49]. Proof. vm_compute. reflexivity. Qed.

Lemma close_lineS_len58 : forall r nf, 1 <= zlength (Fmt58.close_lineS 0 r 1 nf) <= 239.
Proof.
  intros r nf. unfold Fmt58.close_lineS, zlength, nl. rewrite udecN0_58, sdecZ1_58. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.sdecZ_length nf) as L3.
  cbv delta [DslBytes.byte] in L1, L3.
  generalize dependent (sdecZ r). generalize dependent (sdecZ nf). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma close_lineS_bytes58 : forall r nf, Forall (fun ch => 0 <= ch < 256) (Fmt58.close_lineS 0 r 1 nf).
Proof.
  intros. unfold Fmt58.close_lineS, nl. rewrite udecN0_58, sdecZ1_58.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.


Lemma udecN1_58 : udecN 1 = [49]. Proof. vm_compute. reflexivity. Qed.
Lemma udecN2_58 : udecN 2 = [50]. Proof. vm_compute. reflexivity. Qed.
Lemma sdecZ0_58 : sdecZ 0 = [48]. Proof. vm_compute. reflexivity. Qed.

Lemma close_lineS_len58g : forall v r cl nf, (1 <= length (udecN v) <= 20)%nat ->
  1 <= zlength (Fmt58.close_lineS v r cl nf) <= 239.
Proof.
  intros v r cl nf LU. unfold Fmt58.close_lineS, zlength, nl. cbv delta [DslBytes.byte] in *.
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.sdecZ_length cl) as L2.
  pose proof (PA_model.sdecZ_length nf) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecN v). generalize dependent (sdecZ r). generalize dependent (sdecZ cl).
  generalize dependent (sdecZ nf). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma close_lineS_bytes58g : forall v r cl nf, Forall (fun ch => 0 <= ch < 256) (udecN v) ->
  Forall (fun ch => 0 <= ch < 256) (Fmt58.close_lineS v r cl nf).
Proof.
  intros v r cl nf BU. unfold Fmt58.close_lineS, nl.
  repeat first [exact BU| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.


Lemma mf_sd_h58 : forall (d : DS) hs, d_pc d <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf 0 d (sd_h d hs).
Proof. intros d hs H. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_zapplyS58 : forall k l ps gh (d : DS), d_pc d <= d_fe d -> d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf k d (ZLiftSFacts.zapplyS l ps gh d).
Proof.
  intros k l ps gh d H1 H2. destruct d; unfold ZLiftSFacts.zapplyS; constructor; cbn in *; try reflexivity; try lia;
    try (exists []; reflexivity).
Qed.


Lemma gzclose_r_run58 : forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
  GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_r_m hk g) (GzStateS.gz_blks g)
    (fun a kept => kept = [] /\ -2^31 <= a < 2^31).
Proof.
  intros g OK MR. apply GzRunNoWf.gz_runS_of_runL_nowf.
  exact (GzRunNoWf.gz_runL_weaken_nowf 0 0 GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 _ _ _ _
           ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) ltac:(lia) (fun _ _ H => H)
           (GzCloseRunQ.gzclose_r_runL_q GzCloseRunNoWf.inf_end_free g OK MR)).
Qed.


Lemma gzclose_w_run58 : GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf ->
  GzRunNoWf.gz_zero_run_fine_stmt_nowf ->
  forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g) (GzStateS.gz_blks g)
    (fun a kept => kept = [] /\ (GzStateS.gz_s32 (GzStateS.gz_err g) -> GzStateS.gz_s32 a)).
Proof.
  intros CL CB ZF g OK MW. apply GzRunNoWf.gz_runS_of_runL_nowf.
  exact (GzCloseRunQ.gzclose_w_runL_q GzCloseRunNoWf.def_end_free CL CB ZF g OK MW).
Qed.

Section ArmS58.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.


  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_DROP_GZ : LR_DROP_GZ_lawS librep.
  Hypothesis Z58S : zstepS 58%N = GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps.

  Hypothesis GZ_COMP_L_NW : GzRunNoWf.gz_comp_run_L_stmt_nowf.
  Hypothesis GZ_COMP_BUFS_NW : GzRunNoWf.gz_comp_run_bufs_stmt_nowf.
  Hypothesis GZ_ZERO_FINE_NW : GzRunNoWf.gz_zero_run_fine_stmt_nowf.

  Hypothesis GZCLOSE : GzCloseS.gzclose_spec_s_stmt psegsS AddrPS.d_fabsent AddrPS.f_gzclose RHEAP PSpPres.rpres
    LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    LibBlkMap.bmap gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_R : GzCloseS.gzclose_r_spec_s_stmt psegsS AddrPS.d_fabsent AddrPS.f_gzclose_r RHEAP PSpPres.rpres
    LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    LibBlkMap.bmap gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_W : GzCloseS.gzclose_w_spec_s_stmt psegsS AddrPS.d_fabsent AddrPS.f_gzclose_w RHEAP PSpPres.rpres
    LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    LibBlkMap.bmap gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_R_MIS : GzCloseS.gzclose_r_mis_spec_s_stmt psegsS AddrPS.f_gzclose_r gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_W_MIS : GzCloseS.gzclose_w_mis_spec_s_stmt psegsS AddrPS.f_gzclose_w gz_defrep gz_infrep gz_rhinv.
  Hypothesis NFDS : TrampSysStmtS.tramp_sysm_nfds_stmtS.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.

  Hypothesis GZHC : GzCloseHinvP.GZ_HINV_CLOSEOK gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS).




  Lemma gz_slot_unique58 : forall s m (d : DS) ps LA LBL X i j gi gj,
    librep m d ps LA LBL -> List.NoDup (map fst (d_blocks d)) -> RHEAP s (X ++ LBL) m ->
    (i < 16)%N -> (j < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz gi) -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz gj) ->
    nthN i ps 0 = nthN j ps 0 -> i = j.
  Proof.
    intros s m d ps LA LBL X i j gi gj LR ND RH Hi Hj Gi Gj PE.
    destruct (LR_KINDS m d ps LA LBL LR) as (_ & GZ & _).
    destruct (LR_BLKS m d ps LA LBL LR) as (PERM & _).
    destruct (GZ i gi Hi Gi) as (RI & _). destruct (GZ j gj Hj Gj) as (RJ & _).
    rewrite PE in RI.
    destruct RI as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & (ki & Ki & Ai & Si) & _).
    destruct RJ as (pa' & ma' & ia' & oa' & nx' & st' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1' & pad2' & zr1' & zr2'
                    & (kj & Kj & Aj & Sj) & _).
    assert (NDL : List.NoDup (map blk_id LBL)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as N0. rewrite map_app in N0. exact (nodup_app_r58 _ _ N0). }
    pose proof (LibBlkMap.bmap_In _ _ _ _ Ki) as IKi. pose proof (LibBlkMap.bmap_In _ _ _ _ Kj) as IKj.
    assert (KE : ki = kj).
    { destruct (bptr_dec58 (blk_id ki) (blk_id kj)) as [E|NE].
      - exact (nodup_map_inj58 blk_id LBL ki kj NDL IKi IKj E).
      - exfalso.
        assert (I1 : In ki (X ++ LBL)) by (apply in_or_app; right; exact IKi).
        assert (I2 : In kj (X ++ LBL)) by (apply in_or_app; right; exact IKj).
        destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof s (X ++ LBL) m ki kj RH I1 I2 NE) as [D|D]; lia. }
    subst kj.
    pose proof (bmap_inj58 _ _ _ _ _ NDL Ki Kj) as SE.
    pose proof (Permutation.Permutation_NoDup PERM ND) as NDS.
    assert (IL : forall k g, h_p (nthN k (d_h d) h_empty) = Some (ZO_gz g) -> (N.to_nat k < length (d_h d))%nat).
    { intros k g G. rewrite nthN_nth58 in G. destruct (Nat.lt_ge_cases (N.to_nat k) (length (d_h d))) as [L|L]; [exact L|].
      rewrite nth_overflow in G by exact L. cbn in G. discriminate. }
    apply N2Nat.inj.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
    apply (nodup_flat_map_two (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e)) (d_h d) h_empty (N.to_nat i) (N.to_nat j)
             (GzStateS.gz_self gi) NDS (IL _ _ Gi) (IL _ _ Gj)).
    - rewrite nthN_nth58 in Gi. cbv beta. rewrite Gi. cbn. try unfold GzStateS.gz_blks. cbn. left. reflexivity.
    - rewrite nthN_nth58 in Gj. cbv beta. rewrite Gj, SE. cbn. try unfold GzStateS.gz_blks. cbn. left. reflexivity.
  Qed.



  Lemma hs_rel_put58 : forall hs cs i e c0, hs_rel hp hs cs -> (i < length cs)%nat -> h_rel hp e c0 ->
    hs_rel hp (set_nth i hs e) (set_nth i cs c0).
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e c0 R Hi HR; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. split; [exact HR| exact R'].
    - destruct R as [R1 R']. split; [exact R1|]. apply IH; [exact R'| lia| exact HR].
  Qed.

  Lemma hs_rel_clear58 : forall hs cs i, hs_rel hp hs cs -> (i < length cs)%nat ->
    hs_rel hp (set_nth i hs h_empty) (S_A58_walks.hclear_list cs i).
  Proof.
    intros hs cs i R Hi. change (S_A58_walks.hclear_list cs i) with (HclearListS.hclear_list cs i).
    rewrite HclearListS.hclear_list_set_nth by exact Hi. apply hs_rel_put58; [exact R| exact Hi|].
    unfold h_rel, hzero. cbn. repeat split; try lia. apply (proj2 (LR_HP_NONE 0)). reflexivity.
  Qed.


  Lemma minvnl_gz58 : forall F (d : DS) s m (c : vmc) LA LBL errv, MemInvScNL hp F d s m c LA LBL errv ->
    forall j g, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g.
  Proof.
    intros F d s m c LA LBL errv NL. unfold MemInvScNL in NL. repeat (first [ exact NL | exact (proj1 NL) | destruct NL as [_ NL] ]).
  Qed.




  Lemma minvnl_tail58 : forall F (d d' : DS) s m m1 m' (c c' : vmc) LA LBL errv x spv,
    sactx_ok F -> MemInvScNL hp F d s m c LA LBL errv ->
    ac_sp F + S_V_OFF <= x -> x + 24 <= ac_sp F + S_V_OFF + 648 -> ac_lo F <= spv <= ac_sp F ->
    munch [(x, x + 24)] m m1 -> wmono psegsS m m1 ->
    munch [(spv, spv); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] m1 m' ->
    wmono psegsS m1 m' -> mem_inv psegsS m' -> stk psegsS m' (ac_lo F) spv ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t d)) ->
    (forall j g, (j < 16)%N -> h_p (nthN j (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvScNL hp F d' s m' c' LA LBL errv.
  Proof.
    intros F d d' s m m1 m' c c' LA LBL errv x spv AOK NL X0 X1 SPV MU1 WM1 MU2 WM2 MI' STK' V' REL' WF' EAR EA ET EP EC ES EN
      SYS' GZ'.
    destruct NL as (V & REL & WF & CH & SCR & HP & CBk & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI
                    & ST & AUX & GZ0).
    lazymatch type of GZ0 with _ /\ _ => destruct GZ0 as [GZ0 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU1 WM1) as AG1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU2 WM2) as AG2.

    assert (AG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree psegsS (pw58 x) m m').
    { intros a Ha PA. destruct PA as [H1 H2]. assert (H0 : ~ (spv <= a < spv)) by lia.
      destruct (AG1 a Ha (conj H1 I)) as [E1 W1]. destruct (AG2 a Ha (conj H0 (conj H2 I))) as [E2 W2].
      split; [congruence| auto]. }
    clear AG1 AG2.

    assert (KB : forall b a, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> pw58 x a).
    { intros b a Hb Ha. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      unfold pw58, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. split; lia. }

    assert (KI : forall a, 0 <= a < AddrPS.img_hi ->
                 ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent) -> pw58 x a).
    { intros a H1 H2. unfold pw58. split; [lia| exact H2]. }
    assert (LTB : forall l, Z.of_nat (length (to_bytes l)) = zlength l)
      by (intros l; unfold to_bytes, zlength; rewrite length_map; reflexivity).

    assert (CH' : arena_chain psegsS m' (mv_arena c') (d_arena d') LA).
    { rewrite EAR, EA. eapply GzArmCallPf.arena_chain_magree; [exact AG| exact CH|]. intros b a Ib Ra.
      apply (KB b a); [apply in_or_app; right; apply in_or_app; left; exact Ib| exact Ra]. }
    assert (SC' : scratch_ok m' d' LA).
    { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCS & J1 & J2 & J3).
      unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (IN : forall p A sz, In (p, A, sz) [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                   In (p, A, sz) (ac_lb F ++ LA ++ LBL))
        by (intros p A sz Hi; apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; exact Hi).
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact SCS|]. intros a Ha. unfold PDSL_STATICS in Ha. cbn in Ha.
               apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact J1|]. intros a Ha. rewrite PA_fr_lib.zcs8192 in Ha.
               apply (KB (p1, A1, 8208) a); [apply IN; cbn; tauto| cbn; lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact J2|]. intros a Ha. rewrite PA_fr_lib.zcs16384 in Ha.
               apply (KB (p2, A2, 16400) a); [apply IN; cbn; tauto| cbn; lia]. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact J3|]. intros a Ha. rewrite PA_fr_lib.zcs32768 in Ha.
      apply (KB (p3, A3, 32784) a); [apply IN; cbn; tauto| cbn; lia]. }
    assert (HP' : RHEAP s (ac_lb F ++ LA ++ LBL) m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [| exact MU2| exact WM2|].
      - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|].
        apply Forall_cons; [left; cbn [fst]; lia| apply Forall_nil].
      - apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [| apply Forall_nil].
        right; left. cbn [fst snd]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
    assert (AEF' : aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d').
    { unfold aef_cells in *. rewrite ES, EN, EC. destruct AEF as (E1 & E2 & E3 & rest & LR & E4).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E1|]. intros a Ha. cbn in Ha. unfold PAEF_BLOCK in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E2|]. intros a Ha. cbn in Ha. unfold PAEF_BLOCK in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E3|]. intros a Ha. cbn in Ha. unfold PAEF_BLOCK in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists rest. split; [exact LR|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E4|]. intros a Ha.
        change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096 in Ha.
        unfold PAEF_EXT in Ha. apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (SO' : stdout_file m' (ps_so s)).
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| exact F4]]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact F1|]. intros a Ha. cbn in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact F3|]. intros a Ha. cbn in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (ZP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (ZC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    assert (INB' : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (PAY' : bytes_at psegsS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.bytes_at_magree; [exact AG| exact PAY|]. intros a Ha. rewrite LTB in Ha.
      apply (KB (ac_buf F) a INB'). lia. }
    assert (CFG' : bytes_at psegsS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.bytes_at_magree; [exact AG| exact CFG|]. intros a Ha. rewrite LTB in Ha.
      apply (KB (ac_buf F) a INB'). lia. }
    assert (ERR' : rw_cells psegsS m' RERRNO [C4 errv]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact ERR|]. intros a Ha. cbn in Ha. unfold RERRNO in Ha.
      apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (UP' : stdout_ptr_cells m').
    { destruct UP as [U1 U2]. unfold PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact U1|]. intros a Ha. cbn in Ha.
        unfold PGOT_STDOUT in Ha. apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact U2|]. intros a Ha. cbn in Ha.
        unfold PSTDOUT_CONST in Ha. apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (UR' : prelro_cells0 m').
    { intros a Ha. rewrite <- (UR a Ha). unfold PRELRO_LO, PRELRO_HI in Ha.
      assert (KA : pw58 x a) by (apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]).
      destruct (AG a ltac:(lia) KA) as [E _]. exact E. }
    assert (SB' : sbufs_cellsS m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsS, S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists fb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists sa. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists sw. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_lo F) spv (ac_sp F) ST ltac:(lia)) as [_ STH].
      assert (KS : forall a, spv <= a < ac_sp F -> pw58 x a)
        by (intros a Ha; unfold pw58, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; split; lia).
      pose proof (GzArmCallPf.stk_magree _ _ _ _ _ AG STH KS) as STH'.
      exact (stk_merge psegsS m' (ac_lo F) spv (ac_sp F) STK' STH' ltac:(lia)). }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [| exact MU2| exact WM2|].
      - eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|].
        apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; lia| apply Forall_nil].
      - apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; lia|]. apply Forall_cons; [| apply Forall_nil].
        cbn [fst snd]. unfold RAUXV_CELL, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact IB2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact IB3).
    assert (SYS'' : TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t d'))) by (rewrite ET; exact SYS').
    first [ exact (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj CBk (conj AEF' (conj SO' (conj PAY'
             (conj CFG' (conj IB1 (conj B2' (conj B3' (conj ERR' (conj UP' (conj UR' (conj SYS'' (conj SB' (conj MI'
             (conj ST' (conj AUX' GZ'))))))))))))))))))))))
          | refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj CBk (conj AEF' (conj SO' (conj PAY'
             (conj CFG' (conj IB1 (conj B2' (conj B3' (conj ERR' (conj UP' (conj UR' (conj SYS'' (conj SB' (conj MI'
             (conj ST' (conj AUX' (conj GZ' _)))))))))))))))))))))));
            destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
            unfold S_SC_ASTR in CK |- *;
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact CK|]; intros a Ha;
            replace (Z.of_nat (cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
            apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia] ].
  Qed.


  Lemma minvnl_tail58g : forall F (d d' : DS) s m m1 m' (c c' : vmc) LA LBL errv x spl spv,
    sactx_ok F -> MemInvScNL hp F d s m c LA LBL errv ->
    ac_sp F + S_V_OFF <= x -> x + 24 <= ac_sp F + S_V_OFF + 648 -> ac_lo F <= spl <= spv -> spv <= ac_sp F ->
    munch [(x, x + 24)] m m1 -> wmono psegsS m m1 ->
    munch [(spl, spv); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] m1 m' ->
    wmono psegsS m1 m' -> mem_inv psegsS m' -> stk psegsS m' (ac_lo F) spv ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t d)) ->
    (forall j g, (j < 16)%N -> h_p (nthN j (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvScNL hp F d' s m' c' LA LBL errv.
  Proof.
    intros F d d' s m m1 m' c c' LA LBL errv x spl spv AOK NL X0 X1 SPL SPV MU1 WM1 MU2 WM2 MI' STK' V' REL' WF' EAR EA ET EP EC ES EN
      SYS' GZ'.
    destruct NL as (V & REL & WF & CH & SCR & HP & CBk & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI
                    & ST & AUX & GZ0).
    lazymatch type of GZ0 with _ /\ _ => destruct GZ0 as [GZ0 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU1 WM1) as AG1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU2 WM2) as AG2.

    assert (AG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree psegsS (pw58g x spl spv) m m').
    { intros a Ha PA. destruct PA as [[H1 H2] H0].
      destruct (AG1 a Ha (conj H1 I)) as [E1 W1]. destruct (AG2 a Ha (conj H0 (conj H2 I))) as [E2 W2].
      split; [congruence| auto]. }
    clear AG1 AG2.

    assert (KB : forall b a, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> pw58g x spl spv a).
    { intros b a Hb Ha. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      unfold pw58g, pw58, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. split; [split|]; lia. }

    assert (KI : forall a, 0 <= a < AddrPS.img_hi ->
                 ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent) -> pw58g x spl spv a).
    { intros a H1 H2. unfold pw58g, pw58. split; [split; [lia| exact H2]| lia]. }
    assert (LTB : forall l, Z.of_nat (length (to_bytes l)) = zlength l)
      by (intros l; unfold to_bytes, zlength; rewrite length_map; reflexivity).

    assert (CH' : arena_chain psegsS m' (mv_arena c') (d_arena d') LA).
    { rewrite EAR, EA. eapply GzArmCallPf.arena_chain_magree; [exact AG| exact CH|]. intros b a Ib Ra.
      apply (KB b a); [apply in_or_app; right; apply in_or_app; left; exact Ib| exact Ra]. }
    assert (SC' : scratch_ok m' d' LA).
    { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCS & J1 & J2 & J3).
      unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (IN : forall p A sz, In (p, A, sz) [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                   In (p, A, sz) (ac_lb F ++ LA ++ LBL))
        by (intros p A sz Hi; apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; exact Hi).
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact SCS|]. intros a Ha. unfold PDSL_STATICS in Ha. cbn in Ha.
               apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact J1|]. intros a Ha. rewrite PA_fr_lib.zcs8192 in Ha.
               apply (KB (p1, A1, 8208) a); [apply IN; cbn; tauto| cbn; lia]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact J2|]. intros a Ha. rewrite PA_fr_lib.zcs16384 in Ha.
               apply (KB (p2, A2, 16400) a); [apply IN; cbn; tauto| cbn; lia]. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact J3|]. intros a Ha. rewrite PA_fr_lib.zcs32768 in Ha.
      apply (KB (p3, A3, 32784) a); [apply IN; cbn; tauto| cbn; lia]. }
    assert (HP' : RHEAP s (ac_lb F ++ LA ++ LBL) m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [| exact MU2| exact WM2|].
      - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|].
        apply Forall_cons; [left; cbn [fst]; lia| apply Forall_nil].
      - apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [| apply Forall_nil].
        right; left. cbn [fst snd]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
    assert (AEF' : aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d').
    { unfold aef_cells in *. rewrite ES, EN, EC. destruct AEF as (E1 & E2 & E3 & rest & LR & E4).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E1|]. intros a Ha. cbn in Ha. unfold PAEF_BLOCK in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E2|]. intros a Ha. cbn in Ha. unfold PAEF_BLOCK in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E3|]. intros a Ha. cbn in Ha. unfold PAEF_BLOCK in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists rest. split; [exact LR|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact E4|]. intros a Ha.
        change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096 in Ha.
        unfold PAEF_EXT in Ha. apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (SO' : stdout_file m' (ps_so s)).
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| exact F4]]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact F1|]. intros a Ha. cbn in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact F3|]. intros a Ha. cbn in Ha.
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (ZP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (ZC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    assert (INB' : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (PAY' : bytes_at psegsS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.bytes_at_magree; [exact AG| exact PAY|]. intros a Ha. rewrite LTB in Ha.
      apply (KB (ac_buf F) a INB'). lia. }
    assert (CFG' : bytes_at psegsS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.bytes_at_magree; [exact AG| exact CFG|]. intros a Ha. rewrite LTB in Ha.
      apply (KB (ac_buf F) a INB'). lia. }
    assert (ERR' : rw_cells psegsS m' RERRNO [C4 errv]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact ERR|]. intros a Ha. cbn in Ha. unfold RERRNO in Ha.
      apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (UP' : stdout_ptr_cells m').
    { destruct UP as [U1 U2]. unfold PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact U1|]. intros a Ha. cbn in Ha.
        unfold PGOT_STDOUT in Ha. apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact U2|]. intros a Ha. cbn in Ha.
        unfold PSTDOUT_CONST in Ha. apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (UR' : prelro_cells0 m').
    { intros a Ha. rewrite <- (UR a Ha). unfold PRELRO_LO, PRELRO_HI in Ha.
      assert (KA : pw58g x spl spv a) by (apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]).
      destruct (AG a ltac:(lia) KA) as [E _]. exact E. }
    assert (SB' : sbufs_cellsS m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsS, S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists fb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists sa. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      - exists sw. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity).
        apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_lo F) spv (ac_sp F) ST ltac:(lia)) as [_ STH].
      assert (KS : forall a, spv <= a < ac_sp F -> pw58g x spl spv a)
        by (intros a Ha; unfold pw58g, pw58, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; split; [split|]; lia).
      pose proof (GzArmCallPf.stk_magree _ _ _ _ _ AG STH KS) as STH'.
      exact (stk_merge psegsS m' (ac_lo F) spv (ac_sp F) STK' STH' ltac:(lia)). }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [| exact MU2| exact WM2|].
      - eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|].
        apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; lia| apply Forall_nil].
      - apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; lia|]. apply Forall_cons; [| apply Forall_nil].
        cbn [fst snd]. unfold RAUXV_CELL, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact IB2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact IB3).
    assert (SYS'' : TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t d'))) by (rewrite ET; exact SYS').
    first [ exact (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj CBk (conj AEF' (conj SO' (conj PAY'
             (conj CFG' (conj IB1 (conj B2' (conj B3' (conj ERR' (conj UP' (conj UR' (conj SYS'' (conj SB' (conj MI'
             (conj ST' (conj AUX' GZ'))))))))))))))))))))))
          | refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj CBk (conj AEF' (conj SO' (conj PAY'
             (conj CFG' (conj IB1 (conj B2' (conj B3' (conj ERR' (conj UP' (conj UR' (conj SYS'' (conj SB' (conj MI'
             (conj ST' (conj AUX' (conj GZ' _)))))))))))))))))))))));
            destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
            unfold S_SC_ASTR in CK |- *;
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG| exact CK|]; intros a Ha;
            replace (Z.of_nat (cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
            apply KI; [lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia] ].
  Qed.



  Lemma drop_frame58 : forall (LB LA LBL : list block) (bl : list (N * (bptr * Z))) (FB : list N) (X : Z -> Prop)
      s m m3 m4 m5 SP x spv,
    RHEAP s (LB ++ LBL) m -> (forall b, In b LA -> In b LB) ->
    LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
    PSpPres.rpres (LB ++ LBL) SP
      (fun a => X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a) m m3 ->
    (forall a, X a -> exists b k, In b FB /\ LibBlkMap.bmap bl LBL b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    ATOP <= x -> munch [(x, x + 24)] m3 m4 -> wmono psegsS m3 m4 ->
    munch [(spv, spv); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] m4 m5 ->
    wmono psegsS m4 m5 ->
    forall a, in_block (LibBlkMap.lrems FB bl LBL) a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) ->
      m5 (wa a) = m (wa a).
  Proof.
    intros LB LA LBL bl FB X s m m3 m4 m5 SP x spv HP SUB R NF RP XG AX MU1 WM1 MU2 WM2 a Ha.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
    assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite map_app in NDB; exact (nodup_app_r58 _ _ NDB)).

    assert (CHN : forall a, 0 <= a < 2^64 -> rclient_addr (LB ++ LBL) SP a ->
                  ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a) ->
                  ~ (x <= a < x + 24) ->
                  ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent) ->
                  m5 (wa a) = m (wa a)).
    { intros a0 A0 HC HX H1 H2. destruct (RP a0 A0 HC HX) as [E3 _].
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU1 WM1 a0 A0 (conj H1 I))
        as [E4 _].
      assert (H0 : ~ (spv <= a0 < spv)) by lia.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU2 WM2 a0 A0
                  (conj H0 (conj H2 I))) as [E5 _].
      congruence. }

    assert (XS : forall a, GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a ->
                 AddrPS.img_lo <= a < AddrPS.img_hi).
    { intros a0 HX. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
        PAEF_BLOCK, PAEF_EXT in HX.
      rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia). unfold RATP in HX. lia. }

    assert (KH : forall k a, In k (LB ++ LBL) -> blk_addr k <= a < blk_addr k + blk_size k ->
                 (forall b k', In b FB -> LibBlkMap.bmap bl LBL b = Some k' -> k <> k') ->
                 m5 (wa a) = m (wa a)).
    { intros k a0 Ik Rk NG. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik) as (R1 & R2 & R3 & R4 & R5).
      apply CHN.
      - lia.
      - right; right. exists k. split; [exact Ik| exact Rk].
      - intros [Xa|Sa].
        + destruct (XG a0 Xa) as (b & k' & Hb & Hm & Rk').
          pose proof (NG b k' Hb Hm) as NE.
          assert (IK2 : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hm)).
          assert (NI : blk_id k <> blk_id k').
          { intros E. apply NE. exact (nodup_map_inj58 blk_id (LB ++ LBL) k k' NDB Ik IK2 E). }
          destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' HP Ik IK2 NI); lia.
        + pose proof (XS a0 Sa). lia.
      - lia.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
    destruct Ha as [(k & Hk & Rk)|[(k & Hk & Rk)|Hs]].
    -
      apply (KH k a); [apply in_or_app; right; exact (in_lrems58 _ _ _ _ Hk)| exact Rk|].
      intros b k' Hb Hm E. subst k'. exact (lrems_not58 FB bl LBL k b R NF NDL Hk Hb Hm).
    -
      apply PA_fr_lib.In_lib_arena in Hk. pose proof (SUB k Hk) as IkB.
      apply (KH k a); [apply in_or_app; left; exact IkB| exact Rk|].
      intros b k' Hb Hm E. subst k'.
      assert (IK2 : In k LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Hm).
      exact (GzArmCallPf.nodup_app_ids LB LBL k k NDB IkB IK2 eq_refl).
    -
      unfold PDSL_STATICS in Hs. apply CHN.
      + lia.
      + right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      + intros [Xa|Sa].
        * destruct (XG a Xa) as (b & k' & Hb & Hm & Rk').
          assert (IK2 : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hm)).
          destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IK2) as (R1 & R2 & R3 & R4 & R5). lia.
        * unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS, PAEF_BLOCK, PAEF_EXT in Sa.
          rewrite (unsigned_lit RATP) in Sa by (unfold RATP; lia). unfold RATP in Sa. lia.
      + lia.
      + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
  Qed.



  Lemma outside_above58 : forall (W : list (Z * Z)) a, Forall (fun iv : Z * Z => ATOP <= fst iv) W -> a < ATOP -> outside W a.
  Proof.
    induction W as [|[l h] W IH]; intros a FW Ha; cbn [outside]; [exact I|].
    inversion FW as [|iv W' F1 F2]; subst. cbn [fst] in F1. split; [lia| exact (IH a F2 Ha)].
  Qed.

  Lemma mis_frame58 : forall (LB LA LBL : list block) s m m1 m' (W1 : list (Z * Z)) spv,
    RHEAP s (LB ++ LA ++ LBL) m ->
    (forall a, 0 <= a < 2^64 -> outside W1 a -> m1 (wa a) = m (wa a)) -> Forall (fun iv : Z * Z => ATOP <= fst iv) W1 ->
    munch [(spv, spv); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] m1 m' ->
    wmono psegsS m1 m' ->
    forall a, in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) ->
      m' (wa a) = m (wa a).
  Proof.
    intros LB LA LBL s m m1 m' W1 spv HP E1 FW MU2 WM2 a Ha.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (CHN : 0 <= a < 2^64 -> a < ATOP ->
                  ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent) ->
                  m' (wa a) = m (wa a)).
    { intros A0 HA H2. rewrite <- (E1 a A0 (outside_above58 W1 a FW HA)).
      assert (H0 : ~ (spv <= a < spv)) by lia.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU2 WM2 a A0
                  (conj H0 (conj H2 I))) as [E _].
      exact E. }
    destruct Ha as [(k & Hk & Rk)|[(k & Hk & Rk)|Hs]].
    - assert (Ik : In k (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hk).
      destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik) as (R1 & R2 & R3 & R4 & R5).
      apply CHN; [lia| lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
    - apply PA_fr_lib.In_lib_arena in Hk.
      assert (Ik : In k (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk).
      destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik) as (R1 & R2 & R3 & R4 & R5).
      apply CHN; [lia| lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
    - unfold PDSL_STATICS in Hs. apply CHN; [lia| lia| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
  Qed.


  Lemma core58_K3C_t2 :
    forall
      (F : actxS)
      (d : DS)
      (s : PState)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : sactx_ok F)
      (c : vmc)
      (MC : MemInvSc librep hp F d s m c)
      (DINV : dinv d)
      (ROOM : arm_room d)
      (NB0 : d_nbits d = 0)
      (SVL : length sv = 13%nat)
      (SVC : rw_cells psegsS m (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
      (LOCC : rw_cells psegsS m (ac_sp F - 336) [CB 232 loc])
      (FRM : frm0 fc)
      (FSZ : (28 <= 58)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (GROOM : gz_roomS d)
      (EXK : ExitKitP.exit_kitP m),
    let ms0 : machine_state := MS (mkR ra (wz (ac_sp F - 336)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz (ac_sp F + 480)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (S_ARM_ENTRY 58)) fc None m (seg_rom psegsS) in
    let b0 : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d) in
    let d1 : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1) in
    let w0 : option (N * handle zobj) := match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16) K_GZ (d_h d1) with
      | Some slot => Some (slot, nthN slot (d_h d1) h_empty)
      | None => None
      end in
    let b1 : Z := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1) in
    let d2 : DS := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1) in
    forall
      (LA LBL : list block)
      (V : VAT psegsS m (ac_sp F + 480) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegsS m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_ok m d LA)
      (HP : RHEAP s (ac_lb F ++ LA ++ LBL) m)
      (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m s)) ≠ Malloc.BrkUntried)
      (LR : librep m d (pws c) LA LBL)
      (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (ps_so s)),
    let payload : list byte := to_bytes (d_prog d) in
    forall
      (PAY : bytes_at psegsS m (ac_pay F) payload)
      (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d)))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR : rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d)))])
      (UP : stdout_ptr_cells m)
      (UR : prelro_cells0 m)
      (SYS : TrampSysStmtS.sys_cells m (zt_sys (d_t d)))
      (SB : sbufs_cellsS m)
      (MEMI : mem_inv psegsS m)
      (ST : stk psegsS m (ac_lo F) (ac_sp F))
      (AUX : rauxv_ok m (ac_ab F))
      (GZ : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d) g)
      (ASTRc1 : astr_okS m)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - 336)
      (ATR : ac_sp F + 1232 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (E3 : mv_pc c = d_pc d)
      (E4 : mv_op_off c = d_op_off d)
      (E5 : mv_frame_end c = d_fe d)
      (E6 : mv_cfg c = ac_cfg F)
      (E7 : mv_cfg_len c = zlength (d_cfg d))
      (E8 : mv_repeats c = d_repeats d)
      (E9 : mv_terse c = VmRep.zb (d_terse d))
      (E10 : mv_step_max c = d_step_max d)
      (E11 : mv_budget c = d_budget d)
      (E12 : mv_steps c = d_steps d)
      (E13 : mv_n_ok c = d_n_ok d)
      (E14 : mv_n_liberr c = d_n_liberr d)
      (E15 : mv_n_skip c = d_n_skip d)
      (E16 : mv_saw_liberr c = VmRep.zb (d_saw_liberr d))
      (E17 : mv_last_rc c = d_last_rc d)
      (E18 : mv_n_chk c = d_n_chk d)
      (E19 : mv_n_fail c = d_n_fail d)
      (E20 : mv_failed c = VmRep.zb (d_failed d))
      (E21 : mv_alloc_base c = d_alloc_base d)
      (E22 : mv_out_bytes c = d_out_bytes d)
      (E23 : mv_out_written c = d_out_written d)
      (E24 : mv_digest c = d_digest d)
      (E25 : mv_rng c = d_rng d)
      (E26 : mv_live c = d_live d)
      (HSR : hs_rel hp (d_h d) (mv_h c))
      (E27 : mv_bits c = d_bits d)
      (E28 : mv_nbits c = d_nbits d)
      (WP : Forall (λ b : Z, 0 <= b < 256) (d_prog d))
      (WPL : zlength (d_prog d) < 2 ^ 27)
      (WCUR : 0 <= d_op_off d <= d_pc d ∧ d_pc d <= d_fe d <= zlength (d_prog d))
      (WHL : length (d_h d) = 16%nat)
      (AL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_MIN <= ATOP)
      (BR : 0 < blk_addr (ac_buf F) ∧ blk_addr (ac_buf F) mod 16 = 0 ∧ 0 <= blk_size (ac_buf F) ∧ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP ∧ (blk_addr (ac_buf F) + blk_size (ac_buf F) <= AddrPS.img_lo ∨ AddrPS.img_hi <= blk_addr (ac_buf F)))
      (WFC : vmc_wf c)
      (LS : rw_cells psegsS m (ac_sp F - 336) [CB 112 (firstn 112 loc); CB (8 * 1) (firstn 8 (skipn 112 loc)); CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])
      (L1 : rw_cells psegsS m (ac_sp F - 336) [CB 112 (firstn 112 loc)])
      (HN : rw_cells psegsS m (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (zjunk (firstn 8 (firstn 8 (skipn 112 loc)))))])
      (L3 : rw_cells psegsS m (ac_sp F - 336 + Z.of_nat (112 + 0) + Z.of_nat (8 + 0)) [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])
      (SPB0 : 0 <= ac_sp F - 336 < 2 ^ 64)
      (PLEN : Z.of_nat (length payload) = mv_prog_len c)
      (PB : u8ro psegsS m (mv_prog c) payload)
      (DH1 : d_h d1 = d_h d)
      (B0R : 0 <= b0 < 256)
      (CHB : chb c payload = b0)
      (sl : Z)
      (M : mscan 16 0 (chb c payload) K_GZ (mv_h c) = Some sl)
      (HSC : hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16) K_GZ (d_h d1) = Some (Z.to_N sl))
      (D1E : d1 = sd_pc d (chpc c))
      (m1 : mem)
      (y13 y14 y15 y16 : word),
    let c1 : vmc := set_pc c (chpc c) in
    forall
      (V1 : VAT psegsS m1 (ac_sp F + 480) c1)
      (HN1 : rw_cells psegsS m1 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))])
      (PB1 : u8ro psegsS m1 (mv_prog c) payload)
      (MU1 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] m m1)
      (WM1 : wmono psegsS m m1)
      (MI1 : mem_inv psegsS m1)
      (FB : 0 <= S_A58_walks.h58_f c payload < 2 ^ 64)
      (NB : 0 <= S_A58_walks.h58_n c payload < 2 ^ 64)
      (CHPB : 0 <= chpc c <= mv_frame_end c)
      (WFC1 : vmc_wf c1)
      (m2 : mem)
      (y12 : word),
    let c2 : vmc := set_pc c1 (chpc c1) in
    forall
      (V2 : VAT psegsS m2 (ac_sp F + 480) c2)
      (MU2 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m1 m2)
      (WM2 : wmono psegsS m1 m2)
      (MI2 : mem_inv psegsS m2)
      (HN2 : rw_cells psegsS m2 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))])
      (CVq : chb c1 payload mod 3 = 2)
      (CHq : S_A58_walks.h58_n c payload = 2)
      (SR : 0 <= sl < 16)
      (k p n : Z)
      (EC : nth (Z.to_nat sl) (mv_h c) hzero = (k, p, n))
      (SK : k = K_GZ)
      (SL16 : (Z.to_N sl < 16)%N)
      (FPOS : 0 < S_A58_walks.h58_f c payload),
    let e : handle zobj := nth (Z.to_nat sl) (d_h d) h_empty in
    forall
      (HK : k = h_kind e)
      (HPP : hp (h_p e) p)
      (PR : 0 <= p < 2 ^ 64)
      (HN' : n = h_n e)
      (FE : S_A58_walks.h58_f c payload = p)
      (PW : nthN (Z.to_N sl) (pws c) 0 = p)
      (HKE : h_kind e = K_GZ)
      (KE : ∀ e : handle zobj, In e (d_h d) → (h_kind e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) ∧ (h_kind e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) ∧ (h_kind e = 0 → h_p e = None) ∧ (∃ pv : Z, hp (h_p e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (h_kind e = K_RAW ↔ ∃ bs : list Z, h_p e = Some (ZO_raw bs)) ∧ (h_kind e = K_ZBUF ↔ ∃ bs : list Z, h_p e = Some (ZO_zbuf bs)) ∧ (h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)) ∧ (h_kind e = K_FD ↔ ∃ fd : Z, h_p e = Some (ZO_fd fd)))
      (KGZI : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m (LibBlkMap.bmap (d_blocks d) LBL) (nthN i (pws c) 0) g)
      (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g))
      (g : GzStateS.gzst)
      (HPg : h_p e = Some (ZO_gz g))
      (EN : nthN (Z.to_N sl) (d_h d) h_empty = e)
      (W0 : w0 = Some (Z.to_N sl, e))
      (Pd1 : d_pc d1 = chpc c)
      (Fd1 : d_fe d1 = d_fe d)
      (Gd1 : d_prog d1 = d_prog d)
      (B1R : 0 <= b1 < 256)
      (CHB1 : chb c1 payload = b1)
      (HNE3 : h_n e = S_A58_walks.h58_n c payload)
      (GSM : ZtInvU.GZ_SLOT_MODE d)
      (MODEW : GzStateS.gz_mode g = GzStateS.GZ_WRITE)
      (HW3 : h_n e = GZ_W)
      (B3 : 0 <= chb c1 payload mod 3 < 3),
    let W : list (Z * Z) := [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] in
    forall
      (MU : munch W m m2)
      (WM : wmono psegsS m m2)
      (D2E : d2 = sd_pc d1 (chpc c1))
      (CH1 : d_op_off d <= chpc c <= d_fe d)
      (MP1 : mv_pc c1 = chpc c)
      (MF1 : mv_frame_end c1 = d_fe d)
      (CH2 : d_op_off d <= chpc c1 <= d_fe d)
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1)
      (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF1 : vm_wf d1)
      (WF2 : vm_wf d2)
      (EQD : ∀ (A : Type) (f : DS → A), (∀ (x : DS) (y : Z), f (sd_pc x y) = f x) → f d2 = f d)
      (PCSD : ∀ (x : DS) (y : Z), d_pc (sd_pc x y) = y)
      (PC2 : d_pc d2 = chpc c1)
      (CHc : d_pc d <= chpc c)
      (CHc1 : chpc c <= chpc c1)
      (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      (WB : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 480 + 648))
      (MC2 : MemInvSc librep hp F d2 s m2 c2)
      (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
      (NDID : List.NoDup (map fst (d_blocks d)))
      (PERM : Permutation.Permutation (map fst (d_blocks d)) (Spec.DslSpec.LibInvD.slots_blks (d_h d)))
      (LREL : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (NDG : List.NoDup (GzStateS.gz_blks g))
      (OKG : GzCloseRunS.gzclose_ok g)
      (LA2 LBL2 : list block)
      (NL2 : MemInvScNL hp F d2 s m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (d_t d2))))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (V2' : VAT psegsS m2 (ac_sp F + S_V_OFF) c2)
      (REL2' : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2' : vm_wf d2)
      (CH2' : arena_chain psegsS m2 (mv_arena c2) (d_arena d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : RHEAP s (ac_lb F ++ LA2 ++ LBL2) m2)
      (BRK2 : Malloc.c_brk (Malloc.s_ctx (ps_m s)) ≠ Malloc.BrkUntried)
      (AEF2 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so s))
      (PAY2 : bytes_at psegsS m2 (ac_pay F) (to_bytes (d_prog d2)))
      (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (d_cfg d2)))
      (IB21 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB23 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (d_t d2)))
      (SB2 : sbufs_cellsS m2)
      (MEMI2 : mem_inv psegsS m2)
      (ST2' : stk psegsS m2 (ac_lo F) (ac_sp F))
      (AUX2 : rauxv_ok m2 (ac_ab F))
      (GZ2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g)
      (ASTRc2 : astr_okS m2)
      (PERM2 : Permutation.Permutation (map fst (d_blocks d2)) (Spec.DslSpec.LibInvD.slots_blks (d_h d2)))
      (LREL2 : LibBlkMap.lbl_rel (d_blocks d2) LBL2)
      (KGZI2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m2 (LibBlkMap.bmap (d_blocks d2) LBL2) (nthN i (pws c2) 0) g)
      (DH2 : d_h d2 = d_h d)
      (DB2 : d_blocks d2 = d_blocks d)
      (DA2 : d_alloc_n d2 = d_alloc_n d)
      (HS2 : h_p (nthN (Z.to_N sl) (d_h d2) h_empty) = Some (ZO_gz g))
      (NDK2 : List.NoDup (map blk_id LBL2))
      (FP : S_A58_walks.h58_f c payload = nthN (Z.to_N sl) (pws c2) 0)
      (LOC2' : GzLocaleP.LOCALE_OK psegsS m2 (Z_to_bv 64 RATP))
      (HW2 : S_A58_walks.h58_n c payload = 2)
      (VV2 : chb c1 payload mod 3 = 2)
      (VK3 : (Z.to_N b1 mod 3)%N = 2%N)
      (ra0 : Z)
      (gh : ZHooksS.zgS)
      (MR : GzCloseM.gzclose_w_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d2) = Prog.MRet (ra0, gh))
      (GS32 : ZHooksS.gs_sched32 gh = ZHooksS.gs_sched32 (ZHooksS.gs0 d2))
      (GCFG : ZHooksS.gs_cfg gh = ZHooksS.gs_cfg (ZHooksS.gs0 d2))
      (EVOK : GzRunS.gz_events_ok (ZHooksS.gs_tick (ZHooksS.gs0 d2)) (GzStateS.gz_blks g) [] (rev (ZHooksS.gs_log gh)))
      (GTK : ZHooksS.gs_tick gh = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (ZHooksS.gs_tick (ZHooksS.gs0 d2)))
      (NTK : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh)) <= GzCloseM.GZCLOSE_TICKS_S)
      (RQ : Forall ZLiftFacts.req_okT (ZHooksS.gs_log gh))
      (PK : GzRunS.gz_peak 0 (rev (ZHooksS.gs_log gh)) <= 16)
      (KEPT : GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh)) = [] ∧ (GzStateS.gz_s32 (GzStateS.gz_err g) → GzStateS.gz_s32 ra0))
      (r0 : Z)
      (d3 : DS)
      (st3 : PState)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (F' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (LBL3 : list block)
      (GCP : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS rauxv_ok (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 RATP) (ac_lb F ++ LA2) LBL2 (λ a : Z, GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) (S_A58_walks.h58_f c payload) g a ∨ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) [GzStateS.gz_self g] a) (ac_lo F) m2 st3 d3 m3 LBL3 fc' (ac_ab F))
      (KEEP3 : ∀ k : block, In k LBL2 → In k LBL3 ∨ ∃ b : N, In b (GzStateS.gz_blks g) ∧ GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2 b = Some k)
      (EA : r0 = ra0)
      (ps : list bptr)
      (PSL : length ps = Spec.DslSpec.ZLiftFacts.nZA (ZHooksS.gs_log gh))
      (D3E : d3 = ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d2)
      (SO3 : ps_so st3 = ps_so s)
      (WA : 0 <= d_alloc_n d < 2 ^ 31)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (TK3 : d_alloc_n d3 = d_alloc_n d2 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh)))
      (AB3 : 0 <= d_alloc_n d3 < 2 ^ 31)
      (D3B : d_blocks d3 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d2))
      (ZX : GzArmCallP.zlift_exit d2 d3)
      (XIN : ∀ a : Z, GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) (S_A58_walks.h58_f c payload) g a ∨ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) [GzStateS.gz_self g] a → in_block LBL2 a)
      (MOP : ∀ (F : actxS) (d d' : DS) (s s' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block) (X : Z → Prop) (sp : Z) (fc' : bv 32), sactx_ok F → ac_lo F <= sp <= GzArmCallP.gzarm_sp F → MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (zt_errno (d_t d))) → GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS rauxv_ok (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL X (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) → (∀ a : Z, X a → in_block LBL a) → GzArmCallP.zlift_exit d d' → 0 <= d_alloc_n d' < 2 ^ 31 → ps_so s' = ps_so s → MemInvScNL hp F d' s' m' c LA LBL' (Z_to_bv 64 (zt_errno (d_t d'))) ∧ presS F (winArmS F) m m' ∧ DrvAgree.magree psegsS (λ a : Z, sp <= a) m m' ∧ frm0 fc' ∧ List.NoDup (map fst (d_blocks d')) ∧ ids_ok (d_blocks d') (d_alloc_n d'))
      (NL3 : MemInvScNL hp F d3 st3 m3 c2 LA2 LBL3 (Z_to_bv 64 (zt_errno (d_t d3))))
      (PR3 : presS F (winArmS F) m2 m3)
      (AG3 : DrvAgree.magree psegsS (λ a : Z, ac_sp F - 336 <= a) m2 m3)
      (FRM3 : frm0 fc')
      (NDB3 : List.NoDup (map fst (d_blocks d3)))
      (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3)),
    let d4 : DS := sd_h d3 (forget_slot (Z.to_N sl) (d_h d3)) in
    forall
      (V3 : VAT psegsS m3 (ac_sp F + 480) c2)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c2)
      (WF3' : vm_wf d3)
      (CH3 : arena_chain psegsS m3 (mv_arena c2) (d_arena d3) LA2)
      (SCR3 : scratch_ok m3 d3 LA2)
      (HP3 : RHEAP st3 (ac_lb F ++ LA2 ++ LBL3) m3)
      (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m st3)) ≠ Malloc.BrkUntried)
      (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3' : stdout_file m3 (ps_so st3))
      (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB31 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB32 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR3 : rw_cells psegsS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d3)))])
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (d_t d3)))
      (SB3 : sbufs_cellsS m3)
      (MEMI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F))
      (AUX3 : rauxv_ok m3 (ac_ab F))
      (GZ3 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d3) g)
      (ASTRc3 : astr_okS m3)
      (WFC2 : vmc_wf c2)
      (m4 : mem)
      (y11' y13' : word)
      (MU4 : munch [(ac_sp F + 480 + 192 + 24 * sl, ac_sp F + 480 + 192 + 24 * sl + 24)] m3 m4)
      (V4 : VAT psegsS m4 (ac_sp F + 480) (set_h c2 (S_A58_walks.hclear_list (mv_h c2) (Z.to_nat sl))))
      (FD : S_A58_walks.fscan 16 0 5 (S_A58_walks.h58_f c payload) (mv_h c2) = Some sl)
      (WM4 : wmono psegsS m3 m4)
      (MI4 : mem_inv psegsS m4)
      (JP : hpp (nth (Z.to_nat sl) (mv_h c2) hzero) = S_A58_walks.h58_f c payload)
      (JK : hkd (nth (Z.to_nat sl) (mv_h c2) hzero) = 5)
      (JR : 0 <= sl < 0 + Z.of_nat 16)
      (RR : - 2 ^ 31 <= r0 < 2 ^ 31)
      (WBf : PA_fr_lib.wbelow [(ac_sp F + 480 + 192 + 24 * sl, ac_sp F + 480 + 192 + 24 * sl + 24)] (ac_lo F) (ac_sp F + 480 + 648))
      (SYS4 : TrampSysStmtS.sys_cells m4 (zt_sys (d_t d3)))
      (STK4 : stk psegsS m4 (ac_lo F) (ac_sp F - 336))
      (ms5 : machine_state)
      (t0n t1n t2n a1n a2n a3n a4n a5n a6n a7n t3n t4n t5n t6n : word)
      (m5 : mem)
      (EMS5 : ms5 = MS (mkR (Z_to_bv 64 (S_A58_walks.P58_TAIL + 4)) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0n t1n t2n (Z_to_bv 64 (ac_sp F + 480)) (Z_to_bv 64 1) (Z_to_bv 64 (SysState.sysm_nfds (zt_sys (d_t d3)))) a1n a2n a3n a4n a5n a6n a7n (Z_to_bv 64 r0) (Z_to_bv 64 2) (Z_to_bv 64 (S_A58_walks.h58_n c payload)) s5 s6 s7 s8 s9 s10 s11 t3n t4n t5n t6n) F' (ret_pc (Z_to_bv 64 (S_A58_walks.P58_TAIL + 4))) fc' None m5 (seg_rom psegsS))
      (MU5 : munch ([(bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) - 0, bv_unsigned (Z_to_bv 64 (ac_sp F - 336))); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] ++ []) m4 m5)
      (WM5 : wmono psegsS m4 m5)
      (MI5 : mem_inv psegsS m5)
      (STK5 : stk psegsS m5 (ac_lo F) (bv_unsigned (Z_to_bv 64 (ac_sp F - 336))))
      (SYS5 : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m5 (zt_sys (d_t d3))),
    evt psegsS (λ ms' : machine_state, implM psegsS ((znote ps_so set_so_ps (DslBytes.s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))) ++ udecN 2 ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r0 ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) ++ sdecZ 1 ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (SysState.sysm_nfds (zt_sys (d_t d4))) ++ nl);;; ret (if r0 =? 0 then DSL_OK else DSL_LIBERR)) d4) st3 (arm_postS librep hp F 58 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms5.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC.
    intros F d s ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DINV ROOM NB0 SVL SVC LOCC FRM FSZ GROOM EXK ms0 b0 d1 w0 b1 d2 LA LBL V REL WF CH SCR HP BRK LR AEF1 SO payload PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ ASTRc1 A16 ALO ARS ATR AB47 INB PKC E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR E27 E28 WP WPL WCUR WHL AL BR WFC LS L1 HN L3 SPB0 PLEN PB DH1 B0R CHB sl M HSC D1E m1 y13 y14 y15 y16 c1 V1 HN1 PB1 MU1 WM1 MI1 FB NB CHPB WFC1 m2 y12 c2 V2 MU2 WM2 MI2 HN2 CVq CHq SR k p n EC SK SL16 FPOS e HK HPP PR HN' FE PW HKE KE KGZI KGZ g HPg EN W0 Pd1 Fd1 Gd1 B1R CHB1 HNE3 GSM MODEW HW3 B3 W MU WM D2E CH1 MP1 MF1 CH2 REL1 REL2 WF1 WF2 EQD PCSD PC2 CHc CHc1 ST2 WB MC2 SV2 NDID PERM LREL NDG OKG LA2 LBL2 NL2 LR2 V2' REL2' WF2' CH2' SCR2 HP2 BRK2 AEF2 SO2 PAY2 CFG2 IB21 IB22 IB23 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2' AUX2 GZ2 ASTRc2 PERM2 LREL2 KGZI2 DH2 DB2 DA2 HS2 NDK2 FP LOC2' HW2 VV2 VK3 ra0 gh MR GS32 GCFG EVOK GTK NTK RQ PK KEPT r0 d3 st3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m3 LBL3 GCP KEEP3 EA ps PSL D3E SO3 WA RM2 TK3 AB3 D3B ZX XIN MOP NL3 PR3 AG3 FRM3 NDB3 IDS3 d4 V3 REL3 WF3' CH3 SCR3 HP3 BRK3 AEF3 SO3' PAY3 CFG3 IB31 IB32 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 GZ3 ASTRc3 WFC2 m4 y11' y13' MU4 V4 FD WM4 MI4 JP JK JR RR WBf SYS4 STK4 ms5 t0n t1n t2n a1n a2n a3n a4n a5n a6n a7n t3n t4n t5n t6n m5 EMS5 MU5 WM5 MI5 STK5 SYS5. unfold ARM_STACK_S in ARS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_MIN in AL.
          subst ms5.
          rewrite (unsigned_lit (ac_sp F - 336)) in MU5, STK5 by first [exact SPB0 | lia].
          pose proof AOK as (A16k & ALOk & AROk & AABk & AB47k & INBk & PKCk). pose proof (@ATOP_lo rc) as ALk.
          unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in AROk, AABk.

          destruct GCP as ((MEMIp & STKp & AUXp & HPp & LBRp & RPp & SYSCp & ERRp & SCHEDp & KLp) & XPp & NDp & IDSp).
          assert (NDK3 : List.NoDup (map blk_id LBL3)).
          { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPp) as N0. rewrite map_app in N0.
            exact (nodup_app_r58 _ _ N0). }
          assert (LBL3E : LBL3 = LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d2) LBL2).
          { apply lbl_after_close58; [exact LREL2| rewrite DB2; exact NDID| exact NDK2| rewrite <- D3B; exact LBRp| exact NDK3|].
            intros kq Hkq. destruct (KEEP3 kq Hkq) as [Hq|(bq & Hbq & Hmq)]; [left; exact Hq| right; exists bq; split; [exact Hbq| exact Hmq]]. }

          assert (DH3 : d_h d3 = d_h d2) by (rewrite D3E; reflexivity).
          assert (DT3 : d_t d3 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) (ZHooksS.gs_sys gh)) (ZHooksS.gs_errno gh))
            by (rewrite D3E; reflexivity).
          assert (DA3 : d_arena d3 = d_arena d2) by (rewrite D3E; reflexivity).
          assert (EQ4 : forall {A} (f : DS -> A), (forall x y, f (sd_h x y) = f x) -> f d4 = f d3)
            by (intros A f Hf; unfold d4; apply Hf).
          assert (DH4 : d_h d4 = set_nthN (Z.to_N sl) (d_h d2) h_empty) by (rewrite <- DH3; reflexivity).
          assert (DT4 : d_t d4 = d_t d3) by (apply EQ4; intros x y; destruct x; reflexivity).
          assert (DA4 : d_arena d4 = d_arena d2) by (rewrite <- DA3; apply EQ4; intros x y; destruct x; reflexivity).
          assert (DB4 : d_blocks d4 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d2))
            by (rewrite <- D3B; apply EQ4; intros x y; destruct x; reflexivity).

          set (c4 := set_h c2 (S_A58_walks.hclear_list (mv_h c2) (Z.to_nat sl))) in *.
          pose proof (wf_h_len c2 WFC2) as HL2. unfold NHANDLES in HL2.
          assert (PWS4 : pws c4 = set_nthN (Z.to_N sl) (pws c2) 0) by (apply pws_clear58; rewrite HL2; lia).
          assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4).
          { pose proof REL3 as RR3. unfold vm_rel in RR3 |- *. unfold d4, c4. PA_fr_lib.dvcbn_in RR3. PA_fr_lib.dvcbn.
            vmcbn_in RR3. vmcbn.
            repeat match type of RR3 with _ /\ _ => destruct RR3 as [? RR3] end.
            repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
            unfold forget_slot. rewrite set_nthN_set_nth, Z_N_nat. apply hs_rel_clear58; [assumption| rewrite HL2; lia]. }
          assert (WF4 : vm_wf d4).
          { unfold d4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.vm_wf_set_h; [exact WF3'| |].
            - unfold forget_slot. rewrite length_set_nthN. exact (vw_h_len _ WF3').
            - unfold forget_slot. rewrite set_nthN_set_nth.
              apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact (vw_h _ WF3')| cbn; lia]. }

          assert (MU5' : munch [(ac_sp F - 336, ac_sp F - 336);
                                (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] m4 m5).
          { eapply munch_weaken; [| exact MU5]. unfold sub_fp. intros a Ha. cbn [outside app] in Ha |- *.
            destruct Ha as (H1 & H2 & _). split; [lia| split; [exact H2| exact I]]. }
          assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c4).
          { unfold VAT in *.
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree;
              [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsS _ _ _ MU5' WM5)| exact V4|].
            intros a Ha. cbn [outside]. unfold S_V_OFF in *. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
            split; [first [clear - Ha AL ALO ARS; lia | lia]| split; [first [clear - Ha AL ALO ARS; lia | lia]| exact I]]. }

          assert (NL5 : MemInvScNL hp F d4 st3 m5 c4 LA2 LBL3 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d3)))).
          { eapply (minvnl_tail58 F d3 d4 st3 m3 m4 m5 c2 c4 LA2 LBL3 _ (ac_sp F + 480 + 192 + 24 * sl) (ac_sp F - 336));
              first [ (match goal with |- forall _ _, _ -> h_p _ = Some _ -> _ => apply (gz23_clear58 d3 d4 (Z.to_N sl)); [exact (minvnl_gz58 _ _ _ _ _ _ _ _ NL3)| reflexivity| apply EQ4; intros x y; destruct x; reflexivity] end)
                | exact AOK | exact NL3 | exact MU4 | exact WM4 | exact MU5' | exact WM5 | exact MI5 | exact STK5 | exact V5
                    | exact REL4 | exact WF4 | reflexivity | exact DT4 | exact SYS5 | (unfold S_V_OFF; lia) | lia
                    | (apply EQ4; intros x y; destruct x; reflexivity) ]. }

          assert (XG : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) (S_A58_walks.h58_f c payload) g a
                                  \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) [GzStateS.gz_self g] a) ->
                       exists b k, In b (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d2) LBL2 b = Some k
                                   /\ blk_addr k <= a < blk_addr k + blk_size k).
          { assert (SI : In (GzStateS.gz_self g) (GzStateS.gz_blks g)) by (unfold GzStateS.gz_blks; cbn [app]; left; reflexivity).
            intros a [[Ha|(b & k0 & Hb & Hne & Hk & Hr)]|(b & k0 & Hb & Hk & Hr)].
            - destruct (KGZI2 (Z.to_N sl) g SL16 HS2) as (RI & _).
              destruct RI as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & (k0 & Kk & Ak & Sk) & _).
              exists (GzStateS.gz_self g), k0. split; [exact SI|]. split; [exact Kk|]. rewrite FP in Ha. lia.
            - exists b, k0. split; [exact Hb|]. split; [exact Hk| exact Hr].
            - exists b, k0. split; [destruct Hb as [<-|[]]; exact SI|]. split; [exact Hk| exact Hr]. }
          assert (LR5 : librep m5 d4 (pws c4) LA2 LBL3).
          { rewrite PWS4, LBL3E.
            apply (LR_DROP_GZ m2 m5 d2 d4 (pws c2) LA2 LBL2 (Z.to_N sl) g (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) LR2);
              [lia| exact HS2| exact DH4| rewrite DT4; exact DT3| exact DA4| exact DB4| rewrite DB2; exact NDID| | |].
            - rewrite DB4, DH4. apply perm_drop58; [rewrite (vw_h_len _ WF2), Z_N_nat; lia| exact HS2| exact NDG| exact PERM2].
            - apply (ztinv_clear58 d2 d4 (Z.to_N sl) (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh));
                [exact (LR_ZTINV _ _ _ _ _ LR2)| exact DH4| rewrite DT4; exact DT3|].
              refine (GzWrErrno.gzclose_w_m_errno ZHooksD.G0 g (ZHooksS.gs0 d2) ra0 gh _ MR).
              destruct (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER2). exact ER2.
            - intros a Ha.
              eapply (drop_frame58 (ac_lb F ++ LA2) LA2 LBL2 (d_blocks d2) (GzStateS.gz_blks g) _ s m2 m3 m4 m5 _
                       (ac_sp F + 480 + 192 + 24 * sl) (ac_sp F - 336));
                [rewrite <- app_assoc; exact HP2| intros b Hb; apply in_or_app; right; exact Hb| exact LREL2| rewrite DB2; exact NDID
                | exact RPp| exact XG| lia| exact MU4| exact WM4| exact MU5'| exact WM5| exact Ha]. }

          assert (MC5 : MemInvSc librep hp F d4 st3 m5 c4).
          { apply MemInvSc_NL. exists LA2, LBL3. split; [rewrite DT4; exact NL5| exact LR5]. }
          idtac "K3_A_DONE".

          assert (L1' : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 (firstn 112 loc)])
            by (eapply rw_cells_transport; [exact L1| exact MU| exact WM| unfold W; cbn [disjoint_from cells_size csize]; lia]).
          assert (L3' : rw_cells psegsS m2 (ac_sp F - 336 + 120) [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]).
          { eapply rw_cells_transport; [| exact MU| exact WM|].
            - match type of L3 with rw_cells _ _ ?A _ => replace (ac_sp F - 336 + 120) with A by lia end. exact L3.
            - unfold W; cbn [disjoint_from cells_size csize]; lia. }
          assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336)
                           [CB 232 (cells_bytes [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                                                 CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])]).
          { assert (M23 : rw_cells psegsS m2 (ac_sp F - 336 + 112)
                            ([C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))] ++ [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])).
            { apply (proj2 (Startup_kit.rw_cells_app psegsS m2 _ _ _)). split; [exact HN2|].
              cbn [cells_size csize]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact L3'. }
            assert (M123 : rw_cells psegsS m2 (ac_sp F - 336)
                             ([CB 112 (firstn 112 loc)] ++ ([C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))]
                                                            ++ [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]))).
            { apply (proj2 (Startup_kit.rw_cells_app psegsS m2 _ _ _)). split; [exact L1'|].
              cbn [cells_size csize]. replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) by lia. exact M23. }
            pose proof (rw_cells_merge psegsS m2 (ac_sp F - 336) []
                          [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                           CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))] [] M123) as MG.
            change (cells_size [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                                CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]) with 232%nat in MG.
            exact MG. }
          assert (PRm2 : presS F (winArmS F) m m2).
          { intros a Ha HC. split; [| intros X; apply WM; exact X].
            apply MU. rewrite wa_unsigned by lia. unfold W; cbn [outside].
            unfold pclientS, winArmS, winVS, winDS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in HC.
            destruct HC as [[H1 H2]|[HC|[HC NU]]].
            - split; [intros R; apply H2; left; first [clear - R; lia | lia]| split; [intros R; apply H2; right; first [clear - R; lia | lia]| exact I]].
            - destruct HC as (b & Hb & Hr).
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
              split; [first [clear - Hr R4 AL ALO ARS; lia | lia]| split; [first [clear - Hr R4 AL ALO ARS; lia | lia]| exact I]].
            - split; [first [clear - HC AL ALO ARS; lia | lia]| split; [first [clear - HC AL ALO ARS; lia | lia]| exact I]]. }

          assert (KEEP25 : forall A cs, rw_cells psegsS m2 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                             rw_cells psegsS m5 A cs).
          { intros A cs H HA HB.
            assert (H3 : rw_cells psegsS m3 A cs).
            { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree; [exact AG3| exact H|].
              intros a Ha. cbv beta. lia. }
            assert (H4 : rw_cells psegsS m4 A cs).
            { eapply rw_cells_transport; [exact H3| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
            eapply rw_cells_transport; [exact H4| exact MU5'| exact WM5|]. cbn [disjoint_from].
            unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
          assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
          { apply KEEP25; [exact SV2| unfold S_DS_SAVES_OFF; lia|]. rewrite cells_size_mapC8, SVL. unfold S_DS_SAVES_OFF. lia. }
          assert (LOC5 : rw_cells psegsS m5 (ac_sp F - 336)
                           [CB 232 (cells_bytes [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                                                 CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])]).
          { apply KEEP25; [exact LOC2| lia|]. cbn [cells_size csize]. lia. }

          assert (PR34 : presS F (winArmS F) m3 m4).
          { intros a Ha HC. split; [| intros X; apply WM4; exact X].
            apply MU4. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
            unfold pclientS, winArmS, winVS, winDS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in HC.
            destruct HC as [[H1 H2]|[HC|[HC NU]]].
            - intros R. apply H2. left. lia.
            - destruct HC as (b & Hb & Hr).
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
              lia.
            - lia. }
          assert (PR45 : presS F (winArmS F) m4 m5).
          { intros a Ha HC. split; [| intros X; apply WM5; exact X].
            apply MU5'. rewrite wa_unsigned by lia. cbn [outside].
            unfold pclientS, winArmS, winVS, winDS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in HC.
            destruct HC as [[H1 H2]|[HC|[HC NU]]].
            - split; [first [clear - H1; lia | lia]| split; [unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; first [clear - H1 AL ALO ARS; lia | lia]| exact I]].
            - destruct HC as (b & Hb & Hr).
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & R5).
              split; [first [clear - Hr R4 R5 AL ALO ARS; lia | lia]| split; [unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; first [clear - Hr R4 R5 AL ALO ARS; lia | lia]| exact I]].
            - split; [lia| split; [| exact I]]. intros R. apply NU. left.
              unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia. }

          rewrite <- DT4.
          replace (ret_pc (Z_to_bv 64 (S_A58_walks.P58_TAIL + 4))) with (Z_to_bv 64 (S_A58_walks.P58_TAIL + 4))
            by (apply bv_eq; unfold S_A58_walks.P58_TAIL; vm_compute; reflexivity).
          set (nf := SysState.sysm_nfds (DslZlibS.zt_sys (d_t d4))) in *.
          eapply (S_A58_walks.tr58_tail_note _ (ac_sp F + 480) nf 2 r0 1).
          apply evt_done. cbv beta.
          match goal with |- context [znote ps_so set_so_ps ?l] => change l with (Fmt58.close_lineS 2 r0 1 nf) end.
          assert (NFR : 0 <= nf <= 64) by (apply nfds_range58).
          assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16k; reflexivity).
          assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
          assert (OB4 : d_out_bytes d4 = d_out_bytes d).
          { rewrite (EQ4 _ d_out_bytes) by (intros x y; destruct x; reflexivity). rewrite D3E.
            change (d_out_bytes (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d2)) with (d_out_bytes d2).
            apply EQD. intros x y; destruct x; reflexivity. }
          pose proof ROOM as (RMa & RMb & RMc). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMc.
          pose proof (close_lineS_len58g 2 r0 1 nf ltac:(rewrite udecN2_58; cbn; lia)) as LL.
          eapply implMD_bind.
          {
            eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d4 st3 m5 c4 Fmt58.FMT_gz_closeS (Fmt58.close_lineS 2 r0 1 nf)
                      [PA_u (Z.of_N 2); PA_i r0; PA_i 1; PA_i nf] AddrPS.a_dsl_step_73 [] []).
            + exact AOK.
            + exact MC5.
            + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.rw_cells_nilG. first [clear - SPB0 ALO ARS AL ND; lia | lia].
            + unfold S_DS_FRAME. cbn [cells_size Z.of_nat]. first [clear - SPB0 ALO ARS AL ND; lia | lia].
            + exact SPD16.
            + unfold S_DS_FRAME. first [clear - SPB0 ALO ARS AL ND; lia | lia].
            + lia.
            + change (u64s []) with (cells_bytes []). apply rw_cells_bytes_at.
              apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.rw_cells_nilG. first [clear - SPB0 ALO ARS AL ND; lia | lia].
            + vm_compute. reflexivity.
            + cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app]. rewrite !Z_to_bv_unsigned.
              change (bv_modulus 64) with (2^64).

              split; [split; [clear; lia| reflexivity]|].
              split; [split; [clear - RR; lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.mod64_mod32G]|].
              split; [split; [clear; lia| reflexivity]|].
              split; [split; [clear - NFR; lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.mod64_mod32G]|].
              exact I.
            + apply Fmt58.line_gz_closeS; clear - RR NFR; lia.
            + vm_compute. reflexivity.
            + exact LL.
            + apply close_lineS_bytes58g. rewrite udecN2_58. apply Forall_cons; [lia| apply Forall_nil].
            + match goal with |- context [zlength ?l] => change (zlength l) with 0 end. unfold S_V_OFF. lia.
            + rewrite OB4. lia.
            + exact FRM3. }
          cbv beta. intros [] d6 st6 ms6 PO6.
          destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                           & MC6 & FC6 & PR6 & MU6 & WM6).
          cbn [snd] in Ed6, MC6. subst d6.
          apply implMD_ret.
          replace (ret_pc (Z_to_bv 64 (S_A58_walks.P58_TAIL + 36))) with (Z_to_bv 64 (S_A58_walks.P58_TAIL + 36))
            by (apply bv_eq; unfold S_A58_walks.P58_TAIL; vm_compute; reflexivity).
          eapply (S_A58_walks.tr58_tail_exit _ r0); [lia|].
          apply evt_done.

          assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
          { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.rw_cells_presSG F (winVS F));
              [exact SV5| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
            intros q Hq X. rewrite cells_size_mapC8, SVL in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
          assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336)
                           [CB 232 (cells_bytes [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                                                 CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])]).
          { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.rw_cells_presSG F (winVS F));
              [exact LOC5| exact PR6| unfold S_DS_FRAME; lia|].
            intros q Hq X. cbn [cells_size csize] in Hq. unfold winVS, S_V_OFF in *. lia. }
          assert (PRA6 : presS F (winArmS F) m m6).
          { eapply PA_fr_lib.presS_trans; [exact PRm2|]. eapply PA_fr_lib.presS_trans; [exact PR3|].
            eapply PA_fr_lib.presS_trans; [exact PR34|]. eapply PA_fr_lib.presS_trans; [exact PR45|].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.presS_monoG; [exact PR6| intros q X; left; exact X]. }
          assert (MF6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf (0 + 0 + 15 + 0 + 1) d
                          (PA_model.vnote_d true (Fmt58.close_lineS 2 r0 1 nf) d4)).
          { assert (PCd1 : d_pc d <= chpc c <= d_fe d) by lia.
            assert (MFa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf 0 d d1)
              by (rewrite D1E; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.mf_sd_pcG; lia).
            assert (MFb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf 0 d1 d2).
            { rewrite D2E. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqArmLibP.mf_sd_pcG.
              rewrite Pd1, Fd1. lia. }
            assert (MFc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf 15 d2 d3).
            { rewrite D3E. apply mf_zapplyS58; [rewrite PC2, (EQD _ d_fe) by (intros x y; destruct x; reflexivity); lia|].
              change (ZHooksS.gs_tick gh) with (d_alloc_n (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d2)).
              rewrite <- D3E, TK3. unfold GzCloseM.GZCLOSE_TICKS_S in NTK. lia. }
            assert (PC3 : d_pc d3 <= d_fe d3).
            { rewrite D3E. change (d_pc d2 <= d_fe d2).
              rewrite PC2, (EQD _ d_fe) by (intros x y; destruct x; reflexivity). lia. }
            assert (MFd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf 0 d3 d4) by (apply mf_sd_h58; exact PC3).
            assert (MFe : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf 1 d4
                            (PA_model.vnote_d true (Fmt58.close_lineS 2 r0 1 nf) d4)).
            { apply PA_model.vnote_d_mf; [lia|]. rewrite (EQ4 _ d_pc), (EQ4 _ d_fe) by (intros x y; destruct x; reflexivity).
              exact PC3. }
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf_trans; [| exact MFe| lia| lia].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf_trans; [| exact MFd| lia| lia].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf_trans; [| exact MFc| lia| lia].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf_trans; [exact MFa| exact MFb| lia| lia]. }
          unfold arm_postS. cbv beta iota.
          exists (Z_to_bv 64 (S_A58_walks.P58_TAIL + 36)), o0, o1, o2, (Z_to_bv 64 (ac_sp F + 480)), q0, q1, q2, q3, q4, q5, q6, q7,
            (Z_to_bv 64 r0), (Z_to_bv 64 2), (Z_to_bv 64 (S_A58_walks.h58_n c payload)), s5, s6, s7, s8, s9, s10, s11, o3, o4, o5, o6, FR6, fc6, m6,
            (cells_bytes [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                          CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]).
          split; [unfold wz, S_DS_FRAME, DSL_OK, DSL_LIBERR, S_DEPI, S_A58_walks.S_DEPI58; destruct (r0 =? 0); reflexivity|].
          split; [exact FRM6|]. split; [unfold DSL_OK, DSL_LIBERR; destruct (r0 =? 0); lia|].
          split; [eexists; exact MC6|]. split; [unfold S_DS_FRAME; exact SV6|].
          split; [unfold S_DS_FRAME; exact LOC6|]. split; [exact PRA6|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].


  Qed.

  Lemma core58_K3C_t1 :
    forall
      (F : actxS)
      (d : DS)
      (s : PState)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : sactx_ok F)
      (c : vmc)
      (MC : MemInvSc librep hp F d s m c)
      (DINV : dinv d)
      (ROOM : arm_room d)
      (NB0 : d_nbits d = 0)
      (SVL : length sv = 13%nat)
      (SVC : rw_cells psegsS m (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
      (LOCC : rw_cells psegsS m (ac_sp F - 336) [CB 232 loc])
      (FRM : frm0 fc)
      (FSZ : (28 <= 58)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (GROOM : gz_roomS d)
      (EXK : ExitKitP.exit_kitP m),
    let ms0 : machine_state := MS (mkR ra (wz (ac_sp F - 336)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz (ac_sp F + 480)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (S_ARM_ENTRY 58)) fc None m (seg_rom psegsS) in
    let b0 : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d) in
    let d1 : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1) in
    let w0 : option (N * handle zobj) := match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16) K_GZ (d_h d1) with
      | Some slot => Some (slot, nthN slot (d_h d1) h_empty)
      | None => None
      end in
    let b1 : Z := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1) in
    let d2 : DS := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1) in
    forall
      (LA LBL : list block)
      (V : VAT psegsS m (ac_sp F + 480) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegsS m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_ok m d LA)
      (HP : RHEAP s (ac_lb F ++ LA ++ LBL) m)
      (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m s)) ≠ Malloc.BrkUntried)
      (LR : librep m d (pws c) LA LBL)
      (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (ps_so s)),
    let payload : list byte := to_bytes (d_prog d) in
    forall
      (PAY : bytes_at psegsS m (ac_pay F) payload)
      (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d)))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR : rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d)))])
      (UP : stdout_ptr_cells m)
      (UR : prelro_cells0 m)
      (SYS : TrampSysStmtS.sys_cells m (zt_sys (d_t d)))
      (SB : sbufs_cellsS m)
      (MEMI : mem_inv psegsS m)
      (ST : stk psegsS m (ac_lo F) (ac_sp F))
      (AUX : rauxv_ok m (ac_ab F))
      (GZ : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d) g)
      (ASTRc1 : astr_okS m)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - 336)
      (ATR : ac_sp F + 1232 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (E3 : mv_pc c = d_pc d)
      (E4 : mv_op_off c = d_op_off d)
      (E5 : mv_frame_end c = d_fe d)
      (E6 : mv_cfg c = ac_cfg F)
      (E7 : mv_cfg_len c = zlength (d_cfg d))
      (E8 : mv_repeats c = d_repeats d)
      (E9 : mv_terse c = VmRep.zb (d_terse d))
      (E10 : mv_step_max c = d_step_max d)
      (E11 : mv_budget c = d_budget d)
      (E12 : mv_steps c = d_steps d)
      (E13 : mv_n_ok c = d_n_ok d)
      (E14 : mv_n_liberr c = d_n_liberr d)
      (E15 : mv_n_skip c = d_n_skip d)
      (E16 : mv_saw_liberr c = VmRep.zb (d_saw_liberr d))
      (E17 : mv_last_rc c = d_last_rc d)
      (E18 : mv_n_chk c = d_n_chk d)
      (E19 : mv_n_fail c = d_n_fail d)
      (E20 : mv_failed c = VmRep.zb (d_failed d))
      (E21 : mv_alloc_base c = d_alloc_base d)
      (E22 : mv_out_bytes c = d_out_bytes d)
      (E23 : mv_out_written c = d_out_written d)
      (E24 : mv_digest c = d_digest d)
      (E25 : mv_rng c = d_rng d)
      (E26 : mv_live c = d_live d)
      (HSR : hs_rel hp (d_h d) (mv_h c))
      (E27 : mv_bits c = d_bits d)
      (E28 : mv_nbits c = d_nbits d)
      (WP : Forall (λ b : Z, 0 <= b < 256) (d_prog d))
      (WPL : zlength (d_prog d) < 2 ^ 27)
      (WCUR : 0 <= d_op_off d <= d_pc d ∧ d_pc d <= d_fe d <= zlength (d_prog d))
      (WHL : length (d_h d) = 16%nat)
      (AL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_MIN <= ATOP)
      (BR : 0 < blk_addr (ac_buf F) ∧ blk_addr (ac_buf F) mod 16 = 0 ∧ 0 <= blk_size (ac_buf F) ∧ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP ∧ (blk_addr (ac_buf F) + blk_size (ac_buf F) <= AddrPS.img_lo ∨ AddrPS.img_hi <= blk_addr (ac_buf F)))
      (WFC : vmc_wf c)
      (LS : rw_cells psegsS m (ac_sp F - 336) [CB 112 (firstn 112 loc); CB (8 * 1) (firstn 8 (skipn 112 loc)); CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])
      (L1 : rw_cells psegsS m (ac_sp F - 336) [CB 112 (firstn 112 loc)])
      (HN : rw_cells psegsS m (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (zjunk (firstn 8 (firstn 8 (skipn 112 loc)))))])
      (L3 : rw_cells psegsS m (ac_sp F - 336 + Z.of_nat (112 + 0) + Z.of_nat (8 + 0)) [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])
      (SPB0 : 0 <= ac_sp F - 336 < 2 ^ 64)
      (PLEN : Z.of_nat (length payload) = mv_prog_len c)
      (PB : u8ro psegsS m (mv_prog c) payload)
      (DH1 : d_h d1 = d_h d)
      (B0R : 0 <= b0 < 256)
      (CHB : chb c payload = b0)
      (sl : Z)
      (M : mscan 16 0 (chb c payload) K_GZ (mv_h c) = Some sl)
      (HSC : hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16) K_GZ (d_h d1) = Some (Z.to_N sl))
      (D1E : d1 = sd_pc d (chpc c))
      (m1 : mem)
      (y13 y14 y15 y16 : word),
    let c1 : vmc := set_pc c (chpc c) in
    forall
      (V1 : VAT psegsS m1 (ac_sp F + 480) c1)
      (HN1 : rw_cells psegsS m1 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))])
      (PB1 : u8ro psegsS m1 (mv_prog c) payload)
      (MU1 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] m m1)
      (WM1 : wmono psegsS m m1)
      (MI1 : mem_inv psegsS m1)
      (FB : 0 <= S_A58_walks.h58_f c payload < 2 ^ 64)
      (NB : 0 <= S_A58_walks.h58_n c payload < 2 ^ 64)
      (CHPB : 0 <= chpc c <= mv_frame_end c)
      (WFC1 : vmc_wf c1)
      (m2 : mem)
      (y12 : word),
    let c2 : vmc := set_pc c1 (chpc c1) in
    forall
      (V2 : VAT psegsS m2 (ac_sp F + 480) c2)
      (MU2 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m1 m2)
      (WM2 : wmono psegsS m1 m2)
      (MI2 : mem_inv psegsS m2)
      (HN2 : rw_cells psegsS m2 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))])
      (CVq : chb c1 payload mod 3 = 2)
      (CHq : S_A58_walks.h58_n c payload = 2)
      (SR : 0 <= sl < 16)
      (k p n : Z)
      (EC : nth (Z.to_nat sl) (mv_h c) hzero = (k, p, n))
      (SK : k = K_GZ)
      (SL16 : (Z.to_N sl < 16)%N)
      (FPOS : 0 < S_A58_walks.h58_f c payload),
    let e : handle zobj := nth (Z.to_nat sl) (d_h d) h_empty in
    forall
      (HK : k = h_kind e)
      (HPP : hp (h_p e) p)
      (PR : 0 <= p < 2 ^ 64)
      (HN' : n = h_n e)
      (FE : S_A58_walks.h58_f c payload = p)
      (PW : nthN (Z.to_N sl) (pws c) 0 = p)
      (HKE : h_kind e = K_GZ)
      (KE : ∀ e : handle zobj, In e (d_h d) → (h_kind e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) ∧ (h_kind e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) ∧ (h_kind e = 0 → h_p e = None) ∧ (∃ pv : Z, hp (h_p e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (h_kind e = K_RAW ↔ ∃ bs : list Z, h_p e = Some (ZO_raw bs)) ∧ (h_kind e = K_ZBUF ↔ ∃ bs : list Z, h_p e = Some (ZO_zbuf bs)) ∧ (h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)) ∧ (h_kind e = K_FD ↔ ∃ fd : Z, h_p e = Some (ZO_fd fd)))
      (KGZI : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m (LibBlkMap.bmap (d_blocks d) LBL) (nthN i (pws c) 0) g)
      (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g))
      (g : GzStateS.gzst)
      (HPg : h_p e = Some (ZO_gz g))
      (EN : nthN (Z.to_N sl) (d_h d) h_empty = e)
      (W0 : w0 = Some (Z.to_N sl, e))
      (Pd1 : d_pc d1 = chpc c)
      (Fd1 : d_fe d1 = d_fe d)
      (Gd1 : d_prog d1 = d_prog d)
      (B1R : 0 <= b1 < 256)
      (CHB1 : chb c1 payload = b1)
      (HNE3 : h_n e = S_A58_walks.h58_n c payload)
      (GSM : ZtInvU.GZ_SLOT_MODE d)
      (MODEW : GzStateS.gz_mode g = GzStateS.GZ_WRITE)
      (HW3 : h_n e = GZ_W)
      (B3 : 0 <= chb c1 payload mod 3 < 3),
    let W : list (Z * Z) := [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] in
    forall
      (MU : munch W m m2)
      (WM : wmono psegsS m m2)
      (D2E : d2 = sd_pc d1 (chpc c1))
      (CH1 : d_op_off d <= chpc c <= d_fe d)
      (MP1 : mv_pc c1 = chpc c)
      (MF1 : mv_frame_end c1 = d_fe d)
      (CH2 : d_op_off d <= chpc c1 <= d_fe d)
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1)
      (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF1 : vm_wf d1)
      (WF2 : vm_wf d2)
      (EQD : ∀ (A : Type) (f : DS → A), (∀ (x : DS) (y : Z), f (sd_pc x y) = f x) → f d2 = f d)
      (PCSD : ∀ (x : DS) (y : Z), d_pc (sd_pc x y) = y)
      (PC2 : d_pc d2 = chpc c1)
      (CHc : d_pc d <= chpc c)
      (CHc1 : chpc c <= chpc c1)
      (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      (WB : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 480 + 648))
      (MC2 : MemInvSc librep hp F d2 s m2 c2)
      (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
      (NDID : List.NoDup (map fst (d_blocks d)))
      (PERM : Permutation.Permutation (map fst (d_blocks d)) (Spec.DslSpec.LibInvD.slots_blks (d_h d)))
      (LREL : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (NDG : List.NoDup (GzStateS.gz_blks g))
      (OKG : GzCloseRunS.gzclose_ok g)
      (LA2 LBL2 : list block)
      (NL2 : MemInvScNL hp F d2 s m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (d_t d2))))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (V2' : VAT psegsS m2 (ac_sp F + S_V_OFF) c2)
      (REL2' : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2' : vm_wf d2)
      (CH2' : arena_chain psegsS m2 (mv_arena c2) (d_arena d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : RHEAP s (ac_lb F ++ LA2 ++ LBL2) m2)
      (BRK2 : Malloc.c_brk (Malloc.s_ctx (ps_m s)) ≠ Malloc.BrkUntried)
      (AEF2 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so s))
      (PAY2 : bytes_at psegsS m2 (ac_pay F) (to_bytes (d_prog d2)))
      (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (d_cfg d2)))
      (IB21 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB23 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (d_t d2)))
      (SB2 : sbufs_cellsS m2)
      (MEMI2 : mem_inv psegsS m2)
      (ST2' : stk psegsS m2 (ac_lo F) (ac_sp F))
      (AUX2 : rauxv_ok m2 (ac_ab F))
      (GZ2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g)
      (ASTRc2 : astr_okS m2)
      (PERM2 : Permutation.Permutation (map fst (d_blocks d2)) (Spec.DslSpec.LibInvD.slots_blks (d_h d2)))
      (LREL2 : LibBlkMap.lbl_rel (d_blocks d2) LBL2)
      (KGZI2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m2 (LibBlkMap.bmap (d_blocks d2) LBL2) (nthN i (pws c2) 0) g)
      (DH2 : d_h d2 = d_h d)
      (DB2 : d_blocks d2 = d_blocks d)
      (DA2 : d_alloc_n d2 = d_alloc_n d)
      (HS2 : h_p (nthN (Z.to_N sl) (d_h d2) h_empty) = Some (ZO_gz g))
      (NDK2 : List.NoDup (map blk_id LBL2))
      (FP : S_A58_walks.h58_f c payload = nthN (Z.to_N sl) (pws c2) 0)
      (LOC2' : GzLocaleP.LOCALE_OK psegsS m2 (Z_to_bv 64 RATP))
      (HW2 : S_A58_walks.h58_n c payload = 2)
      (VV2 : chb c1 payload mod 3 = 2)
      (VK3 : (Z.to_N b1 mod 3)%N = 2%N)
      (ra0 : Z)
      (gh : ZHooksS.zgS)
      (MR : GzCloseM.gzclose_w_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d2) = Prog.MRet (ra0, gh))
      (GS32 : ZHooksS.gs_sched32 gh = ZHooksS.gs_sched32 (ZHooksS.gs0 d2))
      (GCFG : ZHooksS.gs_cfg gh = ZHooksS.gs_cfg (ZHooksS.gs0 d2))
      (EVOK : GzRunS.gz_events_ok (ZHooksS.gs_tick (ZHooksS.gs0 d2)) (GzStateS.gz_blks g) [] (rev (ZHooksS.gs_log gh)))
      (GTK : ZHooksS.gs_tick gh = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (ZHooksS.gs_tick (ZHooksS.gs0 d2)))
      (NTK : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh)) <= GzCloseM.GZCLOSE_TICKS_S)
      (RQ : Forall ZLiftFacts.req_okT (ZHooksS.gs_log gh))
      (PK : GzRunS.gz_peak 0 (rev (ZHooksS.gs_log gh)) <= 16)
      (KEPT : GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh)) = [] ∧ (GzStateS.gz_s32 (GzStateS.gz_err g) → GzStateS.gz_s32 ra0))
      (r0 : Z)
      (d3 : DS)
      (st3 : PState)
      (ms3 : machine_state)
      (POST : GzCloseS.gzclose_post_s psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS rauxv_ok (Z_to_bv 64 S_A58_walks.P58_V2W_RET) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 (ac_sp F + 480)) (Z_to_bv 64 (S_A58_walks.h58_f c payload)) s2 s3 (Z_to_bv 64 (S_A58_walks.h58_n c payload)) s5 s6 s7 s8 s9 s10 s11 (ac_lb F ++ LA2) LBL2 (ac_lo F) m2 (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) (S_A58_walks.h58_f c payload) g (ac_ab F) (r0, d3) st3 ms3)
      (EA : (r0, d3).1 = ra0)
      (ps : list bptr)
      (PSL : length ps = Spec.DslSpec.ZLiftFacts.nZA (ZHooksS.gs_log gh))
      (D3E : (r0, d3).2 = ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d2)
      (SO3 : ps_so st3 = ps_so s),
    implM psegsS ((modify (λ d0 : DS, sd_h d0 (forget_slot (Z.to_N sl) (d_h d0)));;; t <- tget;; znote ps_so set_so_ps (DslBytes.s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))) ++ udecN 2 ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r0 ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) ++ sdecZ 1 ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (SysState.sysm_nfds (zt_sys t)) ++ nl);;; ret (if r0 =? 0 then DSL_OK else DSL_LIBERR)) d3) st3 (arm_postS librep hp F 58 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms3.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC.
    intros F d s ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DINV ROOM NB0 SVL SVC LOCC FRM FSZ GROOM EXK ms0 b0 d1 w0 b1 d2 LA LBL V REL WF CH SCR HP BRK LR AEF1 SO payload PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ ASTRc1 A16 ALO ARS ATR AB47 INB PKC E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR E27 E28 WP WPL WCUR WHL AL BR WFC LS L1 HN L3 SPB0 PLEN PB DH1 B0R CHB sl M HSC D1E m1 y13 y14 y15 y16 c1 V1 HN1 PB1 MU1 WM1 MI1 FB NB CHPB WFC1 m2 y12 c2 V2 MU2 WM2 MI2 HN2 CVq CHq SR k p n EC SK SL16 FPOS e HK HPP PR HN' FE PW HKE KE KGZI KGZ g HPg EN W0 Pd1 Fd1 Gd1 B1R CHB1 HNE3 GSM MODEW HW3 B3 W MU WM D2E CH1 MP1 MF1 CH2 REL1 REL2 WF1 WF2 EQD PCSD PC2 CHc CHc1 ST2 WB MC2 SV2 NDID PERM LREL NDG OKG LA2 LBL2 NL2 LR2 V2' REL2' WF2' CH2' SCR2 HP2 BRK2 AEF2 SO2 PAY2 CFG2 IB21 IB22 IB23 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2' AUX2 GZ2 ASTRc2 PERM2 LREL2 KGZI2 DH2 DB2 DA2 HS2 NDK2 FP LOC2' HW2 VV2 VK3 ra0 gh MR GS32 GCFG EVOK GTK NTK RQ PK KEPT r0 d3 st3 ms3 POST EA ps PSL D3E SO3. unfold ARM_STACK_S in ARS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_MIN in AL.
          cbn [fst snd] in EA, D3E, SO3.

          pose proof (vw_alloc_n _ WF) as WA. try unfold zu64 in WA.
          pose proof ROOM as (_ & RM2 & _).
          assert (TK3 : d_alloc_n d3 = d_alloc_n d2 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh))).
          { rewrite D3E. change (d_alloc_n (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d2)) with (ZHooksS.gs_tick gh).
            rewrite GTK. change (ZHooksS.gs_tick (ZHooksS.gs0 d2)) with (d_alloc_n d2).
            apply ticks_small58; rewrite DA2; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia. }
          assert (AB3 : 0 <= d_alloc_n d3 < 2^31)
            by (rewrite TK3, DA2; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia).
          assert (D3B : d_blocks d3 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d2)).
          { rewrite D3E.
            change (d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d2))
              with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply (rev (ZHooksS.gs_log gh)) ps (d_blocks d2)).
            apply (ZliftBremsS.rapply_brems_kept0_log (GzStateS.gz_blks g) (d_blocks d2) (d_alloc_n d2) (ZHooksS.gs_log gh) ps NDG).
            - intros b Hb. rewrite DB2. apply (Permutation.Permutation_in _ (Permutation.Permutation_sym PERM)).
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks. apply in_flat_map. exists e.
              split; [unfold e; apply nth_In; rewrite WHL; lia| cbv beta; rewrite HPg; exact Hb].
            - rewrite DB2. exact NDID.
            - intros x Hx. rewrite DB2 in Hx. rewrite DA2. apply in_map_iff in Hx. destruct Hx as (y & <- & Hy).
              exact (proj1 (Forall_forall _ _) (proj1 (di_ids _ DINV)) y Hy).
            - rewrite DA2. lia.
            - exact EVOK.
            - exact PSL.
            - rewrite DA2. unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. lia.
            - exact (proj1 KEPT). }
          assert (ZX : GzArmCallP.zlift_exit d2 d3) by (rewrite D3E; unfold GzArmCallP.zlift_exit; reflexivity).

          unfold GzCloseS.gzclose_post_s in POST.
          destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m3 & LBL3
                            & EMS & GCP & KEEP3).

          assert (XIN : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) (S_A58_walks.h58_f c payload) g a
                                   \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d2 LBL2) [GzStateS.gz_self g] a) ->
                                  in_block LBL2 a).
          { intros a [[Ha|(b & k0 & Hb & Hne & Hk & Hr)]|(b & k0 & Hb & Hk & Hr)].
            - destruct (KGZI2 (Z.to_N sl) g SL16 HS2) as (RI & _).
              destruct RI as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & (k0 & Kk & Ak & Sk) & _).
              exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Kk)|]. rewrite FP in Ha. lia.
            - exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr].
            - exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
          pose proof (GzArmCallPf.minv_of_gz_call_post hp) as MOP. unfold GzArmCallP.minv_of_gz_call_post_stmt in MOP.
          destruct (MOP F d2 d3 s st3 m2 m3 c2 LA2 LBL2 LBL3 _ (ac_sp F - 336) fc' AOK
                      ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GCP XIN ZX AB3 SO3)
            as (NL3 & PR3 & AG3 & FRM3 & NDB3 & IDS3).
          subst ms3.

          replace (ret_pc (Z_to_bv 64 S_A58_walks.P58_V2W_RET)) with (Z_to_bv 64 S_A58_walks.P58_V2W_RET)
            by (apply bv_eq; unfold S_A58_walks.P58_V2W_RET; vm_compute; reflexivity).
          apply PA_fr_lib.implMD_modify_bind.
          set (d4 := sd_h d3 (forget_slot (Z.to_N sl) (d_h d3))).
          unfold tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
          apply PA_fr_lib.implM_prefix'.
          eapply (S_A58_walks.tr58_v2_ret _ r0 (S_A58_walks.h58_n c payload));
            [pose proof (h58_bounds c payload WFC) as HB58; lia| intros _| intros NE2; exfalso; exact (NE2 HW2)].
          Optimize Proof.
          pose proof NL3 as (V3 & REL3 & WF3' & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3' & PAY3 & CFG3 & IB31 & IB32 & IB33 & ERR3
                             & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
          lazymatch type of GZ3 with _ /\ _ => destruct GZ3 as [GZ3 ASTRc3] | _ => idtac end.
          unfold S_V_OFF in V3.
          assert (WFC2 : vmc_wf c2) by exact (wfc_chpc58 c1 WFC1).
          eapply (S_A58_walks.tr58_forget _ (ac_sp F + 480) (S_A58_walks.h58_f c payload) c2 m3).
          { exact V3. } { exact WFC2. } { exact MEMI3. } { lia. } { lia. } { exact FB. }
          { intros NF y10' y11' y13'. exfalso.
            apply (fscan_none58 16 0 5 (S_A58_walks.h58_f c payload) (mv_h c2) sl NF); [lia| |].
            - change (mv_h c2) with (mv_h c). rewrite EC. unfold hkd. cbn. rewrite SK. reflexivity.
            - change (mv_h c2) with (mv_h c). rewrite EC. unfold hpp. cbn. symmetry. exact FE. }
          intros j m4 y11' y13' FD V4 MU4 WM4 MI4.
          destruct (S_A58_walks.fscan_range 16 0 5 _ _ j ltac:(lia) FD) as (JR & JK & JP). cbn [Z.of_nat] in JR.
          assert (JS : j = sl).
          { change (mv_h c2) with (mv_h c) in JK, JP.
            pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat j) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HRj.
            assert (PWj : nthN (Z.to_N j) (pws c) 0 = hpp (nth (Z.to_nat j) (mv_h c) hzero))
              by (apply hget0_siteS_proof.pws_nthN_hpp; [lia| rewrite (wf_h_len c WFC); unfold NHANDLES; lia]).
            destruct (nth (Z.to_nat j) (mv_h c) hzero) as [[kj pj] nj] eqn:ECj. cbn in HRj.
            destruct HRj as (HKj & HPPj & PRj & HNj).
            unfold hkd in JK. cbn in JK. unfold hpp in JP, PWj. cbn in JP, PWj.
            set (ej := nth (Z.to_nat j) (d_h d) h_empty) in *.
            assert (HKEj : h_kind ej = K_GZ) by (rewrite <- HKj, JK; reflexivity).
            pose proof (KE ej ltac:(unfold ej; apply nth_In; rewrite WHL; lia)) as (_ & _ & _ & _ & _ & _ & KGZj & _).
            destruct (proj1 KGZj HKEj) as (gj & HPgj).
            assert (ENj : nthN (Z.to_N j) (d_h d) h_empty = ej) by (unfold ej; rewrite nthN_nth58; f_equal; lia).
            assert (UQ : Z.to_N j = Z.to_N sl).
            { apply (gz_slot_unique58 s m d (pws c) LA LBL (ac_lb F ++ LA) (Z.to_N j) (Z.to_N sl) gj g LR NDID);
                [rewrite <- app_assoc; exact HP| lia| lia| rewrite ENj; exact HPgj| rewrite EN; exact HPg|].
              rewrite PWj, PW. rewrite JP, FE. reflexivity. }
            apply (f_equal Z.of_N) in UQ. rewrite !Z2N.id in UQ by lia. exact UQ. }
          subst j.


          assert (RR : -2^31 <= r0 < 2^31).
          { destruct (KGZI2 (Z.to_N sl) g SL16 HS2) as (RI & _).
            destruct RI as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & _ & _ & _ & _ & _ & _ & Hr & _).
            destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GERR & _).
            pose proof (proj2 KEPT GERR) as X. unfold GzStateS.gz_s32 in X. clear - X EA. subst. lia. }

          assert (WBf : PA_fr_lib.wbelow [(ac_sp F + 480 + 192 + 24 * sl, ac_sp F + 480 + 192 + 24 * sl + 24)] (ac_lo F)
                          (ac_sp F + 480 + 648))
            by (unfold PA_fr_lib.wbelow; apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]).
          assert (SYS4 : TrampSysStmtS.sys_cells m4 (DslZlibS.zt_sys (d_t d3))).
          { eapply (PA_fr_lib.sys_cells_frame m3 m4 _ (ac_lo F) (ac_sp F + 480 + 648)); [exact SYS3| exact MU4| exact WM4| exact WBf| lia]. }
          assert (STK4 : stk psegsS m4 (ac_lo F) (ac_sp F - 336)).
          { destruct (stk_split psegsS m3 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST3 ltac:(lia)) as [STa _].
            eapply stk_transport_disjoint; [exact STa| exact MU4| exact WM4| cbn [disjoint_from]; lia]. }
          eapply S_A58_walks.tr58_tail_nfds.
          eapply evt_cut.
          { eapply NFDS. unfold TrampSysStmt.sys_pre. rewrite !unsigned_lit by (unfold RATP; lia).
            split; [exact SYS4|]. split; [exact STK4|]. split; [lia|]. split; [exact MI4|].
            split; [left; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia| unfold RATP; lia]. }
          intros ms5 (t0n & t1n & t2n & a1n & a2n & a3n & a4n & a5n & a6n & a7n & t3n & t4n & t5n & t6n & m5 & EMS5 & MU5 & WM5 & MI5
                      & STK5 & SYS5).
          exact (core58_K3C_t2 F d s ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DINV ROOM NB0 SVL SVC LOCC FRM FSZ GROOM EXK LA LBL V REL WF CH SCR HP BRK LR AEF1 SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ ASTRc1 A16 ALO ARS ATR AB47 INB PKC E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR E27 E28 WP WPL WCUR WHL AL BR WFC LS L1 HN L3 SPB0 PLEN PB DH1 B0R CHB sl M HSC D1E m1 y13 y14 y15 y16 V1 HN1 PB1 MU1 WM1 MI1 FB NB CHPB WFC1 m2 y12 V2 MU2 WM2 MI2 HN2 CVq CHq SR k p n EC SK SL16 FPOS HK HPP PR HN' FE PW HKE KE KGZI KGZ g HPg EN W0 Pd1 Fd1 Gd1 B1R CHB1 HNE3 GSM MODEW HW3 B3 MU WM D2E CH1 MP1 MF1 CH2 REL1 REL2 WF1 WF2 EQD PCSD PC2 CHc CHc1 ST2 WB MC2 SV2 NDID PERM LREL NDG OKG LA2 LBL2 NL2 LR2 V2' REL2' WF2' CH2' SCR2 HP2 BRK2 AEF2 SO2 PAY2 CFG2 IB21 IB22 IB23 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2' AUX2 GZ2 ASTRc2 PERM2 LREL2 KGZI2 DH2 DB2 DA2 HS2 NDK2 FP LOC2' HW2 VV2 VK3 ra0 gh MR GS32 GCFG EVOK GTK NTK RQ PK KEPT r0 d3 st3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m3 LBL3 GCP KEEP3 EA ps PSL D3E SO3 WA RM2 TK3 AB3 D3B ZX XIN MOP NL3 PR3 AG3 FRM3 NDB3 IDS3 V3 REL3 WF3' CH3 SCR3 HP3 BRK3 AEF3 SO3' PAY3 CFG3 IB31 IB32 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 GZ3 ASTRc3 WFC2 m4 y11' y13' MU4 V4 FD WM4 MI4 JP JK JR RR WBf SYS4 STK4 ms5 t0n t1n t2n a1n a2n a3n a4n a5n a6n a7n t3n t4n t5n t6n m5 EMS5 MU5 WM5 MI5 STK5 SYS5).
  Qed.

  Lemma core58_K3C : forall (F : actxS) (d : DS), S_A58_case.case_k3c d ->
    forall (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      sactx_ok F -> MemInvS librep hp F d s m -> dinv d -> arm_room d -> d_nbits d = 0 ->
      length sv = 13%nat -> rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsS m (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      ((28 <= 58)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX) ->
      gz_roomS d ->
      ExitKitP.exit_kitP m ->
      implM psegsS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 58%N d) s
            (arm_postS librep hp F 58%N d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + S_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (S_ARM_ENTRY 58)) fc None m (seg_rom psegsS)).
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC.
    intros F d CASE s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DINV ROOM NB0 SVL SVC LOCC -> -> FRM FSZ GROOM EXK.
    destruct MI as (c & MC).
    unfold zlib_targetSP, zlib_targetS, zlib_targetS_e. cbn [dtD_step]. unfold z_stepS.
    change ((58 =? 27)%N) with false. change ((28 <=? 58)%N) with true. cbv beta iota.
    unfold tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z58S. unfold GzCloseArmS.op_gz_close.
    match goal with |- implM _ _ _ _ ?ms => set (ms0 := ms) end.

    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (d1 := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1)).
    set (w0 := match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N K_GZ (d_h d1) with
               | None => None | Some slot => Some (slot, nthN slot (d_h d1) h_empty) end).
    set (b1 := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1)).
    set (d2 := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1)).
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (w0, d1) /\ s' = s /\ ms' = ms0).
    { unfold dsl_hget.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 16)%N, d1) /\ s' = s /\ ms' = ms0).
      - unfold dsl_choice.
        eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = s /\ ms' = ms0).
        + unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
          unfold b0, d1. destruct (d_fe d <=? d_pc d); reflexivity.
        + intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
          apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold w0. destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N K_GZ (d_h d1)); reflexivity. }
    intros w d' s' ms' (EW & -> & ->). injection EW as -> ->.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b1 mod 3)%N, d2) /\ s' = s /\ ms' = ms0).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (b1, d2) /\ s' = s /\ ms' = ms0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b1, d2. destruct (d_fe d1 <=? d_pc d1); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros v d' s' ms' (EV & -> & ->). injection EV as -> ->.

    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRc1] | _ => idtac end.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0. destruct WF0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
    pose proof (@ATOP_lo rc) as AL.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range s _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }

    pose proof (rw_cells_split_CB psegsS m (ac_sp F - S_DS_FRAME) [] 232 loc [] [112%nat; 8%nat; 112%nat] LOCC eq_refl) as LS.
    cbn [app mk_CB_cells] in LS.
    change (CB 8 (firstn 8 (skipn 112 loc))) with (CB (8 * 1) (firstn 8 (skipn 112 loc))) in LS.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - S_DS_FRAME) [CB 112 (firstn 112 loc)] 1 (firstn 8 (skipn 112 loc))
                  [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))] LS) as LW.
    cbn [zjunks zcells app] in LW.
    apply (proj1 (Startup_kit.rw_cells_app psegsS m _ [CB 112 _] _)) in LW. destruct LW as [L1 LW].
    apply (proj1 (Startup_kit.rw_cells_app psegsS m _ [C8 _] _)) in LW. destruct LW as [HN L3].
    cbn [cells_size csize] in L1, HN, L3.
    unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S, S_V_OFF in *.
    assert (SPB0 : 0 <= ac_sp F - 336 < 2^64) by first [clear - ALO ARS ATR AB47 AL; lia | lia].
    replace (ac_sp F - 336 + Z.of_nat (112 + 0)) with (ac_sp F - 336 + 112) in HN by lia.
    set (payload := to_bytes (d_prog d)) in *.
    assert (PLEN : Z.of_nat (length payload) = mv_prog_len c) by (subst payload; rewrite PA_fr_lib.to_bytes_length, E2; reflexivity).
    assert (PB : u8ro psegsS m (mv_prog c) payload) by (unfold u8ro; rewrite E1; exact PAY).

    assert (DH1 : d_h d1 = d_h d) by (unfold d1; destruct (d_fe d <=? d_pc d); [reflexivity| destruct d; reflexivity]).
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    assert (CHB : chb c payload = b0) by (subst payload; rewrite (hget0_siteS_proof.chb_model d c E3 E5 WP ltac:(lia)); reflexivity).
    assert (HSC : hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N K_GZ (d_h d1)
                  = match mscan 16 0 (chb c payload) K_GZ (mv_h c) with None => None | Some sl => Some (Z.to_N sl) end).
    { rewrite DH1, CHB. change (N.to_nat (DSL_HANDLES Lz)) with 16%nat. change 0%N with (Z.to_N 0).
      apply (hget0_siteS_proof.hscan_mscanS hp); [exact HSR| exact WHL| exact B0R| lia]. }
    assert (D1E : d1 = sd_pc d (chpc c)).
    { unfold d1, chpc. rewrite E3, E5.
      destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
        [rewrite hget0_siteS_proof.sd_pc_same; reflexivity| reflexivity]. }
    match goal with |- ?G => idtac "PRE_MACH" end.
    apply PA_fr_lib.implM_prefix'.
    unfold ms0.
    replace (S_ARM_ENTRY 58) with S_A58_walks.P58_HGET by (vm_compute; reflexivity).
    unfold wz.
    eapply (S_A58_walks.tr58_hget _ (ac_sp F + 480) (ac_sp F - 336) c payload);
      first [ (lazymatch goal with |- forall _ : _, _ => idtac end) | exact V | exact WFC | exact MEMI | exact HN | exact PB | exact PLEN
            | (rewrite E3, E5; lia) | (rewrite E5, E2; unfold zlength in *; lia)
            | (rewrite E1, E2; unfold zlength in *; lia) | lia | idtac ].
    intros m1 y13 y14 y15 y16 V1 HN1 PB1 MU1 WM1 MI1.
    pose proof (h58_bounds c payload WFC) as (FB & NB).
    assert (CHPB : 0 <= chpc c <= mv_frame_end c) by (unfold chpc; destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c)); rewrite E3, E5 in *; lia).
    assert (WFC1 : vmc_wf (set_pc c (chpc c))) by (apply set_pc_wf58; [exact WFC| pose proof (wf_frame_end c WFC) as R; unfold zu64 in R; lia]).
    eapply (S_A58_walks.tr58_choice _ (ac_sp F + 480) (ac_sp F - 336) (S_A58_walks.h58_f c payload)
              (S_A58_walks.h58_n c payload) (set_pc c (chpc c)) payload);
      first [ (lazymatch goal with |- forall _ : _, _ => idtac end) | exact V1 | exact WFC1 | exact MI1 | exact HN1 | exact FB | exact NB
            | (cbn [mv_prog set_pc]; exact PB1) | (cbn [mv_prog_len set_pc]; exact PLEN)
            | (cbn [mv_prog mv_prog_len set_pc]; rewrite E1, E2; unfold zlength in *; lia)
            | (cbn [mv_frame_end mv_prog_len set_pc]; rewrite E5, E2; unfold zlength in *; lia)
            | (cbn [mv_pc mv_frame_end set_pc]; lia) | lia | idtac ].
    -
      intros m2 y10 y11 y12 F0 V2 MU2 WM2 MI2 HN2.
      clear CASE.
      assert (W0 : w0 = None).
      { unfold w0. rewrite HSC.
        destruct (mscan 16 0 (chb c payload) K_GZ (mv_h c)) as [sl|] eqn:M; [exfalso| reflexivity].
        unfold S_A58_walks.h58_f in F0. change 5 with K_GZ in F0. rewrite M in F0.
        destruct (mscan_range _ _ _ _ _ _ M) as (SR & SK).
        pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat sl) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
        destruct (nth (Z.to_nat sl) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN').
        unfold hkd in SK. cbn in SK. unfold hpp in F0. cbn in F0. subst p.
        set (e := nth (Z.to_nat sl) (d_h d) h_empty) in *.
        assert (HKE : h_kind e = K_GZ) by (rewrite <- SK, HK; reflexivity).
        destruct (LR_KINDS m d (pws c) LA LBL LR) as (KE & _ & _).
        pose proof (KE e ltac:(unfold e; apply nth_In; rewrite WHL; lia)) as (_ & _ & _ & _ & _ & _ & KGZ & _).
        destruct (proj1 KGZ HKE) as (g & HPg). rewrite HPg in HPP.
        pose proof (LR_HP_NZ _ _ HPP). lia. }
      rewrite W0. cbv beta iota.
      apply evt_done. cbv beta. apply implMD_ret. apply evt_done.

      set (W := [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)]).
      assert (MU : munch W m m2).
      { eapply munch_trans; [exact MU1|]. apply (munch_weaken [(ac_sp F + 480 + 16, ac_sp F + 480 + 24)]); [| exact MU2].
        unfold sub_fp, W; cbn [outside]; intros; tauto. }
      assert (WM : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).

      set (c1 := set_pc c (chpc c)) in *.
      set (c2 := set_pc c1 (chpc c1)) in *.
      assert (Pd1 : d_pc d1 = chpc c) by (rewrite D1E; destruct d; reflexivity).
      assert (Fd1 : d_fe d1 = d_fe d) by (rewrite D1E; destruct d; reflexivity).
      assert (D2E : d2 = sd_pc d1 (chpc c1)) by (apply pc_step_eq; subst c1; cbn [mv_pc mv_frame_end set_pc]; [exact (eq_sym Pd1)| rewrite Fd1; exact E5]).
      assert (CH1 : d_op_off d <= chpc c <= d_fe d) by (unfold chpc; rewrite E3, E5; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
      assert (MP1 : mv_pc c1 = chpc c) by (unfold c1; reflexivity).
      assert (MF1 : mv_frame_end c1 = d_fe d) by (unfold c1; cbn [mv_frame_end set_pc]; exact E5).
      assert (CH2 : d_op_off d <= chpc c1 <= d_fe d).
      { unfold chpc. rewrite MP1, MF1. destruct (Z.ltb_spec (chpc c) (d_fe d)); lia. }
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1) by (rewrite D1E; apply hget0_siteS_proof.vm_rel_sd_pc; exact REL).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2) by (rewrite D2E; apply hget0_siteS_proof.vm_rel_sd_pc; exact REL1).
      assert (WF1 : vm_wf d1) by (rewrite D1E; apply hget0_siteS_proof.vm_wf_sd_pc; [exact WF| lia]).
      assert (WF2 : vm_wf d2) by (rewrite D2E; apply hget0_siteS_proof.vm_wf_sd_pc; [exact WF1| rewrite Fd1; rewrite D1E; first [clear - CH2; destruct d; cbn in *; lia | destruct d; cbn in *; lia]]).
      assert (EQD : forall {A} (f : DS -> A), (forall x y, f (sd_pc x y) = f x) -> f d2 = f d)
        by (intros A f Hf; rewrite D2E, Hf, D1E, Hf; reflexivity).
      assert (PCSD : forall (x : DS) y, d_pc (sd_pc x y) = y) by (intros x y; destruct x; reflexivity).
      assert (PC2 : d_pc d2 = chpc c1) by (rewrite D2E; apply PCSD).
      assert (CHc : d_pc d <= chpc c) by (unfold chpc; rewrite E3, E5; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
      assert (CHc1 : chpc c <= chpc c1) by (unfold chpc at 2; rewrite MP1, MF1; destruct (Z.ltb_spec (chpc c) (d_fe d)); lia).

      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m (ac_lo F) (ac_sp F - 336 + 112) (ac_sp F) ST ltac:(lia)) as [STa STb].
        destruct (stk_split psegsS m (ac_sp F - 336 + 112) (ac_sp F - 336 + 120) (ac_sp F) STb ltac:(lia)) as [_ STc].
        assert (STa' : stk psegsS m2 (ac_lo F) (ac_sp F - 336 + 112))
          by (eapply stk_transport_disjoint; [exact STa| exact MU| exact WM| unfold W; cbn [disjoint_from]; lia]).
        assert (STc' : stk psegsS m2 (ac_sp F - 336 + 120) (ac_sp F))
          by (eapply stk_transport_disjoint; [exact STc| exact MU| exact WM| unfold W; cbn [disjoint_from]; lia]).
        pose proof (stk_of_rw_cells psegsS m2 _ _ HN2) as STm. cbn [cells_size csize] in STm.
        replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) in STm by lia.
        eapply stk_merge; [exact STa'| eapply stk_merge; [exact STm| exact STc'| lia]| lia]. }

      assert (WB : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 480 + 648)).
      { unfold PA_fr_lib.wbelow, W. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|].
        apply Forall_nil. }
      assert (MC2 : MemInvSc librep hp F d2 s m2 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d2 s m m2 W c c2);
          first [ exact AOK| exact MC| exact MU| exact WM| exact WB| exact MI2| exact ST2| exact V2| exact REL2| exact WF2
                | reflexivity | (apply EQD; intros x y; destruct x; reflexivity)
                | (apply Z.eq_le_incl; symmetry; apply EQD; intros x y; destruct x; reflexivity)
                | (rewrite D2E, D1E; destruct d; reflexivity) ]. }

      assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact SVC| exact MU| exact WM|].
        rewrite cells_size_mapC8, SVL. unfold W, S_DS_SAVES_OFF; cbn [disjoint_from]. lia. }
      assert (L1' : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 (firstn 112 loc)])
        by (eapply rw_cells_transport; [exact L1| exact MU| exact WM| unfold W; cbn [disjoint_from cells_size csize]; lia]).
      assert (L3' : rw_cells psegsS m2 (ac_sp F - 336 + 120) [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]).
      { eapply rw_cells_transport; [| exact MU| exact WM|].
        - match type of L3 with rw_cells _ _ ?A _ => replace (ac_sp F - 336 + 120) with A by lia end. exact L3.
        - unfold W; cbn [disjoint_from cells_size csize]; lia. }
      assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336)
                       [CB 232 (cells_bytes [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                                             CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])]).
      { assert (M23 : rw_cells psegsS m2 (ac_sp F - 336 + 112)
                        ([C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))] ++ [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))])).
        { apply (proj2 (Startup_kit.rw_cells_app psegsS m2 _ _ _)). split; [exact HN2|].
          cbn [cells_size csize]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact L3'. }
        assert (M123 : rw_cells psegsS m2 (ac_sp F - 336)
                         ([CB 112 (firstn 112 loc)] ++ ([C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload))]
                                                        ++ [CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]))).
        { apply (proj2 (Startup_kit.rw_cells_app psegsS m2 _ _ _)). split; [exact L1'|].
          cbn [cells_size csize]. replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) by lia. exact M23. }
        pose proof (rw_cells_merge psegsS m2 (ac_sp F - 336) []
                      [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                       CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))] [] M123) as MG.
        change (cells_size [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                            CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]) with 232%nat in MG.
        exact MG. }

      assert (PR : presS F (winArmS F) m m2).
      { intros a Ha HC. split; [| intros X; apply WM; exact X].
        apply MU. rewrite wa_unsigned by lia. unfold W; cbn [outside].
        unfold pclientS, winArmS, winVS, winDS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in HC.
        destruct HC as [[H1 H2]|[HC|[HC NU]]].
        - split; [intros R; apply H2; left; first [clear - R; lia | lia]| split; [intros R; apply H2; right; first [clear - R; lia | lia]| exact I]].
        - destruct HC as (b & Hb & Hr).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
          split; [first [clear - Hr R4 AL ALO ARS; lia | lia]| split; [first [clear - Hr R4 AL ALO ARS; lia | lia]| exact I]].
        - split; [first [clear - HC AL ALO ARS; lia | lia]| split; [first [clear - HC AL ALO ARS; lia | lia]| exact I]]. }

      assert (AF : arm_frame d d2).
      { constructor; try (apply EQD; intros x y; destruct x; reflexivity).
        - rewrite PC2. lia.
        - rewrite (EQD _ d_out_bytes) by (intros x y; destruct x; reflexivity). unfold ARM_OUT_MAX, ARM_NOTES_MAX. lia.
        - rewrite (EQD _ d_out_written) by (intros x y; destruct x; reflexivity). lia.
        - exists []. apply EQD. intros x y; destruct x; reflexivity.
        - exists []. apply EQD. intros x y; destruct x; reflexivity.
        - rewrite (EQD _ d_arena_calls) by (intros x y; destruct x; reflexivity). lia.
        - rewrite (EQD _ d_alloc_n) by (intros x y; destruct x; reflexivity). unfold ARM_TICKS_MAX. lia. }

      unfold arm_postS. cbv beta iota.
      exists (Z_to_bv 64 S_A58_walks.P58_CHOICE), t0, t1, t2, (Z_to_bv 64 (ac_sp F + 480)), y10, y11, y12, y13, y14, y15, y16,
        a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR, fc, m2,
        (cells_bytes [CB 112 (firstn 112 loc); C8 (Z_to_bv 64 (S_A58_walks.h58_n c payload));
                      CB 112 (firstn 112 (skipn 8 (skipn 112 loc)))]).
      split; [unfold wz, S_DS_FRAME, DSL_SKIP, S_DEPI, S_A58_walks.S_DEPI58; reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|]. split; [unfold S_DS_FRAME; exact SV2|].
      split; [unfold S_DS_FRAME; exact LOC2|]. split; [exact PR| exact AF].
    -
      intros m2 y10 y11 y12 FNZ CH0 V2 MU2 WM2 MI2 HN2. exfalso.

      assert (CHB1p : chb (set_pc c (chpc c)) payload = b1).
      { assert (Pd1 : d_pc d1 = chpc c) by (rewrite D1E; destruct d; reflexivity).
        assert (Fd1 : d_fe d1 = d_fe d) by (rewrite D1E; destruct d; reflexivity).
        assert (Gd1 : d_prog d1 = d_prog d) by (rewrite D1E; destruct d; reflexivity).
        unfold payload. rewrite <- Gd1. unfold b1. apply hget0_siteS_proof.chb_model.
        - cbn [mv_pc set_pc]. symmetry. exact Pd1.
        - cbn [mv_frame_end set_pc]. rewrite Fd1. exact E5.
        - rewrite Gd1. exact WP.
        - rewrite Pd1. lia. }
      assert (HNP : S_A58_case.hn58 d = S_A58_walks.h58_n c payload).
      { unfold S_A58_case.hn58. change (S_A58_case.d1_58 d) with d1. change (S_A58_case.b0_58 d) with b0. rewrite HSC.
        unfold S_A58_walks.h58_n. change 5 with K_GZ.
        destruct (mscan 16 0 (chb c payload) K_GZ (mv_h c)) as [sl|] eqn:M; [| reflexivity].
        destruct (mscan_range _ _ _ _ _ _ M) as (SR & SK).
        pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat sl) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
        destruct (nth (Z.to_nat sl) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN').
        change (hnn (k, p, n)) with n. rewrite DH1, nthN_nth58.
        replace (N.to_nat (Z.to_N sl)) with (Z.to_nat sl) by lia. symmetry. exact HN'. }
      pose proof CASE as CVq. unfold S_A58_case.case_k3c in CVq. apply proj1 in CVq. change (S_A58_case.b1_58 d) with b1 in CVq. rewrite <- CHB1p in CVq. clear - CVq CH0. lia.
    -
      intros m2 y11 y12 FNZ CH0 HNK1 V2 MU2 WM2 MI2 HN2. exfalso.

      assert (CHB1p : chb (set_pc c (chpc c)) payload = b1).
      { assert (Pd1 : d_pc d1 = chpc c) by (rewrite D1E; destruct d; reflexivity).
        assert (Fd1 : d_fe d1 = d_fe d) by (rewrite D1E; destruct d; reflexivity).
        assert (Gd1 : d_prog d1 = d_prog d) by (rewrite D1E; destruct d; reflexivity).
        unfold payload. rewrite <- Gd1. unfold b1. apply hget0_siteS_proof.chb_model.
        - cbn [mv_pc set_pc]. symmetry. exact Pd1.
        - cbn [mv_frame_end set_pc]. rewrite Fd1. exact E5.
        - rewrite Gd1. exact WP.
        - rewrite Pd1. lia. }
      assert (HNP : S_A58_case.hn58 d = S_A58_walks.h58_n c payload).
      { unfold S_A58_case.hn58. change (S_A58_case.d1_58 d) with d1. change (S_A58_case.b0_58 d) with b0. rewrite HSC.
        unfold S_A58_walks.h58_n. change 5 with K_GZ.
        destruct (mscan 16 0 (chb c payload) K_GZ (mv_h c)) as [sl|] eqn:M; [| reflexivity].
        destruct (mscan_range _ _ _ _ _ _ M) as (SR & SK).
        pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat sl) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
        destruct (nth (Z.to_nat sl) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN').
        change (hnn (k, p, n)) with n. rewrite DH1, nthN_nth58.
        replace (N.to_nat (Z.to_N sl)) with (Z.to_nat sl) by lia. symmetry. exact HN'. }
      pose proof CASE as CVq. unfold S_A58_case.case_k3c in CVq. apply proj1 in CVq. change (S_A58_case.b1_58 d) with b1 in CVq. rewrite <- CHB1p in CVq. clear - CVq CH0. lia.
    -


      intros m2 y12 FNZ CHN CHX V2 MU2 WM2 MI2 HN2. apply hide58_intro in CHN. apply hide58_intro in CHX.

      assert (CHB1p : chb (set_pc c (chpc c)) payload = b1).
      { assert (Pd1 : d_pc d1 = chpc c) by (rewrite D1E; destruct d; reflexivity).
        assert (Fd1 : d_fe d1 = d_fe d) by (rewrite D1E; destruct d; reflexivity).
        assert (Gd1 : d_prog d1 = d_prog d) by (rewrite D1E; destruct d; reflexivity).
        unfold payload. rewrite <- Gd1. unfold b1. apply hget0_siteS_proof.chb_model.
        - cbn [mv_pc set_pc]. symmetry. exact Pd1.
        - cbn [mv_frame_end set_pc]. rewrite Fd1. exact E5.
        - rewrite Gd1. exact WP.
        - rewrite Pd1. lia. }
      assert (HNP : S_A58_case.hn58 d = S_A58_walks.h58_n c payload).
      { unfold S_A58_case.hn58. change (S_A58_case.d1_58 d) with d1. change (S_A58_case.b0_58 d) with b0. rewrite HSC.
        unfold S_A58_walks.h58_n. change 5 with K_GZ.
        destruct (mscan 16 0 (chb c payload) K_GZ (mv_h c)) as [sl|] eqn:M; [| reflexivity].
        destruct (mscan_range _ _ _ _ _ _ M) as (SR & SK).
        pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat sl) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
        destruct (nth (Z.to_nat sl) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN').
        change (hnn (k, p, n)) with n. rewrite DH1, nthN_nth58.
        replace (N.to_nat (Z.to_N sl)) with (Z.to_nat sl) by lia. symmetry. exact HN'. }
      pose proof CASE as CC. unfold S_A58_case.case_k3c in CC. destruct CC as [CVq CHq].
      change (S_A58_case.b1_58 d) with b1 in CVq. rewrite <- CHB1p in CVq. rewrite HNP in CHq.
      clear CASE HNP CHB1p.
      Optimize Proof.

      destruct (mscan 16 0 (chb c payload) K_GZ (mv_h c)) as [sl|] eqn:M;
        [| exfalso; apply FNZ; unfold S_A58_walks.h58_f; change 5 with K_GZ; rewrite M; reflexivity].
      destruct (mscan_range _ _ _ _ _ _ M) as (SR & SK).
      assert (SL16 : (Z.to_N sl < 16)%N) by (clear - SR; lia).
      assert (FPOS : 0 < S_A58_walks.h58_f c payload) by (clear - FNZ FB; lia). clear FNZ.
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat sl) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
      assert (FE : S_A58_walks.h58_f c payload = hpp (nth (Z.to_nat sl) (mv_h c) hzero))
        by (unfold S_A58_walks.h58_f; change 5 with K_GZ; rewrite M; reflexivity).
      assert (PW : nthN (Z.to_N sl) (pws c) 0 = hpp (nth (Z.to_nat sl) (mv_h c) hzero))
        by (apply hget0_siteS_proof.pws_nthN_hpp; [lia| rewrite (wf_h_len c WFC); unfold NHANDLES; lia]).
      destruct (nth (Z.to_nat sl) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN').
      unfold hkd in SK. cbn in SK. unfold hpp in FE, PW. cbn in FE, PW.
      set (e := nth (Z.to_nat sl) (d_h d) h_empty) in *.
      assert (HKE : h_kind e = K_GZ) by (rewrite <- SK, HK; reflexivity).
      destruct (LR_KINDS m d (pws c) LA LBL LR) as (KE & KGZI & _).
      pose proof (KE e ltac:(unfold e; apply nth_In; rewrite WHL; lia)) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HKE) as (g & HPg).
      assert (EN : nthN (Z.to_N sl) (d_h d) h_empty = e) by (unfold e; rewrite nthN_nth58; f_equal; lia).
      assert (W0 : w0 = Some (Z.to_N sl, e)).
      { unfold w0. rewrite HSC. cbv iota beta. rewrite DH1, EN. reflexivity. }

      set (c1 := set_pc c (chpc c)) in *.
      assert (Pd1 : d_pc d1 = chpc c) by (rewrite D1E; destruct d; reflexivity).
      assert (Fd1 : d_fe d1 = d_fe d) by (rewrite D1E; destruct d; reflexivity).
      assert (Gd1 : d_prog d1 = d_prog d) by (rewrite D1E; destruct d; reflexivity).
      assert (B1R : 0 <= b1 < 256).
      { unfold b1. destruct (d_fe d1 <=? d_pc d1); [lia|]. rewrite Gd1. unfold znth.
        destruct (Z.ltb_spec (d_pc d1) 0); [lia|].
        destruct (nth_error (d_prog d) (Z.to_nat (d_pc d1))) eqn:EN1.
        - rewrite (nth_error_nth _ _ _ EN1). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN1)).
        - rewrite nth_overflow by (apply nth_error_None; exact EN1). lia. }
      assert (CHB1 : chb c1 payload = b1).
      { unfold payload. rewrite <- Gd1. unfold b1. apply hget0_siteS_proof.chb_model.
        - unfold c1. cbn [mv_pc set_pc]. symmetry. exact Pd1.
        - unfold c1. cbn [mv_frame_end set_pc]. rewrite Fd1. exact E5.
        - rewrite Gd1. exact WP.
        - rewrite Pd1. lia. }

      assert (HNE3 : h_n e = S_A58_walks.h58_n c payload).
      { unfold S_A58_walks.h58_n. change 5 with K_GZ. rewrite M, EC. unfold hnn. cbn. symmetry. exact HN'. }
      destruct (LR_ZTINV m d (pws c) LA LBL LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM & _).
      pose proof (GSM e g ltac:(unfold e; apply nth_In; rewrite WHL; lia) HPg) as GMODE. apply hide58_intro in GMODE.
      assert (B3 : 0 <= chb c1 payload mod 3 < 3) by (apply Z.mod_pos_bound; lia).
      rewrite W0. cbv beta iota. rewrite HPg. cbv beta iota.

      set (W := [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)]).
      assert (MU : munch W m m2).
      { eapply munch_trans; [exact MU1|]. apply (munch_weaken [(ac_sp F + 480 + 16, ac_sp F + 480 + 24)]); [| exact MU2].
        unfold sub_fp, W; cbn [outside]; intros; tauto. }
      assert (WM : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      set (c2 := set_pc c1 (chpc c1)) in *.
      assert (D2E : d2 = sd_pc d1 (chpc c1)) by (apply pc_step_eq; subst c1; cbn [mv_pc mv_frame_end set_pc]; [exact (eq_sym Pd1)| rewrite Fd1; exact E5]).
      assert (CH1 : d_op_off d <= chpc c <= d_fe d) by (unfold chpc; rewrite E3, E5; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
      assert (MP1 : mv_pc c1 = chpc c) by (unfold c1; reflexivity).
      assert (MF1 : mv_frame_end c1 = d_fe d) by (unfold c1; cbn [mv_frame_end set_pc]; exact E5).
      assert (CH2 : d_op_off d <= chpc c1 <= d_fe d).
      { unfold chpc. rewrite MP1, MF1. destruct (Z.ltb_spec (chpc c) (d_fe d)); lia. }
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1) by (rewrite D1E; apply hget0_siteS_proof.vm_rel_sd_pc; exact REL).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2) by (rewrite D2E; apply hget0_siteS_proof.vm_rel_sd_pc; exact REL1).
      assert (WF1 : vm_wf d1) by (rewrite D1E; apply hget0_siteS_proof.vm_wf_sd_pc; [exact WF| lia]).
      assert (WF2 : vm_wf d2) by (rewrite D2E; apply hget0_siteS_proof.vm_wf_sd_pc; [exact WF1| rewrite Fd1; rewrite D1E; first [clear - CH2; destruct d; cbn in *; lia | destruct d; cbn in *; lia]]).
      assert (EQD : forall {A} (f : DS -> A), (forall x y, f (sd_pc x y) = f x) -> f d2 = f d)
        by (intros A f Hf; rewrite D2E, Hf, D1E, Hf; reflexivity).
      assert (PCSD : forall (x : DS) y, d_pc (sd_pc x y) = y) by (intros x y; destruct x; reflexivity).
      assert (PC2 : d_pc d2 = chpc c1) by (rewrite D2E; apply PCSD).
      assert (CHc : d_pc d <= chpc c) by (unfold chpc; rewrite E3, E5; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
      assert (CHc1 : chpc c <= chpc c1) by (unfold chpc at 2; rewrite MP1, MF1; destruct (Z.ltb_spec (chpc c) (d_fe d)); lia).
      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m (ac_lo F) (ac_sp F - 336 + 112) (ac_sp F) ST ltac:(lia)) as [STa STb].
        destruct (stk_split psegsS m (ac_sp F - 336 + 112) (ac_sp F - 336 + 120) (ac_sp F) STb ltac:(lia)) as [_ STc].
        assert (STa' : stk psegsS m2 (ac_lo F) (ac_sp F - 336 + 112))
          by (eapply stk_transport_disjoint; [exact STa| exact MU| exact WM| unfold W; cbn [disjoint_from]; lia]).
        assert (STc' : stk psegsS m2 (ac_sp F - 336 + 120) (ac_sp F))
          by (eapply stk_transport_disjoint; [exact STc| exact MU| exact WM| unfold W; cbn [disjoint_from]; lia]).
        pose proof (stk_of_rw_cells psegsS m2 _ _ HN2) as STm. cbn [cells_size csize] in STm.
        replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) in STm by lia.
        eapply stk_merge; [exact STa'| eapply stk_merge; [exact STm| exact STc'| lia]| lia]. }
      assert (WB : PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 480 + 648)).
      { unfold PA_fr_lib.wbelow, W. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|].
        apply Forall_nil. }
      assert (MC2 : MemInvSc librep hp F d2 s m2 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d2 s m m2 W c c2);
          first [ exact AOK| exact MC| exact MU| exact WM| exact WB| exact MI2| exact ST2| exact V2| exact REL2| exact WF2
                | reflexivity | (apply EQD; intros x y; destruct x; reflexivity)
                | (apply Z.eq_le_incl; symmetry; apply EQD; intros x y; destruct x; reflexivity)
                | (rewrite D2E, D1E; destruct d; reflexivity) ]. }
      assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact SVC| exact MU| exact WM|].
        rewrite cells_size_mapC8, SVL. unfold W, S_DS_SAVES_OFF; cbn [disjoint_from]. lia. }

      assert (NDID : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DINV)).
      destruct (LR_BLKS m d (pws c) LA LBL LR) as (PERM & LREL).
      assert (NDG : List.NoDup (GzStateS.gz_blks g)).
      { pose proof (Permutation.Permutation_NoDup PERM NDID) as NDS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
        pose proof (GzInHeapS.nodup_flat_map_in _ _ (fun e0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e0)) _ e
                      ltac:(unfold e; apply nth_In; rewrite WHL; lia) NDS) as H. cbv beta in H. rewrite HPg in H. exact H. }
      assert (OKG : GzCloseRunS.gzclose_ok g).
      { apply (GZHC m (LibBlkMap.bmap (d_blocks d) LBL) (nthN (Z.to_N sl) (pws c) 0) g); [| exact NDG].
        apply KGZI; [lia| rewrite EN; exact HPg]. }

      pose proof MC2 as MC2'. apply MemInvSc_NL in MC2'. destruct MC2' as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2' & REL2' & WF2' & CH2' & SCR2 & HP2 & BRK2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22 & IB23 & ERR2
                         & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2' & AUX2 & GZ2).
      lazymatch type of GZ2 with _ /\ _ => destruct GZ2 as [GZ2 ASTRc2] | _ => idtac end.
      destruct (LR_BLKS m2 d2 (pws c2) LA2 LBL2 LR2) as (PERM2 & LREL2).
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (_ & KGZI2 & _).
      assert (DH2 : d_h d2 = d_h d) by (apply EQD; intros x y; destruct x; reflexivity).
      assert (DB2 : d_blocks d2 = d_blocks d) by (apply EQD; intros x y; destruct x; reflexivity).
      assert (DA2 : d_alloc_n d2 = d_alloc_n d) by (apply EQD; intros x y; destruct x; reflexivity).
      assert (HS2 : h_p (nthN (Z.to_N sl) (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite DH2, EN; exact HPg).
      assert (NDK2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as N0. rewrite !map_app in N0.
        exact (nodup_app_r58 _ _ (nodup_app_r58 _ _ N0)). }
      assert (FP : S_A58_walks.h58_f c payload = nthN (Z.to_N sl) (pws c2) 0) by (rewrite FE; change (pws c2) with (pws c); rewrite PW; reflexivity).
      assert (LOC2' : GzLocaleP.LOCALE_OK psegsS m2 (Z_to_bv 64 RATP)).
      { assert (EXK2 : ExitKitP.exit_kitP m2).
        { apply (ExitKitP.exit_kitP_munch W m m2 MU WM); [| exact EXK].
          intros a Ha. pose proof (kit_cells_lo58 a Ha) as HA. unfold W. cbn [outside].
          split; [| split; [| exact I]]; intros R; first [clear - HA R AL ALO ARS; lia | lia]. }
        exact (proj2 (proj2 EXK2)). }

      eapply (S_A58_walks.tr58_v12 _ (chb c1 payload mod 3) (S_A58_walks.h58_f c payload)); [lia| intros VV1| intros VVN].
      +
        exfalso. clear - CVq VV1. lia.
      + destruct (Z.eq_dec (S_A58_walks.h58_n c payload) 2) as [HW2|HNW2].
        *
          Optimize Proof.
          assert (VV2 : chb c1 payload mod 3 = 2) by (unfold hide58 in CHN; clear - CHN VVN B3; lia). clear CHN CHX VVN.
          unfold hide58 in GMODE. destruct GMODE as [[MR3 HR3]|[MODEW HW3]];
            [exfalso; rewrite HNE3, HW2 in HR3; unfold DslZlibS.GZ_R in HR3; lia|].
          assert (VK3 : (Z.to_N b1 mod 3)%N = 2%N).
          { apply N2Z.inj. rewrite N2Z.inj_mod by lia. rewrite Z2N.id by lia.
            change (Z.of_N 3) with 3. change (Z.of_N 2) with 2. rewrite <- CHB1. exact VV2. }
          rewrite VK3. unfold GzCloseArmS.gzc_call, GzCloseArmS.gzc_closes. change ((2 =? 0)%N) with false.
          change ((2 =? 1)%N) with false. change ((2 =? 2)%N) with true.
          rewrite (proj2 (Z.eqb_eq _ _) MODEW), (proj2 (Z.eqb_eq (h_n e) DslZlibS.GZ_W) ltac:(rewrite HNE3, HW2; reflexivity)).
          cbn [orb andb].
          apply evt_done. cbv beta.
          destruct (gzclose_w_run58 GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW g OKG MODEW (ZHooksS.gs0 d2) eq_refl)
            as (ra0 & gh & MR & GS32 & GCFG & EVOK & GTK & NTK & RQ & PK & KEPT).
          eapply implMD_bind.
          { eapply ZliftSExitP.implMD_tallP.
            - eapply GZCLOSE_W with (LB := ac_lb F ++ LA2) (LBL := LBL2) (p := S_A58_walks.h58_f c payload) (lo := ac_lo F)
                (B := ac_ab F).
              + apply unsigned_lit. exact FB.
              + lia.
              + exact MODEW.
              + unfold GzCloseS.gzclose_pre. split; [| split].
                * pose proof (GzArmCallP.gzarm_sp_room F GzCloseS.GZCLOSE_STACK_S AOK
                                ltac:(pose proof GzArmCallP.gz_room_close; unfold GzCloseS.GZCLOSE_STACK_S in *; lia)) as (SPR & SP16).
                  unfold GzArmCallP.gzarm_sp, S_DS_FRAME in SPR, SP16.
                  assert (DINV2 : dinv d2).
                  { pose proof DINV as [DW DL DAR DH0 DBY DID]. constructor.
                    - exact WF2.
                    - rewrite (EQD _ d_live), (EQD _ d_arena) by (intros x y; destruct x; reflexivity). exact DL.
                    - rewrite (EQD _ d_arena) by (intros x y; destruct x; reflexivity). exact DAR.
                    - rewrite DH2. exact DH0.
                    - rewrite DH2. exact DBY.
                    - rewrite DB2, DA2. exact DID. }
                  eapply (GzArmCallP.minv_gz_call_pre_room librep hp F d2 s m2 c2 LA2 LBL2 (ac_sp F - 336)
                            GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S);
                    [ exact AOK | exact NL2 | exact LR2 | exact LR_BLKS | exact DINV2
                    | (rewrite DA2; pose proof ROOM as (_ & RM2 & _); unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia)
                    | (unfold GzCloseS.GZCLOSE_STACK_S; lia) | exact SPR
                    | (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) | exact SP16
                    | (unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia)
                    | (unfold S_A58_walks.P58_V2W_RET; vm_compute; reflexivity) | exact FRM | exact LOC2' ].
                * unfold GzCloseS.gzc_L. rewrite FP. exact (KGZI2 (Z.to_N sl) g SL16 HS2).
                * unfold GzCloseS.gzc_L.
                  exact (GzInHeapS.gz_in_heap_slotS d2 [] LBL2 (Z.to_N sl) g HS2 ltac:(rewrite DB2; exact NDID) PERM2 LREL2 NDK2).
            - exact (ZliftSExitP.zliftS_exit _ ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g) d2 ra0 gh s MR). }
          intros r0 d3 st3 ms3 (POST & EA & (ps & PSL & D3E) & SO3).
          exact (core58_K3C_t1 F d s ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DINV ROOM NB0 SVL SVC LOCC FRM FSZ GROOM EXK LA LBL V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ ASTRc1 A16 ALO ARS ATR AB47 INB PKC E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR E27 E28 WP WPL WCUR WHL AL BR WFC LS L1 HN L3 SPB0 PLEN PB DH1 B0R CHB sl M HSC D1E m1 y13 y14 y15 y16 V1 HN1 PB1 MU1 WM1 MI1 FB NB CHPB WFC1 m2 y12 V2 MU2 WM2 MI2 HN2 CVq CHq SR k p n EC SK SL16 FPOS HK HPP PR HN' FE PW HKE KE KGZI KGZ g HPg EN W0 Pd1 Fd1 Gd1 B1R CHB1 HNE3 GSM MODEW HW3 B3 MU WM D2E CH1 MP1 MF1 CH2 REL1 REL2 WF1 WF2 EQD PCSD PC2 CHc CHc1 ST2 WB MC2 SV2 NDID PERM LREL NDG OKG LA2 LBL2 NL2 LR2 V2' REL2' WF2' CH2' SCR2 HP2 BRK2 AEF2 SO2 PAY2 CFG2 IB21 IB22 IB23 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2' AUX2 GZ2 ASTRc2 PERM2 LREL2 KGZI2 DH2 DB2 DA2 HS2 NDK2 FP LOC2' HW2 VV2 VK3 ra0 gh MR GS32 GCFG EVOK GTK NTK RQ PK KEPT r0 d3 st3 ms3 POST EA ps PSL D3E SO3).
        *
          exfalso. exact (HNW2 CHq).

  Qed.
End ArmS58.
