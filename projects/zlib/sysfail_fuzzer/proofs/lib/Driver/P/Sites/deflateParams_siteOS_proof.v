(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateGz DeflateApi2 DeflInvBk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BlkDef BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A4_bk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_params_pm_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflateParams_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
Module SLI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
Module SSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.
Module SLB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.
Module SZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module SBK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.
Module SBD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.
Module SLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.
Module SZ1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.
Module SZ2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.
Module PIL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_infpush_lib.
Module HNT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.
Module BPM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.blk_params_pm_r2.

 
Lemma gz_run_def_slot_setD : forall (d : DS) (i : N) (z : zstrm) (ds : deflate_state) (n : Z),
  (forall j g0, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g0) -> GzBoundS.gz_runU (d_steps d) g0) ->
  forall j g0, (j < 16)%N -> h_p (nthN j (d_h (def_slot_set d i z ds n)) h_empty) = Some (ZO_gz g0) ->
    GzBoundS.gz_runU (d_steps (def_slot_set d i z ds n)) g0.
Proof.
  intros d i z ds n G j g0 J H. unfold def_slot_set in H |- *. cbn [sd_h d_h d_steps] in H |- *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d) i j
              {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} h_empty) as [E|E];
    rewrite E in H; [cbn in H; discriminate H| exact (G j g0 J H)].
Qed.

Lemma unsigned_lit_dtS : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hz.
Qed.

 
Lemma def_blks_of_bkS : forall s' s, DeflInvBk.bk s' = DeflInvBk.bk s -> SLI.def_blks s' = SLI.def_blks s.
Proof.
  intros s' s B. unfold DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _. unfold SLI.def_blks. rewrite E1, E2, E3, E4, E5.
  reflexivity.
Qed.

 
Lemma dho_used_onS : forall t n s s', SZT.def_hdr_ok t n s -> (Z.land n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED = 0 -> False) ->
  DeflateHdrpDef.HDRP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead s)) s' ->
  ds_gzhead s' = ds_gzhead s -> Z.abs (ds_wrap s') = Z.abs (ds_wrap s) -> SZT.def_hdr_ok t n s'.
Proof.
  intros t n s s' (H1 & H2 & H3) U H G W. unfold SZT.def_hdr_ok. rewrite G. split; [exact H|]. split.
  - rewrite W. exact H2.
  - intros U0. exfalso. exact (U U0).
Qed.

Lemma In_set_nthS {A} : forall (l : list A) i v x, In x (set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H.
  - contradiction.
  - contradiction.
  - destruct H as [H|H]; [left; congruence| right; right; exact H].
  - destruct H as [H|H]; [right; left; exact H|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.

Lemma NoDup_map_eqS {A B} (f : A -> B) : forall l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|a' l' NI ND']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.



Lemma ztinv_def_setS : forall (d : DS) (i : N) z ds z' ds' n,
  SZT.ztinv d -> nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  (N.to_nat i < length (d_h d))%nat ->
  ds_gzhead ds' = ds_gzhead ds -> SZT.def_hdr_ok (d_t d) n ds' ->
  SZT.ztinv (def_slot_set d i z' ds' n).
Proof.
  intros d i z ds z' ds' n ZT NTH LEN EG DH.
  assert (IN0 : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} (d_h d))
    by (rewrite <- NTH, nthN_nth; apply nth_In; exact LEN).
  assert (INV : forall x, In x (d_h (def_slot_set d i z' ds' n)) ->
                  x = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n |} \/ In x (d_h d)).
  { intros x Hx. unfold def_slot_set in Hx. cbn in Hx. rewrite set_nthN_set_nth in Hx. exact (In_set_nthS _ _ _ _ Hx). }
  destruct ZT as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12).
  unfold SZT.ztinv, SZT.HDR_IDS_FRESH, SZT.IBUF_IDS, SZT.DEF_GZHEAD_NUL, SZT.INF_HEAD_IDS, SZT.IHDR_VIEW,
    SZT.INF_HEAD_FIT, SZT.DEF_GZHEAD_XLEN, SZT.HEAD_ROLES, SZT.INF_CAR, SZT.WIN_BYTES, SZT.DEF_HDRP,
    SZT.GZ_SLOT_MODE in *.
  assert (ET : DState.d_t (def_slot_set d i z' ds' n) = DState.d_t d) by reflexivity. rewrite ET.
  split; [exact Z1|]. split; [exact Z2|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. rewrite EG. exact (Z3 _ z ds IN0 eq_refl).
    - exact (Z3 x z0 ds0 Hx' Hp). }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z4 x z0 st0 Hx' Hp)]. }
  split; [exact Z5|].
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z6 x z0 st0 Hx' Hp)]. }
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. rewrite EG. intros NZ. exact (Z7 _ z ds IN0 eq_refl NZ).
    - exact (Z7 x z0 ds0 Hx' Hp). }
  split.
  { destruct Z8 as [Z8a Z8b]. split.
    - intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
      + cbn in Hp. injection Hp as <- <-. rewrite EG. exact (Z8a _ z ds IN0 eq_refl).
      + exact (Z8a x z0 ds0 Hx' Hp).
    - intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z8b x z0 st0 Hx' Hp)]. }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z9 x z0 st0 Hx' Hp)]. }
  split; [exact Z10|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp |- *. injection Hp as <- <-. exact DH.
    - exact (Z11 x z0 ds0 Hx' Hp). }
  { lazymatch goal with
    | |- _ /\ _ =>
        split;
        [ intros x g Hx Hp; destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (proj1 Z12 x g Hx' Hp)]
        | exact (proj2 Z12) ]
    | |- _ => intros x g Hx Hp; destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z12 x g Hx' Hp)]
    end. }
Qed.

 
Lemma dinv_def_keepS : forall (d : DS) (i : N) z ds' n,
  dinv d -> 0 <= n < 2^64 -> dinv (def_slot_set d i z ds' n).
Proof.
  intros d i z ds' n D Hn. pose proof (vw_h_len _ (di_wf _ D)) as Hlen. unfold def_slot_set.
  apply SSP.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SLI.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; unfold K_DEF; lia].
  - rewrite set_nthN_set_nth. apply SLI.Forall_set_nth; [exact (di_h0 _ D)| cbn; unfold K_DEF; intros H; lia].
  - rewrite set_nthN_set_nth. apply SLI.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; discriminate E].
Qed.

Lemma hs_rel_set_hpS : forall (hp : option DslZlibS.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *.
    destruct R1 as (R1a & R1b & R1c & R1d). rewrite EK, EN. split; [exact R1a|]. split; [exact (EP p R1b R1c)|].
    split; [exact R1c| exact R1d].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

Lemma vm_rel_sd_hS : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c hs,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof.
  intros hp PAY CFG d c hs R H.
  pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                   & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
  unfold vm_rel. cbn -[zlength]. tauto.
Qed.

Lemma slots_blks_set_sameS : forall (hs : list (handle DslZlibS.zobj)) i e',
  (i < length hs)%nat -> SLI.obj_blks (h_p e') = SLI.obj_blks (h_p (nth i hs h_empty)) ->
  SLI.slots_blks (set_nth i hs e') = SLI.slots_blks hs.
Proof.
  induction hs as [|x hs IH]; intros [|i] e' Hi E; cbn in Hi |- *; try lia.
  - unfold SLI.slots_blks in *. cbn. rewrite E. reflexivity.
  - unfold SLI.slots_blks in *. cbn. f_equal. apply IH; [lia| exact E].
Qed.

Lemma blk_ivls_forallS : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (SZ2.blk_ivls L ids).
Proof.
  intros L ids P. unfold SZ2.blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.

Lemma outside_blk_ivlsS : forall L ids (W : list ivl) a,
  (forall b blk, In b ids -> L b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) -> outside W a ->
  outside (SZ2.blk_ivls L ids ++ W) a.
Proof.
  intros L ids. unfold SZ2.blk_ivls. induction ids as [|b ids IH]; intros W a H O; cbn [flat_map]; [exact O|].
  rewrite <- app_assoc. destruct (L b) as [blk|] eqn:E; cbn [app].
  - cbn [outside]. split; [exact (H b blk (or_introl eq_refl) E)|].
    apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
  - apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
Qed.

Lemma disjoint_blk_ivlsS : forall L ids (W : list ivl) A n,
  (forall b blk, In b ids -> L b = Some blk -> A + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= A) ->
  disjoint_from W A n -> disjoint_from (SZ2.blk_ivls L ids ++ W) A n.
Proof.
  intros L ids. unfold SZ2.blk_ivls. induction ids as [|b ids IH]; intros W A n H O; cbn [flat_map]; [exact O|].
  rewrite <- app_assoc. destruct (L b) as [blk|] eqn:E; cbn [app].
  - cbn [disjoint_from]. split; [exact (H b blk (or_introl eq_refl) E)|].
    apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
  - apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
Qed.

 
Lemma outside_strmS : forall L pv ds (W : list ivl) a,
  ~ (pv <= a < pv + SZ1.ZSTRM_SIZE) ->
  (forall b blk, In b (SLI.def_blks ds) -> L b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
  outside W a -> outside (SZ2.strm_ivls L pv ds ++ W) a.
Proof.
  intros L pv ds W a H1 H2 H3. unfold SZ2.strm_ivls. cbn [app outside]. split; [exact H1|].
  apply outside_blk_ivlsS; [exact H2| exact H3].
Qed.

Lemma disjoint_strmS : forall L pv ds (W : list ivl) A n,
  (A + n <= pv \/ pv + SZ1.ZSTRM_SIZE <= A) ->
  (forall b blk, In b (SLI.def_blks ds) -> L b = Some blk -> A + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= A) ->
  disjoint_from W A n -> disjoint_from (SZ2.strm_ivls L pv ds ++ W) A n.
Proof.
  intros L pv ds W A n H1 H2 H3. unfold SZ2.strm_ivls. cbn [app disjoint_from]. split; [exact H1|].
  apply disjoint_blk_ivlsS; [exact H2| exact H3].
Qed.



Lemma lrem_subS : forall b bl LBL x, SLB.lbl_rel bl LBL -> In x (SLB.lrem b bl LBL) -> In x LBL.
Proof.
  intros b bl LBL x Hr Hx. destruct (SLB.bmap bl LBL b) as [blk|] eqn:E.
  - eapply Permutation_in; [exact (SLB.lrem_perm b bl LBL blk Hr E)| right; exact Hx].
  - rewrite (SLB.lrem_none b bl LBL Hr E) in Hx. exact Hx.
Qed.
Lemma lrems_subS : forall F bl LBL x, SLB.lbl_rel bl LBL -> In x (SLB.lrems F bl LBL) -> In x LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL x Hr Hx; cbn in Hx; [exact Hx|].
  apply (lrem_subS b bl LBL x Hr). eapply IH; [apply SLB.lrem_brem_rel; exact Hr| exact Hx].
Qed.
Lemma lrem_NoDupS : forall b bl LBL, SLB.lbl_rel bl LBL -> List.NoDup LBL -> List.NoDup (SLB.lrem b bl LBL).
Proof.
  intros b bl LBL Hr ND. destruct (SLB.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (Permutation_NoDup (Permutation_sym (SLB.lrem_perm b bl LBL blk Hr E)) ND) as N2.
    inversion N2; assumption.
  - rewrite (SLB.lrem_none b bl LBL Hr E). exact ND.
Qed.
Lemma lrems_notinS : forall F bl LBL b blk, SLB.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup LBL ->
  In b F -> SLB.bmap bl LBL b = Some blk -> ~ In blk (SLB.lrems F bl LBL).
Proof.
  induction F as [|b0 F IH]; intros bl LBL b blk Hr ND NL Hb E Hin; [destruct Hb|]. cbn in Hin.
  destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (Permutation_NoDup (Permutation_sym (SLB.lrem_perm b0 bl LBL blk Hr E)) NL) as N2.
    inversion N2 as [|? ? NI _]; subst. apply NI.
    eapply lrems_subS; [apply SLB.lrem_brem_rel; exact Hr| exact Hin].
  - destruct Hb as [Hb|Hb]; [exfalso; exact (NE (eq_sym Hb))|].
    eapply (IH (SLB.brem b0 bl) (SLB.lrem b0 bl LBL) b blk);
      [apply SLB.lrem_brem_rel; exact Hr| apply SLB.NoDup_brem; exact ND| apply lrem_NoDupS; [exact Hr| exact NL]
      | exact Hb| | exact Hin].
    rewrite SLB.brem_remove. rewrite (SLB.bmap_rem b0 bl LBL b ND NE Hr). exact E.
Qed.

 
Lemma rauxv_ok_frameS {rc : runConstT} : forall (m m' : mem) B,
  rauxv_ok m B ->
  (forall a, (B <= a < 2^64 \/ RAUXV_CELL <= a < RAUXV_CELL + 8) ->
     m' (wa a) = m (wa a) /\ (wview psegsS m (wa a) <> None -> wview psegsS m' (wa a) <> None)) ->
  rauxv_ok m' B.
Proof.
  intros m m' B (av & vs & r & rnd & C & BA & BS & R1 & R2 & R3 & R4 & R5 & R6) AG.
  exists av, vs, r, rnd. split; [| split; [| split]].
  - eapply rw_cells_agree'; [exact C|]. intros a Ha. apply AG. right. cbn in Ha. lia.
  - eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply AG. left.
    rewrite u64s_length in Ha. lia.
  - eapply bytes_at_agree'; [exact BS|]. intros a Ha. apply AG. left. rewrite length_le8 in Ha. cbn in Ha. lia.
  - exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
Qed.



Lemma scratch_ok_out4S : forall m m' (d : DS) LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n (bs junk : list byte),
  zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true -> zt_win_ok (d_t d) = true ->
  rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))] ->
  rw_cells psegsS m (A1 + 16) [CB 8192 j1] -> rw_cells psegsS m (A2 + 16) [CB 16384 j2] -> rw_cells psegsS m (A3 + 16) [CB 32768 j3] ->
  0 <= n <= 16384 -> munch W m m' -> wmono psegsS m m' ->
  disjoint_from W (PDSL_STATICS + 8) 32 -> disjoint_from W (A1 + 16) 8192 -> disjoint_from W (A3 + 16) 32768 ->
  disjoint_from W (A2 + 16 + n) (16384 - n) ->
  rw_cells psegsS m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] -> Z.of_nat (length bs) <= n ->
  scratch_ok m' d (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
Proof.
  intros m m' d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n bs junk T1 T2 T3 T4 SC J1 J2 J3 NR MU WM D1 D2 D3 D4 OUT BL.
  pose proof (rw_cells_split_CB psegsS m (A2 + 16) [] 16384 j2 [] [Z.to_nat n; Z.to_nat (16384 - n)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (n + (16384 - n)) with 16384 by lia; reflexivity)) as J2s.
  cbn [mk_CB_cells app] in J2s.
  lazymatch type of J2s with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (jh := x1) in J2s; set (jt := x2) in J2s end.
  pose proof (proj1 (rw_cells_app psegsS m (A2 + 16) [CB (Z.to_nat n) jh] [CB (Z.to_nat (16384 - n)) jt]) J2s) as [_ J2t].
  cbn [cells_size csize Nat.add] in J2t. replace (A2 + 16 + Z.of_nat (Z.to_nat n + 0)) with (A2 + 16 + n) in J2t by lia.
  assert (J2t' : rw_cells psegsS m' (A2 + 16 + n) [CB (Z.to_nat (16384 - n)) jt]).
  { eapply rw_cells_transport; [exact J2t| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact D4. }
  assert (J2n : rw_cells psegsS m' (A2 + 16) ([] ++ [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk; CB (Z.to_nat (16384 - n)) jt] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegsS m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] [CB (Z.to_nat (16384 - n)) jt])).
    split; [exact OUT|]. cbn [cells_size csize Nat.add].
    replace (A2 + 16 + Z.of_nat (length bs + (Z.to_nat (n - Z.of_nat (length bs)) + 0))) with (A2 + 16 + n) by lia. exact J2t'. }
  pose proof (rw_cells_merge psegsS m' (A2 + 16) [] _ [] J2n) as J2m. cbn [app cells_size csize cells_bytes cbytes] in J2m.
  assert (EN : (length bs + (Z.to_nat (n - Z.of_nat (length bs)) + (Z.to_nat (16384 - n) + 0)))%nat = Z.to_nat 16384).
  { apply Nat2Z.inj. rewrite (Z2Nat.id 16384) by lia. rewrite !Nat2Z.inj_add, !Z2Nat.id by lia. change (Z.of_nat 0) with 0. lia. }
  rewrite EN in J2m. clear EN.
  change (Z.to_nat 16384) with 16384%nat in J2m.
  unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
  do 12 eexists. split; [reflexivity|].
  split; [eapply rw_cells_transport; [exact SC| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D1]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D2]|].
  split; [exact J2m|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D3].
Qed.

Section DparSiteProofS.
  Context {rc : runConstT}.
   
  Hypothesis blk_params_pm_r2 : BPM.blk_params_pm_r2_stmt.

  Theorem deflateParams_siteOS_proof : deflateParams_siteOS_stmt.
  Proof using blk_params_pm_r2.
    unfold deflateParams_siteOS_stmt.
    intros librep hp srep_def trep tfp LFR LSD TFP TFR LBK LZT LHS LHN LZS ZD2 RDIL R4ZL BYXL.
    unfold deflateParams_siteOS_body, dpar_postS.
    intros F d st m c slot z ds hnv lvl strat oc sout sp frame
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC DI DBLK FRC FSZ S16 SPLE ROOM SLT NTH USED SOC CUR SOR OCR LVR STR ED2 EFL EC1 X1E FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold DEFLATEPARAMS_DEPTH_S in ROOM.
    assert (ROOMn : ac_lo F + 16384 <= sp) by (unfold SZ1.ZD_STACK_P in ROOM; lia).
    assert (SDF : S_DS_FRAME = 336) by reflexivity.
    assert (LOSP : ac_lo F <= ac_sp F - S_DS_FRAME) by (unfold ARM_STACK_S in ALO; lia).
    assert (SPR : 0 <= sp < 2^64) by (unfold S_TR_FRAME in AAB; lia).
    assert (SLTn : (N.to_nat slot < length (d_h d))%nat) by (rewrite (vw_h_len _ (di_wf _ DI)); lia).
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
     
    destruct (LSD m d (pws c) LA LBL slot z ds LR SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP)))
      as (HA & SREP & TR & TZS & CLOSE).
    destruct (LZS m d (pws c) LA LBL slot (ZO_def z ds) LR SLT HPS ltac:(left; exists z, ds; reflexivity))
      as (p & A & t & INA & ZA1 & ZA2).
    set (pv := nthN slot (pws c) 0) in *.
    assert (INL : In (p, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (Q1 & _ & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q3, Q4, Q5.
     
    assert (PV7 : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) by (clear - Q5 ZA1 ZA2; lia).
    assert (ZIMG : forall a, AddrPS.img_lo <= a < AddrPS.img_hi -> ~ (A <= a < A + t)) by (intros a Ha R; clear - Q5 Ha R; lia).
    assert (ZIMGd : forall Ad n, AddrPS.img_lo <= Ad -> Ad + n <= AddrPS.img_hi -> Ad + n <= pv \/ pv + 112 <= Ad)
      by (intros Ad n H1 H2; clear - PV7 H1 H2; lia).
    clear Q5.
    set (L3 := SLB.bmap (d_blocks d) LBL) in *.
    set (Lall := ac_lb F ++ LA ++ LBL) in *.
    assert (INB3 : forall b blk, L3 b = Some blk -> In blk LBL) by (intros b blk E; eapply SLB.bmap_In; exact E).
    assert (INB3L : forall b blk, L3 b = Some blk -> In blk Lall)
      by (intros b blk E; unfold Lall; apply in_or_app; right; apply in_or_app; right; exact (INB3 b blk E)).
    assert (RNG : forall b, In b Lall -> 0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= ATOP
                                          /\ (blk_addr b + blk_size b <= AddrPS.img_lo \/ AddrPS.img_hi <= blk_addr b)).
    { intros b Hb. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & _ & R3 & R4 & R5).
      exact (conj R1 (conj R3 (conj R4 R5))). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDL.
    assert (NDV : List.NoDup Lall) by exact (NoDup_map_inv _ _ NDL).
    assert (APART : forall b1 b2 a, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                      blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2)).
    { intros b1 b2 a H1 H2 NE R1 R2. assert (NI : blk_id b1 <> blk_id b2) by (intros EI; exact (NE (NoDup_map_eqS blk_id _ b1 b2 NDL H1 H2 EI))).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 HP H1 H2 NI) as [D|D]; lia. }
    assert (NDLBL : List.NoDup LBL) by (unfold Lall in NDV; apply NoDup_app_remove_l in NDV; apply NoDup_app_remove_l in NDV; exact NDV).
    assert (NOTLB : forall blk, In blk LBL -> ~ In blk (ac_lb F)).
    { intros blk H1 H2. apply (nodup_app_both (ac_lb F) (LA ++ LBL) blk NDV H2). apply in_or_app; right; exact H1. }
    assert (NOTLA : forall blk, In blk LBL -> ~ In blk LA).
    { intros blk H1 H2. unfold Lall in NDV. apply NoDup_app_remove_l in NDV. exact (nodup_app_both LA LBL blk NDV H2 H1). }
    pose proof (LBK m d (pws c) LA LBL LR) as (PERM & LREL).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof (LZT m d (pws c) LA LBL LR) as ZT.
     
    assert (IN0 : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} (d_h d))
      by (rewrite <- NTH, nthN_nth; apply nth_In; exact SLTn).
    pose proof ZT as (_ & _ & ZG & _ & _ & _ & ZX & _ & _ & _ & ZH & _).
    pose proof (ZG _ z ds IN0 eq_refl) as GZ. pose proof (ZX _ z ds IN0 eq_refl) as XLN. pose proof (ZH _ z ds IN0 eq_refl) as DH.
    cbn [h_n] in DH. clear ZG ZX ZH.
     
    pose proof (RDIL _ _ _ _ _ _ SREP) as RDI.
    destruct (R4ZL _ _ _ _ _ _ SREP) as (RR4 & TI & TO & DT).
    pose proof (SBD.dblk_slot d slot z ds DBLK HPS) as BLK.
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS m _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCC) as [_ SCR2].
    pose proof (proj1 (rw_cells_app psegsS m _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCR2) as [SCO _].
    replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in SCO by (cbn; lia).
    clear SCR2.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    assert (IN2L : In (p2, A2, 16400) Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (O1 & _ & O3 & O4 & O5).
    cbn [blk_addr blk_size fst snd] in O1, O3, O4, O5.
    assert (OUT11 : A2 + 16 + oc <= AddrPS.img_lo \/ AddrPS.img_hi <= A2 + 16) by (clear - O5 OCR; lia).
    assert (OIMG : forall a, AddrPS.img_lo <= a < AddrPS.img_hi -> ~ (A2 <= a < A2 + 16400)) by (intros a Ha R; clear - O5 Ha R; lia).
    assert (OIMGd : forall Ad n, AddrPS.img_lo <= Ad -> Ad + n <= AddrPS.img_hi -> Ad + n <= A2 + 16 \/ A2 + 16 + oc <= Ad)
      by (intros Ad n H1 H2; clear - O5 OCR H1 H2; lia).
    clear O5.
    assert (ESO : sout = A2 + 16).
    { pose proof (PIL.rw_cells_C8_eq20 _ _ _ _ SOC SCO) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !unsigned_lit in EA by lia. exact EA. }
    subst sout. clear SCO.
    assert (TLS : scr_tail LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    assert (TL2 : In (p2, A2, 16400) (scr_tail LA)) by (rewrite TLS; right; left; reflexivity).
     
    assert (ZAP : forall a, A2 <= a < A2 + 16400 -> ~ (A <= a < A + t)).
    { intros a Ha. exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p2, A2, 16400) (p, A, t) a HP TL2 INA Ha). }
    assert (LAP : forall blk a, In blk LBL -> blk_addr blk <= a < blk_addr blk + blk_size blk -> ~ (A2 <= a < A2 + 16400)).
    { intros blk a Hb Ra R2. exact (PIL.tail_apart_lbl20 st (ac_lb F) LA LBL m (p2, A2, 16400) blk a HP TL2 Hb R2 Ra). }
     
    assert (DJB : forall b1 b2, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                    blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
    { intros b1 b2 H1 H2 NE. assert (NI : blk_id b1 <> blk_id b2) by (intros EI; exact (NE (NoDup_map_eqS blk_id _ b1 b2 NDL H1 H2 EI))).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 HP H1 H2 NI) as [D|D]; [left| right]; lia. }
    assert (NEtail : forall bt, In bt (scr_tail LA) -> 0 < blk_size bt -> bt <> (p, A, t)).
    { intros bt Hbt Hs E. destruct (RNG bt ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt))
        as (R1 & R2 & R4 & R5).
      apply (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m bt (p, A, t) (blk_addr bt) HP Hbt INA); [lia|].
      rewrite <- E. lia. }
    assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (IN3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    assert (IN1L : In (p1, A1, 8208) Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact IN1).
    assert (IN3L : In (p3, A3, 32784) Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact IN3).
    assert (TL1 : In (p1, A1, 8208) (scr_tail LA)) by (rewrite TLS; right; right; left; reflexivity).
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)) by (rewrite TLS; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (I1 & _ & _ & I4 & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (U1 & _ & _ & U4 & _).
    cbn [blk_addr blk_size fst snd] in I1, I4, U1, U4.
     
    pose proof (rw_cells_split_CB psegsS m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; Z.to_nat (16384 - oc)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (oc + (16384 - oc)) with 16384 by lia; reflexivity)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    lazymatch type of J2s with rw_cells _ _ _ (CB _ ?y1 :: CB _ ?y2 :: _) => set (jh := y1) in J2s; set (jt := y2) in J2s end.
    pose proof (proj1 (rw_cells_app psegsS m (A2 + 16) [CB (Z.to_nat oc) jh] [CB (Z.to_nat (16384 - oc)) jt]) J2s) as [JO _].
     
    assert (IMG_OFF : forall a, AddrPS.img_lo <= a < AddrPS.img_hi ->
                        forall b blk, In b (SLI.def_blks ds) -> L3 b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros a Ha b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). lia. }
    assert (IMG_LO : AddrPS.img_hi <= ac_lo F) by (lia).
    assert (TFA : forall a, tfp (d_t d) LA HA a ->
                    0 <= a < 2^64 /\ ~ (pv <= a < pv + 112)
                    /\ (forall b blk, In b (SLI.def_blks ds) -> L3 b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))
                    /\ ~ (A2 <= a < A2 + 16400) /\ a < ac_lo F).
    { intros a Ha. pose proof (TZS a Ha) as NZ.
      destruct (TFP m (d_t d) LA HA a TR Ha) as [IH|(b & Hb & Rb)].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.ihdr_range in IH.
        split; [unfold PDSL_STATICS in *; lia|]. split; [exact NZ|]. split; [apply IMG_OFF; unfold PDSL_STATICS in *; lia|].
        split; [exact (OIMG a ltac:(unfold PDSL_STATICS in *; lia))| unfold PDSL_STATICS in *; lia].
      - assert (HbA : In b Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
        destruct (RNG b HbA) as (R1 & R2 & R4 & R5).
        split; [lia|]. split; [exact NZ|]. split.
        + intros b' blk Hb' E. apply (APART b blk a HbA (INB3L b' blk E)); [| exact Rb].
          intros <-. exact (NOTLA b (INB3 b' b E) (In_lib_arena _ _ Hb)).
        + split; [intros R2'; exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p2, A2, 16400) b a HP TL2 Hb R2' Rb)| lia]. }
     
    destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as [ds' zr] eqn:ESP.
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    eapply evt_cut.
    { eapply (SZ2.zd2_params _ _ ZD2 L3 HA LA (d_t d) m FR fc x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) pv lvl strat (A2 + 16) oc z ds jh).
      - exact SREP.
      - exact TR.
      - unfold SZ2.zd_pre. unfold wz. rewrite unsigned_lit_dtS by exact SPR.
        split; [exact MEMI|]. split; [exact STL|]. split; [unfold SZ1.ZD_STACK_P in *; lia|].
        split; [exact S16|]. split; [exact X1E| exact FRM].
      - unfold SZ2.stk_apart, SZ2.strm_ivls. unfold wz. rewrite unsigned_lit_dtS by exact SPR.
        constructor.
        + right. cbn [fst snd]. unfold SZ1.ZSTRM_SIZE. lia.
        + apply blk_ivls_forallS. intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5).
          right. cbn [fst snd]. lia.
      - exact UR.
      - exact CE.
      - exact PV7.
      - exact CUR.
      - exact JO.
      - lia.
      - exact OUT11.
      - lia.
      - unfold wz. rewrite unsigned_lit_dtS by exact SPR. right. lia.
      - lia.
      - lia.
      - exact EFL.
      - exact ED2.
      - exact EC1.
      - intros a Ha. split.
        + intros Fs. hnf in Fs. lazymatch type of Fs with (_ <= _ < _ + ?s) => replace s with 112 in Fs by reflexivity end.
          apply (ZAP a); lia.
        + intros (b0 & blk0 & Hb0 & Hblk0 & R0). apply (LAP blk0 a (INB3 b0 blk0 Hblk0) R0). lia.
      - unfold wz. rewrite unsigned_lit_dtS by exact SPR. unfold S_TR_FRAME in AAB. lia.
      - unfold SZ1.ZSTRM_SIZE. lia.
      - lia.
      - intros m2 MU2. unfold wz in MU2. rewrite unsigned_lit_dtS in MU2 by exact SPR.
        apply (TFR m m2 (d_t d) LA HA TR). intros a Ha.
        destruct (TFA a Ha) as (Ra & Rz & Rb & R2 & Rl). apply MU2. rewrite wa_unsigned by exact Ra.
        apply outside_strmS; [unfold SZ1.ZSTRM_SIZE; exact Rz| exact Rb|].
        cbn [outside]. split; [lia| split; [lia| exact I]].
      - exact (proj1 DH).
      - intros NZ. destruct GZ as [G0|(_ & N1 & N2)]; [contradiction|]. split; [exact N1|]. split; [exact N2|]. exact (XLN NZ). }
    intros ms' PO. rewrite ESP in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR
                    & MU & WM & MI' & ST' & SREPQ & CURQ & (junk' & OUTQ) & OLEN & OBY & HDRPQ).
    unfold wz in MU, ST'. rewrite unsigned_lit_dtS in MU, ST' by exact SPR.
    apply evt_done. cbv beta iota.
     
    assert (EBLK : SLI.def_blks ds' = SLI.def_blks ds)
      by exact (def_blks_of_bkS _ _ (A4_bk.params_bk _ _ _ _ _ _ _ ESP)).
    pose proof (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP) as EGZ.
     
    assert (DH' : SZT.def_hdr_ok (d_t d) hnv ds').
    { pose proof (ZdHdrpApiU.wr_params_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as WR.
      rewrite ESP in WR.
      apply (dho_used_onS _ _ ds ds' DH); [intros U0; apply USED; exact U0| exact HDRPQ| exact EGZ| exact WR]. }
    assert (BLKQ : SBK.dsk_blk ds').
    { pose proof (blk_params_pm_r2 (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds z oc lvl strat RR4 RDI TI TO DT
                    ltac:(lia) (proj1 DH)
                    ltac:(intros NZ; destruct GZ as [G0|(_ & N1 & N2)]; [contradiction| exact (conj N1 (conj N2 (XLN NZ)))])
                    (fun _ => BYXL m (d_t d) LA HA (ds_gzhead ds) TR) BLK) as BKQ.
      rewrite ESP in BKQ. exact BKQ. }
     
    clear SREP RDI RR4 TI TO DT BLK JO PV7 OUT11 ED2 EFL EC1 LVR STR X1E S16 A16 STL ROOM HDRPQ TZS CUR USED.
     
    assert (OUTW : forall a, 0 <= a < 2^64 -> ~ (pv <= a < pv + 112) ->
                     (forall b blk, In b (SLI.def_blks ds) -> L3 b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
                     ~ (A2 + 16 <= a < A2 + 16 + oc) -> (a < ac_lo F \/ sp <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha H1 H2 H3 H4. apply MU. rewrite wa_unsigned by exact Ha. rewrite <- app_assoc.
      apply outside_strmS; [unfold SZ1.ZSTRM_SIZE; exact H1| exact H2|]. cbn [app outside].
      split; [exact H3| split; [lia| exact I]]. }
    assert (DISJ : forall Ad n, (Ad + n <= pv \/ pv + 112 <= Ad) ->
                     (forall b blk, In b (SLI.def_blks ds) -> L3 b = Some blk -> Ad + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= Ad) ->
                     (Ad + n <= A2 + 16 \/ A2 + 16 + oc <= Ad) -> (Ad + n <= ac_lo F \/ sp <= Ad) ->
                     disjoint_from ((SZ2.strm_ivls L3 pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, sp)]) Ad n).
    { intros Ad n H1 H2 H3 H4. rewrite <- app_assoc.
      apply disjoint_strmS; [unfold SZ1.ZSTRM_SIZE; exact H1| exact H2|]. cbn [app disjoint_from].
      split; [exact H3| split; [exact H4| exact I]]. }
    assert (BLKLO : forall b blk, In b (SLI.def_blks ds) -> L3 b = Some blk -> blk_addr blk + blk_size blk <= ac_lo F
                                   /\ (blk_addr blk + blk_size blk <= AddrPS.img_lo \/ AddrPS.img_hi <= blk_addr blk)).
    { intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). split; [lia| exact R5]. }
    assert (LOWB : forall b, In b Lall -> forall a, blk_addr b <= a < blk_addr b + blk_size b ->
                     0 <= a < 2^64 /\ a < ac_lo F /\ (forall b' blk, In b' (SLI.def_blks ds) -> L3 b' = Some blk -> b <> blk ->
                                                          ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))).
    { intros b Hb a Ha. destruct (RNG b Hb) as (R1 & R2 & R4 & R5). split; [lia|]. split; [lia|].
      intros b' blk Hb' E NE. exact (APART b blk a Hb (INB3L b' blk E) NE Ha). }
     
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ (di_wf _ DI)) as VH. rewrite Forall_forall in VH.
      assert (INs : In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth; apply nth_In; exact SLTn).
      rewrite NTH in INs. pose proof (VH _ INs) as X. cbn in X. lia. }
    assert (LR' : librep m' (def_slot_set d slot (zr_strm zr) ds' hnv) (pws c) LA LBL).
    { eapply (CLOSE m' (def_slot_set d slot (zr_strm zr) ds' hnv) LBL (zr_strm zr) ds' [] [] [] HA).
      - unfold def_slot_set. cbn. rewrite NTH. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros k h E. exact E.
      - intros x [].
      - reflexivity.
      - reflexivity.
      - exact I.
      - exact NDB.
      - exact NDB.
      - unfold def_slot_set. cbn [sd_h d_h d_blocks]. rewrite set_nthN_set_nth. rewrite slots_blks_set_sameS; [exact PERM| exact SLTn|].
        rewrite <- nthN_nth, NTH. cbn. exact EBLK.
      - exact (ztinv_def_setS d slot z ds (zr_strm zr) ds' hnv ZT NTH SLTn EGZ DH').
      - exact BLKQ.
      - intros a h _ E. exact E.
      - apply (TFR m m' (d_t d) LA HA TR). intros a Ha. destruct (TFA a Ha) as (Ra & Rz & Rb & R2 & Rl).
        apply OUTW; [exact Ra| exact Rz| exact Rb| lia| left; exact Rl].
      - exact SREPQ.
      - intros a Ha. left. exact Ha.
      - intros a [Ha|[[Ha Hz]|Ha]].
        + destruct Ha as (b' & Hb' & Ra). pose proof (lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L).
          destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | | | left; exact Ra2].
          * intros Rz. assert (NE : (p, A, t) <> b') by (intros <-; exact (NOTLA _ Hb'L (In_lib_arena _ _ INA))).
            apply (APART (p, A, t) b' a INL Hb'A NE); [cbn [blk_addr blk_size fst snd]; lia| exact Ra].
          * intros b blk Hb E. apply (Ra3 b blk Hb E). intros <-.
            exact (lrems_notinS _ _ _ b b' LREL NDB NDLBL Hb E Hb').
          * intros Ro. apply (LAP b' a Hb'L Ra). lia.
        + destruct Ha as (b' & Hb' & Ra). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA).
          destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| exact Hz| | | left; exact Ra2].
          * intros b blk Hb E. apply (Ra3 b blk Hb E). intros <-. exact (NOTLA b' (INB3 b b' E) Hb'LA).
          * intros Ro. exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p2, A2, 16400) b' a HP TL2 Hb' ltac:(cbn [blk_addr blk_size fst snd]; lia) Ra).
        + apply OUTW; [unfold PDSL_STATICS in Ha; lia| intros Rz; apply (ZIMG a); [unfold PDSL_STATICS in *; lia| lia]|
                      | intros Ro; apply (OIMG a); [unfold PDSL_STATICS in *; lia| lia]| left; unfold PDSL_STATICS in Ha; lia].
          apply IMG_OFF. unfold PDSL_STATICS in *. lia.
      - intros a b k Hb E Ra. rewrite EBLK in Hb. change (SLB.bmap (d_blocks d) LBL b = Some k) in E. fold L3 in E.
        destruct (RNG k (INB3L b k E)) as (R1 & R2 & R4 & R5).
        split; [| split].
        + intros (b' & Hb' & Rb'). pose proof (lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (NE : k <> b') by (intros <-; exact (lrems_notinS _ _ _ b k LREL NDB NDLBL Hb E Hb')).
          apply (APART k b' a (INB3L b k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L) NE Ra). exact Rb'.
        + intros (b' & Hb' & Rb'). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (NE : k <> b') by (intros <-; exact (NOTLA k (INB3 b k E) Hb'LA)).
          apply (APART k b' a (INB3L b k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA) NE Ra). exact Rb'.
        + intros Hs. unfold PDSL_STATICS in *. lia. }
     
    set (XL := fun a => (exists b blk, In b (SLI.def_blks ds) /\ L3 b = Some blk /\ blk_addr blk <= a < blk_addr blk + blk_size blk)
                        \/ (pv <= a < pv + 112) \/ (A2 + 16 <= a < A2 + 16 + oc)).
    assert (XLH : libdomS LA LBL XL).
    { intros a [(b & blk & Hb & E & R)|[R|R]].
      - left. exists blk. split; [exact (INB3 b blk E)| exact R].
      - right; left. exists (p, A, t). split; [exact INA| cbn [blk_addr blk_size fst snd]; lia].
      - right; right. exists (p2, A2, 16400). split; [exact TL2| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (PR : rpres Lall (ac_sp F - S_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st Lall (ac_sp F - S_DS_FRAME) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| exact IMG_LO].
      rewrite <- app_assoc. unfold SZ2.strm_ivls. cbn [app]. constructor.
      - left. intros a Ha. right. right. left. cbn [fst snd] in Ha. unfold SZ1.ZSTRM_SIZE in Ha. exact Ha.
      - apply Forall_app. split.
        + apply blk_ivls_forallS. intros b blk Hb E. left. intros a Ha. right. left. exists b, blk.
          split; [exact Hb| split; [exact E| exact Ha]].
        + constructor; [left; intros a Ha; right; right; right; cbn [fst snd] in Ha; exact Ha|].
          constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (ST2 : stk psegsS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
      eapply stk_transport_disjoint; [exact STH| exact MU| exact WM|].
      apply DISJ; [right; lia| | right; lia| right; lia].
      intros b blk Hb E. destruct (BLKLO b blk Hb E) as [B1 B2]. right. lia. }
    assert (HP' : RHEAP st Lall m').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st Lall m m' _ HP MU WM).
      rewrite <- app_assoc. unfold SZ2.strm_ivls. cbn [app]. constructor.
      - right. right. exists (p, A, t). cbn [blk_addr blk_size fst snd]. unfold SZ1.ZSTRM_SIZE. split; [exact INL| lia].
      - apply Forall_app. split.
        + apply blk_ivls_forallS. intros b blk Hb E. right. right. exists blk. cbn [fst snd].
          split; [exact (INB3L b blk E)| lia].
        + constructor; [right; right; exists (p2, A2, 16400); cbn [blk_addr blk_size fst snd]; split; [exact IN2L| lia]|].
          constructor; [left; cbn [fst]; exact CE| constructor]. }
    assert (ERR' : rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [cells_size csize Nat.add].
      apply DISJ; [apply ZIMGd; unfold RERRNO in *; cbn; lia| | apply OIMGd; unfold RERRNO in *; cbn; lia| left; unfold RERRNO in *; cbn; lia].
      intros b blk Hb E. destruct (BLKLO b blk Hb E) as [B1 B2]. unfold RERRNO in *. cbn. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { apply (rauxv_ok_frameS m m' (ac_ab F) AUX). intros a Ha. split; [| intros X; apply WM; exact X].
      destruct Ha as [Ha|Ha].
      - apply OUTW; [unfold S_TR_FRAME in AAB; lia| unfold S_TR_FRAME in AAB; lia| | unfold S_TR_FRAME in AAB; lia
                    | right; unfold S_TR_FRAME in AAB; lia].
        intros b blk Hb E R. destruct (BLKLO b blk Hb E) as [B1 B2]. unfold S_TR_FRAME in AAB. lia.
      - apply OUTW; [unfold RAUXV_CELL in Ha; lia| intros Rz; apply (ZIMG a); [unfold RAUXV_CELL in *; lia| lia]|
                    | intros Ro; apply (OIMG a); [unfold RAUXV_CELL in *; lia| lia]| left; unfold RAUXV_CELL in *; lia].
        apply IMG_OFF. unfold RAUXV_CELL in *. lia. }
    assert (SCR' : scratch_ok m' d LA).
    { rewrite ELA. eapply (scratch_ok_out4S m m' d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 _ oc (to_bytes (zr_output zr)) junk');
        [ exact T1 | exact T2 | exact T3 | exact T4 | exact SCC | exact J1 | exact J2 | exact J3 | lia | exact MU | exact WM
        | | | | | | ].
      - apply DISJ; [apply ZIMGd; unfold PDSL_STATICS in *; lia| | apply OIMGd; unfold PDSL_STATICS in *; lia
                    | left; unfold PDSL_STATICS in *; lia].
        intros b blk Hb E. destruct (BLKLO b blk Hb E) as [B1 B2]. unfold PDSL_STATICS in *. lia.
      - apply DISJ.
        + destruct (DJB _ _ IN1L INL (NEtail _ TL1 ltac:(cbn [blk_size fst snd]; lia))) as [G|G];
            cbn [blk_addr blk_size fst snd] in G; lia.
        + intros b blk Hb E. assert (NE : (p1, A1, 8208) <> blk) by (intros <-; exact (NOTLA _ (INB3 b _ E) IN1)).
          destruct (DJB _ _ IN1L (INB3L b blk E) NE) as [G|G]; cbn [blk_addr blk_size fst snd] in G; lia.
        + destruct (DJB _ _ IN2L IN1L ltac:(intros E; injection E as E1 E2 E3; lia)) as [G|G];
            cbn [blk_addr blk_size fst snd] in G; lia.
        + left. lia.
      - apply DISJ.
        + destruct (DJB _ _ IN3L INL (NEtail _ TL3 ltac:(cbn [blk_size fst snd]; lia))) as [G|G];
            cbn [blk_addr blk_size fst snd] in G; lia.
        + intros b blk Hb E. assert (NE : (p3, A3, 32784) <> blk) by (intros <-; exact (NOTLA _ (INB3 b _ E) IN3)).
          destruct (DJB _ _ IN3L (INB3L b blk E) NE) as [G|G]; cbn [blk_addr blk_size fst snd] in G; lia.
        + destruct (DJB _ _ IN2L IN3L ltac:(intros E; injection E as E1 E2 E3; lia)) as [G|G];
            cbn [blk_addr blk_size fst snd] in G; lia.
        + left. lia.
      - apply DISJ.
        + destruct (DJB _ _ IN2L INL (NEtail _ TL2 ltac:(cbn [blk_size fst snd]; lia))) as [G|G];
            cbn [blk_addr blk_size fst snd] in G; lia.
        + intros b blk Hb E. assert (NE : (p2, A2, 16400) <> blk) by (intros <-; exact (NOTLA _ (INB3 b _ E) IN2)).
          destruct (DJB _ _ IN2L (INB3L b blk E) NE) as [G|G]; cbn [blk_addr blk_size fst snd] in G; lia.
        + right. lia.
        + left. lia.
      - replace (length (to_bytes (zr_output zr))) with (length (zr_output zr)) by (unfold to_bytes; rewrite length_map; reflexivity).
        exact OUTQ.
      - unfold to_bytes. rewrite length_map. unfold zlength in OLEN. lia. }
    assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply DISJ; [right; unfold S_V_OFF; lia| | right; unfold S_V_OFF; lia| right; unfold S_V_OFF; lia].
      intros b blk Hb E. destruct (BLKLO b blk Hb E) as [B1 B2]. unfold S_V_OFF. right. lia. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) (def_slot_set d slot (zr_strm zr) ds' hnv) c).
    { unfold def_slot_set. apply vm_rel_sd_hS; [exact REL|].
      pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                         & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      rewrite set_nthN_set_nth. eapply hs_rel_set_hpS; [exact HSR| exact SLTn| rewrite <- nthN_nth; exact NTH| reflexivity| reflexivity|].
      intros pv0 Hp Hr. cbn in Hp |- *. apply LHS. split; [exact (LHN _ _ Hp)| lia]. }
    pose proof (dinv_def_keepS d slot (zr_strm zr) ds' hnv DI HNR) as DI'.
     
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split.
    { eapply (minvc_close_supdS librep hp F d (def_slot_set d slot (zr_strm zr) ds' hnv) st m m' XL c c LA LBL);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact AEF | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PR | exact XLH
        | exact MI' | exact ST2 | exact HP' | exact CBK | exact ERR' | exact AUX' | exact LR' | exact SCR' | exact V' | exact REL'
        | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | lazymatch type of G23 with
          | _ /\ _ => exact (conj (gz_run_def_slot_setD d slot (zr_strm zr) ds' hnv (proj1 G23)) (proj2 G23))
          | _ => exact (gz_run_def_slot_setD d slot (zr_strm zr) ds' hnv G23)
          end ]. }
    split; [exact DI'|].
    split; [exact CURQ|].
    split; [exact OLEN|]. split; [exact OBY|].
    split.
    { pose proof (proj1 (proj1 (rw_cells_app psegsS m' (A2 + 16) [_] [_]) OUTQ)) as O1'.
      pose proof (rw_cells_bytes_at _ _ _ _ O1') as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    split.
    { eapply rw_cells_transport; [exact SOC| exact MU| exact WM|]. cbn [cells_size csize Nat.add].
      apply DISJ; [apply ZIMGd; unfold PDSL_STATICS in *; lia| | apply OIMGd; unfold PDSL_STATICS in *; lia
                  | left; unfold PDSL_STATICS in *; lia].
      intros b blk Hb E. destruct (BLKLO b blk Hb E) as [B1 B2]. unfold PDSL_STATICS in *. lia. }
    split.
    { intros a Ha HC. split; [| intros X; apply WM; exact X].
      unfold pclientS, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[HC NW]|[HC|[HC _]]].
      - apply OUTW; [exact Ha| lia| | lia| right; lia].
        intros b blk Hb E R. destruct (BLKLO b blk Hb E) as [B1 B2]. lia.
      - destruct HC as (b' & Hb' & Ra).
        assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; left; exact Hb').
        destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | | | left; exact Ra2].
        + intros Rz. assert (NE : (p, A, t) <> b').
          { intros <-. unfold Lall in NDV. exact (nodup_app_both (ac_lb F) (LA ++ LBL) _ NDV Hb' ltac:(apply in_or_app; left; apply In_lib_arena; exact INA)). }
          apply (APART (p, A, t) b' a INL Hb'A NE); [cbn [blk_addr blk_size fst snd]; lia| exact Ra].
        + intros b blk Hb E. apply (Ra3 b blk Hb E). intros <-. exact (NOTLB b' (INB3 b b' E) Hb').
        + intros Ro. assert (NE : (p2, A2, 16400) <> b').
          { intros <-. unfold Lall in NDV. exact (nodup_app_both (ac_lb F) (LA ++ LBL) _ NDV Hb' ltac:(apply in_or_app; left; exact IN2)). }
          apply (APART (p2, A2, 16400) b' a IN2L Hb'A NE); [cbn [blk_addr blk_size fst snd]; lia| exact Ra].
      - apply OUTW; [exact Ha| intros Rz; apply (ZIMG a); lia| | intros Ro; apply (OIMG a); lia| left; lia].
        apply IMG_OFF. lia. }
    eapply rw_cells_transport; [exact FRC| exact MU| exact WM|].
    apply DISJ; [right; lia| | right; lia| right; lia].
    intros b blk Hb E. destruct (BLKLO b blk Hb E) as [B1 B2]. right. lia.
  Qed.
End DparSiteProofS.
