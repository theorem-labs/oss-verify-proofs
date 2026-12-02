(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate P_isd_siteSU_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/KEv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import inflateSetDictionary_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_isd_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres PA_fr_lib PA_minv PA_supd A_closeXP P_infpush_lib ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc KEv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateCarrier InflateCarReq InflateInvW InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepI ZtKeepQ.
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma stk_rpres_up : forall LB SP hi X (m m' : mem), stk psegsUS m SP hi -> USpPres.rpres LB SP X m m' ->
  (forall a, SP <= a < hi -> ~ X a) -> stk psegsUS m' SP hi.
Proof.
  intros LB SP hi X m m' (S0 & S1 & SK) PR NX. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (SK a Ha) as [W (b & Hb)].
  destruct (PR a ltac:(lia) ltac:(left; lia) (NX a Ha)) as [E W'].
  split; [exact (W' W)|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

 
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry. pose proof (P_infpush_lib.rw_cells_C8_eq20 m A _ _ H1 H2) as E.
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

Section IsdSiteSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.

   
  Lemma nodup_app_intro_sO : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
  Proof.
    intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
    - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
    - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
  Qed.
  Lemma ids_ok_grant_sO : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
    (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
  Proof.
    intros nb bl n0 n [FA ND] Hn HB NDb. split.
    - apply Forall_app. split.
      + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
      + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
    - rewrite map_app. apply nodup_app_intro_sO; [exact NDb| exact ND|].
      intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
      rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
  Qed.

   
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

   
  Lemma perm_grant : forall (bl nb : list (N * (bptr * Z))) (old new I I' : list N),
    Permutation (map fst bl) old -> Permutation (new ++ I) (old ++ I') -> Permutation (map fst nb ++ I) I' ->
    Permutation (map fst (nb ++ bl)) new.
  Proof.
    intros bl nb old new I I' P0 P1 P2. rewrite map_app.
    assert (Q : Permutation (new ++ I) ((map fst nb ++ old) ++ I)).
    { etransitivity; [exact P1|]. etransitivity; [apply Permutation_app_head; symmetry; exact P2|].
      rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
    apply Permutation_app_inv_r in Q. etransitivity; [apply Permutation_app_head; exact P0| symmetry; exact Q].
  Qed.
   
  Lemma bmap_app_inS : forall nb NL bl LBL b k, lbl_rel nb NL -> In b (map fst nb) ->
    bmap (nb ++ bl) (NL ++ LBL) b = Some k -> In k NL.
  Proof.
    induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b k Hr Hb Hm; cbn in Hr, Hb; try contradiction.
    cbn [app bmap] in Hm. destruct (N.eqb_spec i b) as [->|NE].
    - injection Hm as <-. left. reflexivity.
    - right. eapply IH; [tauto| | exact Hm]. destruct Hb as [E|Hb]; [contradiction| exact Hb].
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
    split.
    { intros e0 g Hin Hp. destruct (in_set_nth_invS _ _ _ _ Hin) as [->|Hin']; [rewrite E' in Hp; discriminate Hp| exact (GZ e0 g Hin' Hp)]. }
    exact ER.
  Qed.

   
  Theorem P_isd_siteSU_proof : P_isd_siteSU_stmt librep hp srep_inf trep tfp hfp.
  Proof using rc librep hp srep_inf trep tfp hfp.
    unfold P_isd_siteSU_stmt, inflateSetDictionary_sitePSU_stmt.
    intros LR_ZSTRM LR_SLOT_INF LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ ZI_SD.
    intros F d st m c slot hnv z ist dp dc sp frame x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC DI FRM FRB SPA SPLE ROOM SLT NTH SDC DCB DCR DCL ANR X1E FC0.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & STK & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    assert (HPN : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
     
    destruct (LR_SLOT_INF _ _ _ _ _ _ _ _ LR SLT HPN (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & TREP & CLOSE & _).
    pose proof (LR_BLKS _ _ _ _ _ LR) as (PERM0 & LBR).
    pose proof (LR_ZTINV _ _ _ _ _ LR) as ZI.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *. unfold ISD_STACK_SU in ROOM.
    assert (SPR : 0 <= sp < 2^64) by (unfold SU_DS_FRAME in *; lia).
    assert (SPU : bv_unsigned (wz sp) = sp) by (unfold wz; apply unsigned_lit; exact SPR).
    assert (HP2 : RHEAP st ((ac_lb F ++ LA) ++ LBL) m) by (rewrite <- app_assoc; exact HP).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    pose proof (bytes_at_bound _ _ _ _ DCB) as DB. unfold to_bytes in DB. rewrite length_map in DB.
    assert (EDP : dp = A3 + 16).
    { unfold wz in SDC.
      replace (Z_to_bv 64 dp) with (Z_to_bv 64 (dp mod 2^64)) in SDC by (first [apply Z_to_bv_mod64 | symmetry; apply Z_to_bv_mod64]).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ SDC SD24 ltac:(apply Z.mod_pos_bound; lia) ltac:(clear - Z1 Z4 AH; lia)) as E.
      destruct (Z.eq_dec dp (2^64)) as [E2|N2].
      - subst dp. rewrite Z_mod_same_full in E. clear - E Z1. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    subst dp.
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)).
    { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    set (pv := nthN slot (pws c) 0) in *.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (HLEN : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
    assert (NTH3 : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTH).
    assert (INE : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} (d_h d)) by (rewrite <- NTH3; apply nth_In; lia).
     
    destruct (LR_ZSTRM _ _ _ _ _ _ _ LR SLT HPN ltac:(right; exists z, ist; reflexivity)) as (sp0 & SA & ST0 & INSA & SA16 & SAT).
    fold pv in SA16, SAT.
    assert (INSAL : In (sp0, SA, ST0) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INSA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INSAL) as (SB1 & SB2 & SB3 & SB4 & SB5). cbn in SB1, SB2, SB3, SB4, SB5.
    pose proof (proj2 (di_ids _ DI)) as ND3.
    pose proof (scr_facts_of st (ac_lb F) LA LBL [(A3 + 16, A3 + 32784)] m HP
                  ltac:(intros iv [<-|[]]; exists (p3, A3, 32784); split; [exact TL3| cbn; clear - Z1 Z4; lia])) as SF.
    set (nst := zlength dc) in *.
    assert (NR : 0 <= nst <= 32768) by (subst nst; zlen; lia).
     
    assert (DAP : forall a, A3 + 16 <= a < A3 + 16 + nst -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
    { intros a Ha. split.
      - intros Fs. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
        destruct (sf_blk _ _ _ SF (A3 + 16, A3 + 32784) (sp0, SA, ST0) (or_introl eq_refl) INSAL
                    (lib_arena_not_tail st (ac_lb F) LA LBL m (sp0, SA, ST0) HP INSA)) as [X|X];
          cbn [fst snd blk_addr blk_size] in X; clear - X Ha Fs SA16 SAT NR; lia.
      - intros (b0 & blk0 & Hb0 & Hblk0 & R0).
        assert (INb : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        destruct (sf_blk _ _ _ SF (A3 + 16, A3 + 32784) blk0 (or_introl eq_refl) INb
                    (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP (bmap_In _ _ _ _ Hblk0))) as [X|X];
          cbn [fst snd] in X; clear - X Ha R0 NR; lia. }
     
    unfold SU_INFLATESETDICTIONARY, wz.
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      eapply (ZI_SD d st (ac_lb F ++ LA) LBL HA m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (dp := A3 + 16) (dc := dc)
        (errv := Z_to_bv 64 (zt_errno (d_t d))) (z := z) (ist := ist).
      - unfold ZiStmt2DU.zi_hook_pre. fold (wz sp). rewrite SPU.
        split; [exact HP2|]. split; [exact LBR|]. split; [exact AEF|].
        split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
        split; [exact (proj1 (Frame.stk_split psegsUS m (ac_lo F) sp (ac_sp F) STK ltac:(unfold SU_DS_FRAME in *; lia)))|].
        split; [exact CE|]. split; [unfold ZiStmtDU.ZI_STACK_U; lia|].
        split; [unfold SU_DS_FRAME in *; lia|]. split; [exact AB47|].
        split; [exact SPA|].
        split; [reflexivity|]. split; [exact X1E|]. split; [exact FC0|].
        split; [exact (vw_sched32 _ WF)|]. split; [pose proof (vw_alloc_n _ WF); lia|].
        split; [unfold ZiStmt2DU.ZI2_TICKS; unfold ZI2_TICKS_SU in ANR; lia|]. split; [exact (vw_cfg _ WF)|].
        exact (di_ids _ DI).
      - exact CB.
      - exact SREP.
      - exact DCB.
      - exact DCR.
      - fold nst. lia.
      - exists (sp0, SA, ST0). split; [apply in_or_app; left; apply in_or_app; right; apply In_lib_arena; exact INSA|].
        unfold ZiStmtDU.ZSTRM_SIZE'. cbn. lia.
      - exists (p3, A3, 32784). split; [apply in_or_app; left; apply in_or_app; right; rewrite ELA; apply in_or_app; right; right; left; reflexivity|].
        cbn [blk_addr blk_size fst snd]. fold nst. lia.
      - fold nst. exact DAP. }
    cbv beta. intros [[ist' zr] d'] st' ms5 [PO5 LEAF5]. cbv beta iota in PO5.
     
    destruct (ZLeafS.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
     
    pose proof ZI as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
    destruct (ICAR _ _ _ INE eq_refl) as (CARs & CQs & CWs).
    pose proof (ZtKeepI.isetdict_head _ _ _ _ _ _ _ _ _ EZL5) as HD5.
    assert (DCL32 : ZIface.zlength dc < 2 ^ 32) by (zlen; lia).
    pose proof (InflateCarrier.car_setdict _ _ _ _ _ _ _ _ _ DCR DCL32 EZL5 CARs) as CS5.
    pose proof (ZtKeepQ.isetdict_carq _ _ _ _ _ _ _ _ _ EZL5 CQs) as CQ5.
    pose proof (ZtKeepQ.isetdict_carw _ _ _ _ _ _ _ _ _ EZL5 CWs) as WS5.
    clear EZL5 LEAF5.
    unfold ZiStmt2DUE.zi_hook_post_e in PO5.
    destruct PO5 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FRR5 & fc5 & m5 & nbl & NL & frl & LBL'
                     & -> & CB5 & FRM5 & RCR & ED' & AN5 & NBF & NBND & LNB & LRL' & LFR & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5
                     & AUX5 & PR5 & PP5).
    destruct PP5 as (-> & PERM5 & SREP5).
    cbn [fold_right] in ED', LRL', LFR. subst LBL'.
    remember (d_alloc_n d') as n5 eqn:EN5. subst d'.
    set (d5h := sd_alloc_n (sd_blocks d (nbl ++ d_blocks d)) n5) in *.
    rewrite SPU in ST5, PR5.
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
     
    set (XL := fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) in *.
    assert (XDOM : libdom LA LBL XL).
    { intros a [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists (sp0, SA, ST0). split; [exact INSA|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. cbn. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (NDLid : List.NoDup (map blk_id LBL)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as X. rewrite !map_app in X.
      apply nodup_app_r_R0 in X. apply nodup_app_r_R0 in X. exact X. }
    assert (NDL : List.NoDup LBL) by exact (NoDup_map_inv _ _ NDLid).
     
    assert (PRX : rpres (ac_lb F ++ LA ++ LBL) sp (fun a => XL a \/ A_closeXP.hook_XP a) m m5).
    { eapply rpres_weaken; [exact PR5| lia| intros b Hb; rewrite <- app_assoc; exact Hb|].
      intros a [X|[X|X]]; [left; left; exact X| left; right; exact X| right; exact X]. }
     
    assert (NHB : forall b a, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ A_closeXP.hook_XP a)
      by (intros b a Hb Hr; exact (A_closeXP.blk_not_hook st (ac_lb F) LA LBL m HP b a Hb Hr)).
    assert (NDINF : List.NoDup (inf_blks ist)).
    { assert (X : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PERM0| exact ND3]).
      exact (nodup_flat_map_in (fun e => obj_blks (h_p e)) (d_h d) _ X INE). }
    assert (FRESHB : forall b, In b (map fst nbl) -> ~ In b (map fst (d_blocks d))).
    { intros b Hb Hin. pose proof (NBF b Hb) as B. pose proof (proj1 (di_ids _ DI)) as FA. rewrite Forall_forall in FA.
      apply in_map_iff in Hin. destruct Hin as (x & <- & Hx). pose proof (FA x Hx) as X. lia. }
    assert (IDS5 : ids_ok (nbl ++ d_blocks d) n5) by (eapply ids_ok_grant_sO; [exact (di_ids _ DI)| lia| exact NBF| exact NBND]).
    assert (HP5' : RHEAP st' (ac_lb F ++ LA ++ NL ++ LBL) m5) by (rewrite app_assoc; exact HP5).
     
    assert (LR6 : librep m5 d5a (pws c) LA (NL ++ LBL)).
    { eapply (CLOSE m5 d5a (NL ++ LBL) (zr_strm zr) ist' (zt_sys (d_t d)) (zt_errno (d_t d)) [] nbl NL).
      - subst d5a d5h e1. cbn [sd_h sd_alloc_n sd_blocks d_h]. rewrite NTH. reflexivity.
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_t]. symmetry. apply zt_set_self.
      - subst d5a d5h. reflexivity.
      - intros x [].
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks brems]. reflexivity.
      - cbn [lrems]. reflexivity.
      - exact LNB.
      - exact ND3.
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks]. exact (proj2 IDS5).
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks d_h].
        apply (perm_grant (d_blocks d) nbl (slots_blks (d_h d)) _ (inf_blks ist) (inf_blks ist') PERM0); [| exact PERM5].
        pose proof (slots_blks_set_nthN (d_h d) slot e1 ltac:(lia)) as SBP. rewrite NTH in SBP. subst e1. cbn [h_p obj_blks] in SBP. exact SBP.
      - subst d5a d5h. apply (ztinv_set_infS _ slot _ z ist e1 (zr_strm zr) ist' ZI INE eq_refl);
          [subst e1; reflexivity| left; exact HD5| exact CS5| exact CQ5| exact WS5].
      - subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks]. exact SREP5.
      -  
        intros a [(b & Hb & Rb)|[((b & Hb & Rb) & NS)|HS]].
        + assert (HbL : In b LBL) by exact (lrems_sub _ _ _ _ LBR ND3 Hb).
          assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbA) as (R1 & R2 & R3 & R4 & R5).
          refine (proj1 (PRX a _ _ _)); [clear - R1 R3 R4 Rb AH; lia| right; right; exists b; split; [exact HbA| exact Rb]|].
          intros [[Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)]|HX].
          * unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs.
            assert (NE : b <> (sp0, SA, ST0)) by (intros ->; exact (LA_LBL_apart _ _ _ _ _ _ HP (In_lib_arena _ _ INSA) HbL)).
            apply (blk_apart_L _ _ _ _ _ a HP HbA INSAL NE Rb). cbn. lia.
          * assert (Hblk0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
            assert (NE : b <> blk0) by (intros ->; exact (lrems_notin _ _ _ _ _ LBR ND3 NDL Hb0 Hblk0 Hb)).
            exact (blk_apart_L _ _ _ _ _ a HP HbA Hblk0L NE Rb R0).
          * exact (NHB b a HbA Rb HX).
        + assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbA) as (R1 & R2 & R3 & R4 & R5).
          refine (proj1 (PRX a _ _ _)); [clear - R1 R3 R4 Rb AH; lia| right; right; exists b; split; [exact HbA| exact Rb]|].
          intros [[Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)]|HX].
          * unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. exact (NS Xs).
          * assert (Hblk0' : In blk0 LBL) by (eapply bmap_In; exact Hblk0).
            assert (Hblk0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hblk0').
            assert (NE : b <> blk0) by (intros ->; exact (LA_LBL_apart _ _ _ _ _ _ HP (In_lib_arena _ _ Hb) Hblk0')).
            exact (blk_apart_L _ _ _ _ _ a HP HbA Hblk0L NE Rb R0).
          * exact (NHB b a HbA Rb HX).
        + refine (proj1 (PRX a _ _ _)).
          * unfold PDSL_STATICS in HS. lia.
          * right; left. unfold PDSL_STATICS in HS. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
          * intros [Xa|HX].
            -- pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a Xa) as [_ XH]. unfold PDSL_STATICS in HS. lia.
            -- unfold A_closeXP.hook_XP, PAEF_BLOCK, PDSL_STATICS in HX, HS. lia.
      -  
        intros a b k Hb Hk Rk.
        subst d5a d5h. cbn [sd_h sd_alloc_n sd_blocks d_blocks] in Hk.
        destruct (in_dec N.eq_dec b (map fst nbl)) as [Hnew|Hold].
        +  
          pose proof (bmap_app_inS nbl NL (d_blocks d) LBL b k LNB Hnew Hk) as HkN.
          assert (HkA : In k (ac_lb F ++ LA ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HkN).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5' HkA) as (R1 & R2 & R3 & R4 & R5).
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5') as NDH. rewrite !map_app in NDH.
          split; [| split].
          * intros (b2 & Hb2 & Rb2).
            assert (Hb2L : In b2 LBL) by exact (lrems_sub _ _ _ _ LBR ND3 Hb2).
            assert (Hb2A : In b2 (ac_lb F ++ LA ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Hb2L).
            assert (NE : k <> b2).
            { intros <-. apply nodup_app_r_R0 in NDH. apply nodup_app_r_R0 in NDH.
              exact (nodup_app_both _ _ (blk_id k) NDH (in_map _ _ _ HkN) (in_map _ _ _ Hb2L)). }
            exact (blk_apart_L _ _ _ _ _ a HP5' HkA Hb2A NE Rk Rb2).
          * intros (b2 & Hb2 & Rb2).
            assert (Hb2LA : In b2 LA) by exact (In_lib_arena _ _ Hb2).
            assert (Hb2A : In b2 (ac_lb F ++ LA ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb2LA).
            assert (NE : k <> b2).
            { intros <-. apply nodup_app_r_R0 in NDH.
              exact (nodup_app_both _ _ (blk_id k) NDH (in_map _ _ _ Hb2LA) (in_or_app _ _ _ (or_introl (in_map blk_id _ _ HkN)))). }
            exact (blk_apart_L _ _ _ _ _ a HP5' HkA Hb2A NE Rk Rb2).
          * intros HS. unfold PDSL_STATICS in HS. lia.
        +  
          assert (Hb0 : In b (inf_blks ist)).
          { pose proof (Permutation_in _ (Permutation_sym PERM5) Hb) as X. apply in_app_or in X.
            destruct X as [X|X]; [contradiction| exact X]. }
          assert (Ek : bmap (d_blocks d) LBL b = Some k) by (rewrite <- (bmap_app_new nbl NL (d_blocks d) LBL b LNB Hold); exact Hk).
          assert (HkL : In k LBL) by (eapply bmap_In; exact Ek).
          assert (HkA : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HkL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HkA) as (R1 & R2 & R3 & R4 & R5).
          split; [| split].
          * intros (b2 & Hb2 & Rb2).
            assert (Hb2L : In b2 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact (lrems_sub _ _ _ _ LBR ND3 Hb2)).
            assert (NE : k <> b2) by (intros <-; exact (lrems_notin _ _ _ _ _ LBR ND3 NDL Hb0 Ek Hb2)).
            exact (blk_apart_L _ _ _ _ _ a HP HkA Hb2L NE Rk Rb2).
          * intros (b2 & Hb2 & Rb2).
            assert (Hb2L : In b2 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb2).
            assert (NE : k <> b2) by (intros <-; exact (LA_LBL_apart _ _ _ _ _ _ HP (In_lib_arena _ _ Hb2) HkL)).
            exact (blk_apart_L _ _ _ _ _ a HP HkA Hb2L NE Rk Rb2).
          * intros HS. unfold PDSL_STATICS in HS. lia. }
     
    assert (NXS : forall a, sp <= a -> ~ (XL a \/ A_closeXP.hook_XP a)).
    { intros a Ha [Xa|HX].
      - pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a Xa) as [XH _]. unfold SU_DS_FRAME in *. lia.
      - pose proof (A_closeXP.hook_X_img a HX) as HI. unfold SU_DS_FRAME in *. lia. }
    assert (STU : stk psegsUS m sp (ac_sp F))
      by exact (proj2 (Frame.stk_split psegsUS m (ac_lo F) sp (ac_sp F) STK ltac:(unfold SU_DS_FRAME in *; lia))).
    assert (ST6 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { assert (STU5 : stk psegsUS m5 sp (ac_sp F)).
      { eapply stk_rpres_up; [exact STU| exact PRX|]. intros a Ha. apply NXS; unfold SU_DS_FRAME in *; lia. }
      exact (Frame.stk_merge psegsUS m5 (ac_lo F) sp (ac_sp F) ST5 STU5 ltac:(unfold SU_DS_FRAME in *; lia)). }
    assert (V6 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PRX| exact V| left; unfold SU_V_OFF, SU_DS_FRAME in *; lia|].
      intros a Ha. apply NXS; unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (FRM6 : rw_cells psegsUS m5 sp frame).
    { eapply rpres_rw_cells; [exact PRX| exact FRM| left; lia|].
      intros a Ha. apply NXS; unfold SU_DS_FRAME in *; lia. }
    assert (DI5h : dinv d5h) by (subst d5h; apply dinv_hook_R0; [exact DI| exact IDS5| unfold ZiStmt2DU.ZI2_TICKS in AN5; unfold ZI2_TICKS_SU in ANR; lia]).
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
    assert (MC6 : MemInvSUc librep hp F d5a st' m5 c).
    { assert (PRL : rpres (ac_lb F ++ LA ++ LBL) sp (A_closeXP.lupXH (ac_lo F) (ac_sp F) XL) m m5).
      { eapply rpres_weaken; [exact PRX| lia| intros b Hb; exact Hb|]. intros a [X|X]; [left; right; exact X| right; exact X]. }
      eapply (A_closeXP.minvc_close_hookX librep hp F d d5a st st' m m5 XL c c LA LBL (NL ++ LBL) LBL sp);
        [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PRL | exact XDOM | exact MI5 | exact ST6 | exact SO5
        | exact HP5' | exact CB5 | exact AEF5 | exact ERR5 | exact AUX5 | exact LR6 | exact V6 | exact REL5a | exact WF5a
        | reflexivity | subst d5a d5h; reflexivity | subst d5a d5h; reflexivity | subst d5a d5h; reflexivity
        | subst d5a d5h; reflexivity | ].
       
      lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] | _ => idtac end.
      intros j g Hj E. subst d5a d5h. cbn [d_h d_steps sd_h sd_alloc_n sd_blocks] in E |- *.
      rewrite nthN_nth, set_nthN_set_nth in E.
      destruct (Nat.eq_dec (N.to_nat j) (N.to_nat slot)) as [EQ|NE].
      - rewrite EQ in E. rewrite nth_set_nth_same in E by (pose proof (vw_h_len _ WF); lia). subst e1. cbn in E. discriminate.
      - rewrite nth_set_nth_other in E by exact NE. rewrite <- nthN_nth in E. exact (G23 j g Hj E). }
    assert (PS6 : presSU F (winVSU F) m m5).
    { assert (PRC : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (fun a => XL a \/ A_closeXP.hook_XP a) m m5).
      { eapply rpres_weaken; [exact PRX| lia| intros b Hb; exact Hb| intros a X; exact X]. }
      pose proof (A_closeXP.presSU_callX F st LA LBL LBL XL m m5 HP AOK PRC XDOM) as PS0.
      intros a Ha HC. apply PS0; [exact Ha|]. unfold pclientSU in *. destruct HC as [[H1 _]|HC]; [left; split; [exact H1| intros []]| right; exact HC]. }
     
    exists u0, u1, u2, k1, k2, k3, k4, k5, k6, k7, u3, u4, u5, u6, FRR5, fc5, m5, nbl.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [subst d5h; reflexivity|].
    split; [subst d5h; cbn; unfold ZiStmt2DU.ZI2_TICKS, ZI2_TICKS_SU in *; lia|].
    split; [subst d5h; cbn; exact NBF|]. split; [exact NBND|].
    split; [exact MC6|]. split; [exact FRM6|]. split; [exact ERR5| exact PS6].
  Qed.
End IsdSiteSUProof.
