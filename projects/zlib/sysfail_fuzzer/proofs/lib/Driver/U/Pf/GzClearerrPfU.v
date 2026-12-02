(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzqS GzqM GzqLeaf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP ZliftReplayZF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzRepsCFrame RMallocE RDriver_facts RF_freeE GzHandleSU GzClearerrSU
  GzCallConcU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocKit_B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzClearerrWalkU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma gzc_bad_implM : forall (g : gzst) (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms,
  GzqS.gz_valid g = false -> implM psegsUS (retD g d) st Q ms -> implM psegsUS (GzqLeaf.gzclearerr_z g d) st Q ms.
Proof.
  intros g d st Q ms GV H. unfold GzqLeaf.gzclearerr_z, GzqM.gzclearerr_hm. rewrite GV.
  apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 g d st Q ms)). exact H.
Qed.

 
Lemma gzc_nofree_implM : forall (g : gzst) (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms,
  GzqS.gz_valid g = true -> gz_msg_freed (GzqS.gz_clearerr_eof g) = None ->
  implM psegsUS (retD (gzc_after g) d) st Q ms -> implM psegsUS (GzqLeaf.gzclearerr_z g d) st Q ms.
Proof.
  intros g d st Q ms GV HF H. unfold GzqLeaf.gzclearerr_z, GzqM.gzclearerr_hm. rewrite GV.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF. rewrite ZIface.sbind_ret_l.
  apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (gzc_after g) d st Q ms)). exact H.
Qed.

 
Section LiftBindC.
  Context {St ptr T H : Type} (segs : list Segment).
  Lemma gzc_liftP_bind : forall {A B} (m : Monad.M St A) (f : A -> MD St ptr T H B) (d : dstate ptr T H) s Q ms,
    implM segs m s (fun a s' ms' => implM segs (f a d) s' Q ms') ms ->
    implM segs (bindD (liftP m) f d) s Q ms.
  Proof.
    intros A B m f d s Q ms H0. unfold bindD, liftP.
    refine (implM_bind segs _ _ s (fun p s' ms' => implM segs (f (fst p) (snd p)) s' Q ms') Q ms _ _).
    - refine (implM_bind segs _ _ s (fun a s' ms' => implM segs (f a d) s' Q ms') _ ms H0 _).
      intros a s' ms' Ha. apply implM_ret. apply evt_done. exact Ha.
    - intros p s' ms' Hp. exact Hp.
  Qed.
End LiftBindC.

 
Lemma gzc_free_run : forall garb g (d : DS) b, GzqS.gz_valid g = true -> gz_msg_freed (GzqS.gz_clearerr_eof g) = Some b ->
  GzqM.gzclearerr_hm (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet (gzc_after g, ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                              (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g d b GV HF. unfold GzqM.gzclearerr_hm. rewrite GV.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF. unfold ZIface.sbind.
  cbn [ZHooksS.hooksS ZHooksS.gh_free]. unfold ZHooksS.tramp_free. reflexivity.
Qed.

 
Definition gzc_dexit (d : DS) (b : N) : DS :=
  ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                      (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
    (sd_blocks d (ZHooksD.blk_remove b (d_blocks d))).

Lemma gzc_free_implM : forall (g : gzst) (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms b pid n,
  GzqS.gz_valid g = true -> gz_msg_freed (GzqS.gz_clearerr_eof g) = Some b ->
  ZHooksD.blk_lookup b (d_blocks d) = Some (pid, n) ->
  implM psegsUS (raw_free pid) st (fun _ s1 ms1 => evt psegsUS (Q (gzc_after g, gzc_dexit d b) s1) ms1) ms ->
  implM psegsUS (GzqLeaf.gzclearerr_z g d) st Q ms.
Proof.
  intros g d st Q ms b pid n GV HF Hlk HFREE. unfold GzqLeaf.gzclearerr_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzqM.gzclearerr_hm hk g) d (gzc_after g) _ st Q ms (gzc_free_run ZHooksD.G0 g d b GV HF))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsUS b [] _ _ d pid n st Q ms Hlk).
  apply ZcLift.implMD_assoc_l. apply gzc_liftP_bind.
  eapply implM_mono; [exact HFREE|]. intros [] s1 ms1 H1. cbv beta.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply implM_ret. exact H1.
Qed.

 
 
 
Lemma gzc_after_same : forall g, GzStateRebuildP.gz_same_blocks g (gzc_after g).
Proof.
  intros g. unfold GzStateRebuildP.gz_same_blocks, gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); cbn; repeat split; right; reflexivity.
Qed.

Lemma gzc_after_mode : forall g, gz_mode (gzc_after g) = gz_mode g.
Proof. intros g. unfold gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg. destruct (gz_mode g =? GZ_READ); reflexivity. Qed.

Lemma gzc_after_blks : forall g, gz_msg g = GzNoMsg -> gz_blks (gzc_after g) = gz_blks g.
Proof.
  intros g Em. unfold gz_blks, gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); cbn; rewrite ?Em; reflexivity.
Qed.

Lemma gzc_after_ranges : forall g, gz_ranges g -> gz_ranges (gzc_after g).
Proof.
  intros g H. unfold gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); unfold gz_ranges, GzStateS.gz_bytes_ok, GzStateS.gz_posbound in *;
    cbn [gz_set_msg gz_set_err gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk];
    unfold gz_u32, gz_s32, gz_s64 in *; try unfold ZIface.Z_OK; try unfold Z_OK;
    intuition (try exact I; try assumption; lia).
Qed.

Lemma gzrest_after : forall segs dr ir (m : mem) L p g pa ma ia oa,
  gzrest segs dr ir m L p g pa ma ia oa -> gzrest segs dr ir m L p (gzc_after g) pa 0 ia oa.
Proof.
  intros segs dr ir m L p g pa ma ia oa (H1 & H2 & H3 & H4 & H5).
  unfold gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ);
    (split; [exact H1|]; split; [exact H2|]; split; [unfold msg_ok; exact eq_refl|]; split; [exact H4| exact H5]).
Qed.

 
Lemma gzrep_after_nomsg : forall segs dr ir (m m' : mem) L p g pa ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GZ_DEFREP_HEAP_FRAME segs dr -> GZ_INFREP_HEAP_FRAME segs ir ->
  gzrep segs dr ir m L p g -> gz_msg g = GzNoMsg -> gzrest segs dr ir m L p g pa 0 ia oa ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono segs m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells segs m' p (gz_cells (gzc_after g) pa 0 ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gzrep segs dr ir m' L p (gzc_after g).
Proof.
  intros segs dr ir m m' L p g pa ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest
         L1 L2 L3 L4 Hmono Ha Hc.
  assert (Hrg : gz_ranges g /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)).
  { destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _ & Hr & _ & Hb & Hm & _). auto. }
  destruct Hrg as (Hr & Hb & Hm).
  apply (GzStateRebuildP.gzrep_rebuild segs dr ir m m' L p g (gzc_after g) pa 0 ia oa nx st jk hw ef rs fn ni no ao
           pad1 pad2 zr1 zr2 FDH FIH Hrep (gzc_after_same g) (gzrest_after segs dr ir m L p g pa 0 ia oa Hrest)
           (gzc_after_ranges g Hr)); [| rewrite gzc_after_mode; exact Hm| exact L1| exact L2| exact L3| exact L4
                                        | exact Hmono| exact Ha| exact Hc].
  unfold gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg. destruct (gz_mode g =? GZ_READ); exact Hb.
Qed.



Local Lemma gzc_sys_cells_munch : forall segs B W m m' s,
  TrampSysStmt.sys_cells segs B m s -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (TrampSysStmt.PLAN_TAB B) (TrampSysStmt.SYS_END B - TrampSysStmt.PLAN_TAB B) ->
  TrampSysStmt.sys_cells segs B m' s.
Proof.
  intros segs B W m m' s SC MU WM D.
  apply (SysCellsP.sys_cells_magree segs B _ m m' s (DrvAgree.magree_of_munch segs W m m' MU WM)); [| exact SC].
  intros a Ha. exact (Frame.disjoint_outside W (TrampSysStmt.PLAN_TAB B)
    (TrampSysStmt.SYS_END B - TrampSysStmt.PLAN_TAB B) a D ltac:(lia)).
Qed.

 


 
Local Lemma gzc_bptr_eqb_true : forall p q : bptr, bptr_eqb p q = true <-> p = q.
Proof.
  intros [a i] [b j]. unfold bptr_eqb. cbn [fst snd]. rewrite andb_true_iff, MallocKit_B.aptr_eqb_eq, Z.eqb_eq.
  split; [intros [-> ->]; reflexivity| intros E; injection E as -> ->; tauto].
Qed.

Local Lemma gzc_In_lb_remove_keep : forall pid l k, In k l -> blk_id k <> pid -> In k (lb_remove pid l).
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk Hn; [destruct Hk|].
  rewrite filter_cons. destruct Hk as [->|Hk].
  - destruct (decide _) as [Y|N]; [left; reflexivity|].
    exfalso. apply N. destruct (bptr_eqb (blk_id k) pid) eqn:E; [apply gzc_bptr_eqb_true in E; contradiction| exact I].
  - destruct (decide _); [right|]; apply IH; assumption.
Qed.

Local Lemma gzc_In_lb_remove_inv : forall pid l k, In k (lb_remove pid l) -> In k l /\ blk_id k <> pid.
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk; [destruct Hk|].
  rewrite filter_cons in Hk. destruct (decide _) as [Y|N].
  - destruct Hk as [<-|Hk].
    + split; [left; reflexivity|]. intros E. rewrite E in Y.
      assert (R : bptr_eqb pid pid = true) by (apply gzc_bptr_eqb_true; reflexivity). rewrite R in Y. exact Y.
    + destruct (IH Hk) as [H1 H2]. split; [right; exact H1| exact H2].
  - destruct (IH Hk) as [H1 H2]. split; [right; exact H1| exact H2].
Qed.

Local Lemma gzc_lb_remove_app_l : forall pid LB LBL, ~ In pid (map blk_id LB) ->
  lb_remove pid (LB ++ LBL) = LB ++ lb_remove pid LBL.
Proof.
  intros pid LB LBL. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [app map] in H |- *. rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros H'. apply H. right. exact H'.
  - exfalso. apply N. destruct (bptr_eqb (blk_id b) pid) eqn:Eb; [| exact I].
    apply gzc_bptr_eqb_true in Eb. apply H. left. exact Eb.
Qed.

Local Lemma gzc_lrem_lb_remove : forall b bl LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL b = Some k -> LibBlkMap.lrem b bl LBL = lb_remove (blk_id k) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] k Hr ND Hm; cbn in Hr, Hm; try contradiction; try discriminate.
  cbn [LibBlkMap.lrem]. destruct (i =? b)%N eqn:E.
  - injection Hm as <-. symmetry. exact (RDriver_facts.lb_remove_head blk LBL ND).
  - pose proof (LibBlkMap.bmap_In _ _ _ _ Hm) as Hk.
    cbn [map] in ND. pose proof ND as ND0. apply NoDup_cons_iff in ND0. destruct ND0 as [NI ND'].
    assert (NE : blk_id blk <> blk_id k) by (intros Ex; apply NI; rewrite Ex; apply in_map; exact Hk).
    unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
    + f_equal. apply IH; [tauto| exact ND'| exact Hm].
    + exfalso. apply N. destruct (bptr_eqb (blk_id blk) (blk_id k)) eqn:Eb; [apply gzc_bptr_eqb_true in Eb; contradiction| exact I].
Qed.

Local Lemma gzc_nodup_drop_mid : forall (x y a : N) (l1 l2 : list N),
  List.NoDup (x :: y :: l1 ++ a :: l2) -> In a (y :: l1 ++ l2) -> False.
Proof.
  intros x y a l1 l2 ND H. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
  change (y :: l1 ++ a :: l2) with ((y :: l1) ++ a :: l2) in ND. apply NoDup_remove_2 in ND. apply ND. exact H.
Qed.

Local Lemma gzc_nodup_drop_mid2 : forall (x y a : N) (l1 l2 : list N),
  List.NoDup (x :: y :: l1 ++ a :: l2) -> List.NoDup (x :: y :: l1 ++ l2).
Proof.
  intros x y a l1 l2 ND. change (x :: y :: l1 ++ a :: l2) with ((x :: y :: l1) ++ a :: l2) in ND.
  apply NoDup_remove_1 in ND. exact ND.
Qed.

 
Local Lemma gzc_blk_remove_incl : forall b (bl : list (N * (bptr * Z))) x, In x (ZHooksD.blk_remove b bl) -> In x bl.
Proof.
  intros b bl x. induction bl as [|[i pq] bl IH]; cbn; [tauto|].
  destruct (i =? b)%N; [intros H; right; exact H| intros [H|H]; [left; exact H| right; apply IH; exact H]].
Qed.

 
Local Lemma gzc_lookup_notin : forall b (bl : list (N * (bptr * Z))), ~ In b (map fst bl) -> ZHooksD.blk_lookup b bl = None.
Proof.
  intros b bl. induction bl as [|[i pq] bl IH]; cbn; intros NI; [reflexivity|].
  destruct (i =? b)%N eqn:E; [apply N.eqb_eq in E; subst i; exfalso; apply NI; left; reflexivity|].
  apply IH. intros H; apply NI; right; exact H.
Qed.

Local Lemma gzc_lookup_remove_self : forall b (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) ->
  ZHooksD.blk_lookup b (ZHooksD.blk_remove b bl) = None.
Proof.
  intros b bl. induction bl as [|[i pq] bl IH]; intros ND; [reflexivity|].
  cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  cbn [ZHooksD.blk_remove]. destruct (i =? b)%N eqn:E.
  - apply N.eqb_eq in E. subst i. exact (gzc_lookup_notin b bl NI).
  - cbn [ZHooksD.blk_lookup]. rewrite E. exact (IH ND).
Qed.

 
Lemma gzc_after_blks_msg : forall g b sm, gz_msg g = GzMsg b sm ->
  exists l1 l2, gz_blks g = gz_self g :: gz_path_blk g :: l1 ++ b :: l2
           /\ gz_blks (gzc_after g) = gz_self g :: gz_path_blk g :: l1 ++ l2.
Proof.
  intros g b sm Em.
  exists ((match gz_in g with Some (b0, _) => [b0] | None => [] end)
          ++ (match gz_out g with Some (b0, _) => [b0] | None => [] end)), (gz_strm_blks (gz_strm g)).
  unfold gz_blks. rewrite Em. unfold gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ);
    cbn [gz_set_msg gz_set_err gz_set_eof gz_set_past gz_self gz_path_blk gz_in gz_out gz_msg gz_strm];
    rewrite <- !app_assoc; split; reflexivity.
Qed.

Lemma gzc_msg_not_owned : forall g b sm, gz_msg g = GzMsg b sm -> NoDup (gz_blks g) -> ~ In b (gz_owned (gzc_after g)).
Proof.
  intros g b sm Em ND Ho. apply NoDup_ListNoDup in ND.
  destruct (gzc_after_blks_msg g b sm Em) as (l1 & l2 & E1 & E2).
  unfold gz_owned in Ho. rewrite E2 in Ho. rewrite E1 in ND. cbn [tl] in Ho.
  exact (gzc_nodup_drop_mid _ _ _ _ _ ND Ho).
Qed.

Lemma gzc_after_nodup : forall g b sm, gz_msg g = GzMsg b sm -> NoDup (gz_blks g) -> NoDup (gz_blks (gzc_after g)).
Proof.
  intros g b sm Em ND. apply NoDup_ListNoDup. apply NoDup_ListNoDup in ND.
  destruct (gzc_after_blks_msg g b sm Em) as (l1 & l2 & E1 & E2). rewrite E2. rewrite E1 in ND.
  exact (gzc_nodup_drop_mid2 _ _ _ _ _ ND).
Qed.

Lemma gzc_after_blks_sub : forall g b sm, gz_msg g = GzMsg b sm -> NoDup (gz_blks g) ->
  forall b0, In b0 (gz_blks (gzc_after g)) -> In b0 (gz_blks g) /\ b0 <> b.
Proof.
  intros g b sm Em ND b0 Hb0. apply NoDup_ListNoDup in ND.
  destruct (gzc_after_blks_msg g b sm Em) as (l1 & l2 & E1 & E2). rewrite E2 in Hb0. rewrite E1 in ND |- *.
  split.
  - destruct Hb0 as [E|[E|Hb0]]; [left; exact E| right; left; exact E|].
    right; right. apply in_app_or in Hb0. apply in_or_app. destruct Hb0 as [H|H]; [left; exact H| right; right; exact H].
  - intros E. subst b0. destruct Hb0 as [E|Hb0].
    + apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite E. right. apply in_or_app. right. left. reflexivity.
    + exact (gzc_nodup_drop_mid _ _ _ _ _ ND Hb0).
Qed.

 


 


 
 
Local Definition gzcu_state_wb (p a : Z) : bool := ((p <=? a) && (a <? p + 152)) || ((p + 160 <=? a) && (a <? p + 176)).

Local Lemma gzcu_state_wb_true : forall p a, gzcu_state_wb p a = true -> gz_state_w p a.
Proof.
  intros p a H. unfold gzcu_state_wb, gz_state_w in *.
  apply orb_true_iff in H as [H|H]; apply andb_true_iff in H as [H1 H2];
    apply Z.leb_le in H1; apply Z.ltb_lt in H2; [left|right]; lia.
Qed.

Local Lemma gzcu_state_wb_false : forall p a, gzcu_state_wb p a = false -> ~ gz_state_w p a.
Proof.
  intros p a H. unfold gzcu_state_wb, gz_state_w in *.
  apply orb_false_iff in H as [H1 H2].
  intros [W|W].
  - apply andb_false_iff in H1 as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - apply andb_false_iff in H2 as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
Qed.

 
Local Lemma gzcu_wa_bv : forall x : word, wa (bv_unsigned x) = x.
Proof.
  intros x. unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Local Lemma gzcu_rebuild_drop : forall (m m' : mem) L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao
    pad1 pad2 zr1 zr2,
  gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> GzStateRebuildP.gz_same_blocks g g' ->
  (forall b0, b0 = gz_self g \/ In b0 (gz_owned g') -> L' b0 = L b0) ->
  gzrest psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g' pa ma ia oa ->
  gz_ranges g' -> (gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
  (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells psegsUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' L' p g'.
Proof.
  intros m m' L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hsb HL Hrest
         Hrg Hbf Hmd L1 L2 L3 L4 Ha Hc.
  pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
  set (m1 := fun x : word => if gzcu_state_wb p (bv_unsigned x) then m' x else m x).
   
  assert (WR : forall x : word, p <= bv_unsigned x < p + 248 -> wview psegsUS m' x <> None).
  { intros x Hx. destruct Hc as [_ (W0 & W1 & W2)].
    cbn [gz_cells cells_size csize c4 c8] in W1, W2.
    specialize (W2 (bv_unsigned x - p) ltac:(lia)).
    replace (p + (bv_unsigned x - p)) with (bv_unsigned x) in W2 by lia.
    rewrite gzcu_wa_bv in W2. exact W2. }
  assert (WM : Frame.wmono psegsUS m m1).
  { intros x Hx. unfold wview in *. subst m1. cbv beta.
    destruct (gzcu_state_wb p (bv_unsigned x)) eqn:E; [|exact Hx].
    apply gzcu_state_wb_true in E. unfold gz_state_w in E.
    exact (WR x ltac:(lia)). }
  assert (AG1 : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a ->
                m1 (wa a) = m (wa a)).
  { intros a Hd Hn. subst m1. cbv beta.
    destruct (gzcu_state_wb p (bv_unsigned (wa a))) eqn:E; [exact (Ha a Hd Hn)| reflexivity]. }
   
  assert (EQ1 : forall a, p <= a < p + 248 -> m1 (wa a) = m' (wa a)).
  { intros a Hr. subst m1. cbv beta.
    destruct (gzcu_state_wb p (bv_unsigned (wa a))) eqn:E; [reflexivity|].
    rewrite Mem.wa_unsigned in E by lia. apply gzcu_state_wb_false in E.
    symmetry. exact (Ha a (or_introl Hr) E). }
  assert (Hc1 : rw_cells psegsUS m1 p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
  { apply (GzRepsCFrame.rw_cells_agree_pw m' m1 p _ Hc). intros a Hr.
    cbn [gz_cells cells_size csize c4 c8] in Hr. exact (EQ1 a ltac:(lia)). }
  pose proof (GzStateRebuildP.gzrep_rebuild_drop psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                m m1 L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame
                Hrep Hsb HL Hrest Hrg Hbf Hmd L1 L2 L3 L4 WM AG1 Hc1) as R1.
   
  assert (Hap : gz_apart L g' p).
  { destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap0).
    intros b k Hb Hk. exact (Hap0 b k (GzStateRebuildP.owned_same_blocks g g' Hsb b Hb) Hk). }
  apply (GzRepsCFrame.gzrepC_agree m1 m' L' L' p g' R1); [intros; reflexivity|].
  intros a [Hr|(b & k & Hb & Hns & Hk & Hr)].
  - symmetry. exact (EQ1 a Hr).
  - assert (Ho : In b (gz_owned g')).
    { change (gz_blks g') with (gz_self g' :: gz_owned g') in Hb. destruct Hb as [Hb|Hb]; [congruence| exact Hb]. }
    rewrite (HL b (or_intror Ho)) in Hk.
    assert (Hn : ~ gz_state_w p a) by (pose proof (Hap b k Ho Hk); unfold gz_state_w; lia).
    subst m1. cbv beta.
    destruct (gzcu_state_wb p (bv_unsigned (wa a))) eqn:E; [reflexivity|].
    exact (Ha a (or_intror (ex_intro _ b (ex_intro _ k (conj Ho (conj Hk Hr))))) Hn).
Qed.

 
Section GzcCases.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).
  Hypothesis HFREE : @RMallocE.rfree_stmt_e rc.
  Definition c_in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition c_tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrUS.d_fabsent <= a < SYS_END AddrUS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition c_xsys (tp : word) (a : Z) : Prop := c_tsys tp a \/ SchedRepSU.sched_fpSU a.
  Hypothesis HB : forall st LB m k, RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RMalloc_iface.RHEAP st LB m -> c_in_blks LB a -> ~ c_xsys (Z_to_bv 64 RMallocRep.RATP) a.
  Hypothesis HRT : forall st LB m m', RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ c_in_blks LB (bv_unsigned x) -> ~ c_tsys (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x) ->
       m' x = m x) -> RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, RMallocTree.rauxv_ok m B -> RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ c_in_blks LB (bv_unsigned x) /\ ~ c_tsys (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> RMallocTree.rauxv_ok m' B.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    USpPres.rpres LB sp X m m'.
  Hypothesis HSB : forall a, SchedRepSU.sched_fpSU a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, SchedRepSU.sched_fpSU a -> ~ c_tsys (Z_to_bv 64 RMallocRep.RATP) a.
  Hypothesis HSD : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.
  Hypothesis HSF : forall m m' (d : DS), SCHED m d -> wmono psegsUS m m' ->
    (forall x : word, SchedRepSU.sched_fpSU (bv_unsigned x) -> m' x = m x) -> SCHED m' d.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS GzRepsC.gz_defrepC.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS GzRepsC.gz_infrepC.

  

  Lemma c_heap_apart : forall st LB m p lo hi, RMalloc_iface.RHEAP st LB m -> (forall a, p <= a < p + 248 -> c_in_blks LB a) ->
    lo < hi -> (forall a, lo <= a < hi -> c_tsys (Z_to_bv 64 RMallocRep.RATP) a) -> p + 248 <= lo \/ hi <= p.
  Proof using HAX.
    intros st LB m p lo hi HR HS Hlh HT.
    destruct (Z_le_gt_dec (p + 248) lo) as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec hi p) as [H'|H']; [right; exact H'|].
    exfalso. apply (HAX st LB m (Z.max p lo) HR); [apply HS; lia| left; apply HT; lia].
  Qed.

  Theorem gzclearerr_stmtSU_proofH :
    @GzClearerrSU.gzclearerr_stmtSU rc RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel SCHED SchedRepSU.sched_fpSU
      RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtSU.prelro_cells0 LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof using HFREE HB HAX HRT HAT HTLS HRX HSB HSA HSD HSF FDH FIH.
    unfold GzClearerrSU.gzclearerr_stmtSU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g
           lo B Ha0 Hp Hrep Hheap Hpre.
    destruct Hp as [Hp Hp8].
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact Hp8).
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & _).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [CB0 CB1]. cbn [gz_cells cells_size csize c4 c8] in CB1.
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (HMR : -2^31 <= gz_mode g < 2^31 /\ -2^31 <= gz_err g < 2^31) by (unfold gz_ranges, gz_s32 in HRG; tauto).
    destruct HMR as [HMR Her].
    destruct (GzqS.gz_valid g) eqn:GV.
    -  
      assert (Hmode : gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE).
      { pose proof GV as GV0. unfold GzqS.gz_valid in GV0. apply orb_prop in GV0.
        destruct GV0 as [E|E]; apply Z.eqb_eq in E; [left| right]; exact E. }
      pose proof Hheap as Hheap0. destruct Hheap0 as (_ & HIN & _).
       
      assert (HSELF : forall a, p <= a < p + 248 -> c_in_blks (LB ++ LBL) a).
      { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
        destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
        rewrite HL1 in HL2. injection HL2 as <-.
        exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
      assert (HOWN : forall a, gz_blks_fp (LibBlkMap.bmap (DState.d_blocks d) LBL) (gz_owned g) a -> c_in_blks (LB ++ LBL) a).
      { intros a (b & k & Hb & Hk & Hr).
        assert (Hb' : In b (gz_blks g)) by (unfold gz_owned in Hb; unfold gz_blks in *; cbn [tl app] in Hb |- *; right; exact Hb).
        destruct (HIN b Hb') as (k1 & HL1 & HI1). rewrite Hk in HL1. injection HL1 as <-.
        exists k. split; [apply in_or_app; right; exact HI1| exact Hr]. }
      assert (HBLK : forall a, c_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
      { intros a (k & Hk & Hr). destruct (HB _ _ _ k HR0 Hk) as (B0 & B1 & B2). lia. }
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      assert (PA : 0 <= p /\ p + 248 <= ATOP).
      { destruct (HBLK p (HSELF p ltac:(lia))). destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(lia))). lia. }
      assert (PSY : p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p).
      { apply (c_heap_apart st (LB ++ LBL) m p _ _ HR0 HSELF); [unfold PLAN_TAB, SYS_END; lia|].
        intros a Ha. left. exact Ha. }
      assert (PER : p + 248 <= errno_addr (Z_to_bv 64 RMallocRep.RATP) \/ errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 <= p).
      { apply (c_heap_apart st (LB ++ LBL) m p _ _ HR0 HSELF); [lia|]. intros a Ha. right. exact Ha. }
      assert (LOSP : lo + 8208 <= bv_unsigned sp)
        by (clear - HLOD; try unfold GzClearerrSU.GZCLEARERR_STACK_SU in HLOD; lia).
      destruct (gz_msg_freed (GzqS.gz_clearerr_eof g)) as [b|] eqn:HF.
      +  
        try unfold GzClearerrSU.GZCLEARERR_STACK_SU in HSEP1. try unfold GzClearerrSU.GZCLEARERR_STACK_SU in HSEP2.
        assert (E1 : gz_msg (GzqS.gz_clearerr_eof g) = gz_msg g /\ gz_err (GzqS.gz_clearerr_eof g) = gz_err g)
          by (unfold GzqS.gz_clearerr_eof; destruct (gz_mode g =? GZ_READ); split; reflexivity).
        assert (HMsg : exists sm, gz_msg g = GzMsg b sm).
        { pose proof HF as HF0. unfold gz_msg_freed in HF0. destruct E1 as [E1a E1b]. rewrite E1a, E1b in HF0. revert HF0.
          destruct (gz_msg g) eqn:Em0; intros HF0; try discriminate HF0.
          destruct (gz_err g =? Z_MEM_ERROR); [discriminate HF0|]. injection HF0 as E. subst. eexists; reflexivity. }
        destruct HMsg as (sm & Em).
        pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & Hmsg & _).
        unfold msg_ok in Hmsg. rewrite Em in Hmsg. destruct Hmsg as (Hnm & (k & Hk & HkA & HkN) & Hmc).
        pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 Hk) as Hlk.
        apply (gzc_free_implM g d st _ _ b (blk_id k) (blk_size k) GV HF Hlk).
        assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
        assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
        assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16)
          by (rewrite unsigned_lit by (clear - LO0 LOSP SPHI; lia); clear; lia).
        pose proof Hheap as Hheap1. destruct Hheap1 as (HNDB & _ & HINJ).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as HkL.
        assert (HkR : RMalloc_iface.rblock_range (blk_addr k) (blk_size k))
          by (apply (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR0); apply in_or_app; right; exact HkL).
        unfold RMalloc_iface.rblock_range in HkR.
        assert (PSP : p + 248 <= bv_unsigned sp - 16) by (clear - PA HATL LOSP; lia).
        destruct k as [[pid A] n]. cbn [blk_id blk_addr blk_size fst snd] in *. subst A.
        assert (Hma : 0 < ma < 2^64) by (clear - HkR AH; lia).
         
        refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        eapply (gzc_entry_to_free ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _
                  Ha0' Hp L7 ltac:(lia) Hmode Hma Hnm Her Hc HMI HSTK LO0 ltac:(clear - LOSP; lia) SPHI HSP16 PSP).
        intros a2' a3' m2 MU WM MI ST FR HC1.
         
        assert (AGR2 : forall x : word, bv_unsigned x < ATOP -> ~ c_in_blks (LB ++ LBL) (bv_unsigned x) ->
                       ~ c_tsys (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x) -> m2 x = m x).
        { intros x Hx Hb Hn. apply MU. cbn [outside].
          split; [clear - Hx HATL LOSP; lia|].
          split; [intro; apply Hb, HSELF; lia|]. split; [intro; apply Hb, HSELF; lia| exact I]. }
        assert (ERR2 : rw_cells psegsUS m2 (errno_addr (Z_to_bv 64 RMallocRep.RATP))
                         [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
        { apply (rw_cells_magree psegsUS _ m m2 _ _ (magree_of_munch psegsUS _ m m2 MU WM) HERR).
          intros a Ha. cbn [cells_size csize] in Ha. cbv beta. cbn [outside].
          split; [clear - Ha HSEP1 LOSP; lia|]. split; [clear - Ha PER; lia|]. split; [clear - Ha PER; lia| exact I]. }
        assert (SC2 : sys_cells psegsUS AddrUS.d_fabsent m2 (DslZlibS.zt_sys (DState.d_t d))).
        { apply (gzc_sys_cells_munch psegsUS AddrUS.d_fabsent _ m m2 _ HSYS MU WM). cbn [disjoint_from].
          split; [clear - HSEP2 LOSP; lia|]. split; [clear - PSY; lia|]. split; [clear - PSY; lia| exact I]. }
         
        eapply implM_mono.
        { apply (HFREE (Z_to_bv 64 (AddrUS.f_gzclearerr + 88)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp
                   (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 ma) (Z_to_bv 64 ma) a2' a3' a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 st (LB ++ LBL) pid ma n lo B
                   (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))).
          - eapply HRT; [exact HR0| exact WM|]. intros x Hx Hb Hn. exact (AGR2 x Hx Hb Hn).
          - apply in_or_app. right. exact HkL.
          - eapply HAT; [exact HAUX| exact HR0| exact WM|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR2 x Hx Hb Hn)|].
            apply MU. cbn [outside].
            split; [clear - Hx HSPB; lia|]. split; [clear - Hx HSPB PSP; lia|]. split; [clear - Hx HSPB PSP; lia| exact I].
          - rewrite USP. lia.
          - rewrite USP. exact ST.
          - exact HATL.
          - rewrite USP. unfold RMalloc_iface.RFREE_STACK. lia.
          - exact ERR2.
          - exact MI.
          - reflexivity.
          - reflexivity. }
        intros [] s1' ms1 [HPOST HBRK'].
        destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                           & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
        subst ms1. rewrite USP in ST3.
        assert (AG : magree psegsUS (RMalloc_iface.rclient_addr (lb_remove pid (LB ++ LBL)) (bv_unsigned sp - 16)) m2 m3)
          by (rewrite <- USP; exact PRES).
         
        assert (Hbo : In b (gz_owned g)) by exact (in_owned_msg g b sm Em).
        assert (Hbb : In b (gz_blks g)) by (unfold gz_owned in Hbo; unfold gz_blks in *; cbn [tl app] in Hbo |- *; right; exact Hbo).
        assert (Hbs : b <> gz_self g).
        { intros E. unfold gz_owned in Hbo. revert HNDB Hbo. unfold gz_blks. cbn [app tl]. intros ND Hb'.
          apply NoDup_ListNoDup in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite <- E. exact Hb'. }
        destruct HS as (k0 & HL1 & HA1 & HN1).
        destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
        rewrite HL1 in HL2. injection HL2 as <-.
        assert (Hid : blk_id k0 <> pid).
        { intros E. apply Hbs. apply (HINJ b (gz_self g) (pid, ma, n) k0 Hbb ltac:(cbn [gz_blks app]; left; reflexivity) Hk HL1).
          cbn [blk_id fst]. symmetry. exact E. }
        assert (Hk0 : In k0 (lb_remove pid (LB ++ LBL)))
          by (apply gzc_In_lb_remove_keep; [apply in_or_app; right; exact HI2| exact Hid]).
        assert (Hc3 : rw_cells psegsUS m3 p (gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                                              pad1 pad2 zr1 zr2)).
        { eapply rw_cells_magree; [exact AG| exact HC1|]. intros a Ha. cbn [gz_cells cells_size csize c4 c8] in Ha.
          right. right. exists k0. split; [exact Hk0| clear - Ha HA1 HN1; lia]. }
        assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
        { eapply rw_cells_magree; [exact AG| exact FR|]. cbn [cells_size csize Nat.add]. intros a Ha. left. clear - Ha; lia. }
        match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
          replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
         
        eapply (gzc_from_free sp gp (Z_to_bv 64 RMallocRep.RATP) u0 u1 u2 s1 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m3 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                  pad1 pad2 zr1 zr2 ra s0 lo _ Hp ltac:(lia) Hmode Hc3 MI3 ST3 FR3 LO0 ltac:(clear - LOSP; lia) SPHI HSP16 PSP).
        intros m' MUt WMt MIt STt HCt.
        unfold GzClearerrSU.gzclearerr_postSU.
        exists u0, u1, u2, (Z_to_bv 64 p), ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, m',
               (LibBlkMap.lrem b (DState.d_blocks d) LBL).
        split; [reflexivity|].
        unfold gzc_dexit.
        destruct (ZliftSKitP.zexit_fields
                    (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                       (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                    (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) as (D1 & D2 & D3 & D4 & D5 & D6 & _).
        assert (EBL : DState.d_blocks (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
                      = ZHooksD.blk_remove b (DState.d_blocks d)) by reflexivity.
        rewrite EBL in D4. rewrite D4.
        split.
        {  
          unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
          pose proof NDI0 as NDI. rewrite map_app in NDI.
          assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI).
          assert (NIB : ~ In pid (map blk_id LB)).
          { intros Hin. assert (Hpl : In pid (map blk_id LBL))
              by (change pid with (blk_id (pid, ma, n)); apply in_map; exact HkL).
            clear - NDI Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI, Hin.
            apply NoDup_cons_iff in NDI. destruct NDI as [NI ND'].
            destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
          assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove pid (LB ++ LBL)).
          { rewrite (gzc_lrem_lb_remove b _ LBL (pid, ma, n) HL0 NDL Hk). cbn [blk_id fst].
            symmetry. exact (gzc_lb_remove_app_l pid LB LBL NIB). }
          assert (AGt : forall x : word, bv_unsigned x < ATOP -> ~ c_in_blks (lb_remove pid (LB ++ LBL)) (bv_unsigned x) ->
                        m' x = m3 x).
          { intros x Hx Hb. apply MUt. cbn [outside].
            split; [intro Hw; apply Hb; exists k0; split; [exact Hk0| clear - Hw HA1 HN1; lia]|].
            split; [intro Hw; apply Hb; exists k0; split; [exact Hk0| clear - Hw HA1 HN1; lia]| exact I]. }
          refine (conj _ (conj (conj HFRM (HBRK' HBRK)) (conj _ _))).
          - split; [exact MIt|]. split; [exact STt|].
            split.
            { eapply HAT; [exact AUX3| exact RH3| exact WMt|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGt x Hx Hb)|].
              apply MUt. cbn [outside]. split; [clear - Hx HSPB PSP; lia|]. split; [clear - Hx HSPB PSP; lia| exact I]. }
            split. { rewrite ELB. eapply HRT; [exact RH3| exact WMt|]. intros x Hx Hb _. exact (AGt x Hx Hb). }
            split. { exact (LibBlkMap.lbl_rel_rem b _ LBL HL0). }
            split.
            { 

              apply (USpPres.rpres_trans _ _ _ m m2 m'); [| apply (USpPres.rpres_trans _ _ _ m2 m3 m')].
              - eapply HRX; [exact HATL| intros k' Hk'; destruct (HB _ _ _ k' HR0 Hk') as (_ & _ & HK); exact HK| exact WM|].
                intros x Hlo Hn. apply MU. cbn [outside].
                split; [clear - Hlo LOSP; lia|].
                split; [intro Hw; apply Hn; left; left; clear - Hw; lia|].
                split; [intro Hw; apply Hn; left; left; clear - Hw; lia| exact I].
              - unfold USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
                destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; clear - Hc1; lia| right; left; exact Hc1|].
                right. right. exists kb. split; [|exact Hr]. apply gzc_In_lb_remove_keep; [exact Hkb|].
                intros E. apply Hx. left. right. exists b, (pid, ma, n). split; [exact Hbb|]. split; [exact Hbs|].
                split; [exact Hk|].
                assert (Ek : kb = (pid, ma, n))
                  by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb (pid, ma, n) NDI0 Hkb
                               ltac:(apply in_or_app; right; exact HkL)); exact E).
                subst kb. cbn [blk_addr blk_size fst snd] in Hr |- *. exact Hr.
              - eapply HRX; [exact HATL| intros k' Hk'; destruct (HB _ _ _ k' HR0 Hk') as (_ & _ & HK); exact HK| exact WMt|].
                intros x Hlo Hn. apply MUt. cbn [outside].
                split; [intro Hw; apply Hn; left; left; clear - Hw; lia|
                        split; [intro Hw; apply Hn; left; left; clear - Hw; lia| exact I]]. }
            split.
            {  
              rewrite D1. cbn [ZHooksS.gs_sys ZHooksS.gs_with].
              assert (SC3 : sys_cells psegsUS AddrUS.d_fabsent m3 (DslZlibS.zt_sys (DState.d_t d))).
              { eapply SysCellsP.sys_cells_magree; [exact AG| | exact SC2]. intros a Ha. right. left.
                split; [clear - Ha; unfold PLAN_TAB, SYS_END in Ha; lia|].
                unfold RMalloc_iface.ralloc_static.
                try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
                try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
                clear - Ha; unfold PLAN_TAB, SYS_END in Ha; lia. }
              eapply SysCellsP.sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUt WMt)| | exact SC3].
              intros a Ha. cbn [outside]. split; [clear - Ha PSY; lia| split; [clear - Ha PSY; lia| exact I]]. }
            split.
            {  
              rewrite D2. cbn [ZHooksS.gs_errno ZHooksS.gs_with].
              apply (rw_cells_magree psegsUS _ m3 m' _ _ (magree_of_munch psegsUS _ m3 m' MUt WMt) ERR3).
              intros a Ha. cbn [cells_size csize] in Ha. cbv beta. cbn [outside].
              split; [clear - Ha PER; lia|]. split; [clear - Ha PER; lia| exact I]. }
            split.
            {  
              assert (SCH1 : SCHED m2 d).
              { eapply SchedRepSU.sched_repSU_magree; [apply (magree_of_munch _ _ _ _ MU WM)| | exact HSCH].
                intros a Ha. destruct (HSB a Ha) as [Hs0 Hs1]. cbn [outside].
                split; [clear - Hs1 HATL LOSP; lia|].
                split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]|].
                split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]| exact I]. }
              assert (SCH3 : SCHED m3 d).
              { eapply SchedRepSU.sched_repSU_magree; [exact AG| | exact SCH1]. intros a Ha. right. left.
                unfold SchedRepSU.sched_fpSU in Ha. try unfold DUSImg.PAEF_BLOCK in Ha. try unfold DUSImg.PAEF_EXT in Ha.
                split; [clear - Ha; lia|]. unfold RMalloc_iface.ralloc_static.
                try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
                try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
                clear - Ha; lia. }
              assert (SCHt : SCHED m' d).
              { eapply SchedRepSU.sched_repSU_magree; [apply (magree_of_munch _ _ _ _ MUt WMt)| | exact SCH3].
                intros a Ha. cbn [outside].
                split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]|].
                split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]| exact I]. }
              eapply HSD; [exact SCHt| rewrite D5; reflexivity| rewrite D3; reflexivity| rewrite D6; reflexivity]. }
             
            intros k' Hk'.
            pose proof (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b _ LBL _ HL0 Hk)) Hk') as Hk''.
            destruct Hk'' as [E|Hk'']; [right| left; exact Hk''].
            subst k'. cbn [blk_addr blk_size fst snd]. intros a Ha. unfold gzfp. right.
            exists b, (pid, ma, n). split; [exact Hbb|]. split; [exact Hbs|]. split; [exact Hk|].
            cbn [blk_addr blk_size fst snd]. exact Ha.
          - rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact HND.
          - unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. split.
            + rewrite D3. rewrite Forall_forall in *. intros x Hx. apply HID1. exact (gzc_blk_remove_incl b _ x Hx).
            + rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact HID2. }
        split.
        {  
          pose proof Hrep as Hrep1.
          destruct Hrep1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                             & _ & _ & _ & _ & _ & _ & _ & _ & Hbf & Hmd & Hap).
          assert (HNO : ~ In b (gz_owned (gzc_after g))) by exact (gzc_msg_not_owned g b sm Em HNDB).
          apply (gzcu_rebuild_drop m m' (LibBlkMap.bmap (DState.d_blocks d) LBL)
                   (LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL))
                   p g (gzc_after g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep (gzc_after_same g)).
          - intros b0 Hb0. apply LibBlkMap.bmap_rem; [exact HND| | exact HL0].
            destruct Hb0 as [->|Hb0]; [intros E; apply Hbs; symmetry; exact E| intros E; subst b0; exact (HNO Hb0)].
          - exact (gzrest_after psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m _ p g pa ma ia oa Hrest).
          - exact (gzc_after_ranges g HRG).
          - unfold gzc_after, GzqS.gz_clearerr_eof, gz_set_errmsg. destruct (gz_mode g =? GZ_READ); exact Hbf.
          - rewrite gzc_after_mode. exact Hmd.
          - exact L1.
          - exact L2.
          - exact L3.
          - exact L4.
          - intros a Ha Hw.
            assert (HIB : c_in_blks (lb_remove pid (LB ++ LBL)) a).
            { destruct Ha as [Ha|(b' & kb & Hb' & Hkb & Hr)].
              - exists k0. split; [exact Hk0| clear - Ha HA1 HN1; lia].
              - exists kb. split; [| exact Hr].
                assert (Hb'o : In b' (gz_owned g))
                  by exact (GzStateRebuildP.owned_same_blocks g (gzc_after g) (gzc_after_same g) b' Hb').
                assert (Hb'g : In b' (gz_blks g))
                  by (unfold gz_owned in Hb'o; unfold gz_blks in *; cbn [tl app] in Hb'o |- *; right; exact Hb'o).
                destruct (HIN b' Hb'g) as (k2 & Hk2 & Hk2L). rewrite Hkb in Hk2. injection Hk2 as <-.
                apply gzc_In_lb_remove_keep; [apply in_or_app; right; exact Hk2L|].
                intros E. apply HNO. replace b with b'; [exact Hb'|].
                apply (HINJ b' b kb (pid, ma, n) Hb'g Hbb Hkb Hk). cbn [blk_id fst]. exact E. }
            destruct HIB as (kc & Hkc & Hrc).
            destruct (gzc_In_lb_remove_inv _ _ _ Hkc) as [Hkc' _].
            destruct (HBLK a (ex_intro _ kc (conj Hkc' Hrc))) as [A0 A1].
            assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
            pose proof (HAX st (LB ++ LBL) m a HR0 (ex_intro _ kc (conj Hkc' Hrc))) as NX. unfold c_xsys, c_tsys in NX.
            unfold gz_state_w in Hw.
            transitivity (m3 (wa a)).
            { apply MUt. rewrite EW. cbn [outside].
              split; [intro H; apply Hw; left; clear - H; lia| split; [intro H; apply Hw; left; clear - H; lia| exact I]]. }
            transitivity (m2 (wa a)).
            { apply (proj1 (AG a ltac:(clear - A0 A1 AH; lia) ltac:(right; right; exists kc; split; [exact Hkc| exact Hrc]))). }
            { apply MU. rewrite EW. cbn [outside].
              split; [clear - A1 HATL LOSP; lia|].
              split; [intro H; apply Hw; left; clear - H; lia| split; [intro H; apply Hw; left; clear - H; lia| exact I]]. }
          - exact HCt. }
        split.
        {  
          pose proof (gzc_after_blks_sub g b sm Em HNDB) as BS.
          unfold gz_in_heap. split; [| split].
          - exact (gzc_after_nodup g b sm Em HNDB).
          - intros b0 Hb0. destruct (BS b0 Hb0) as [Hg Hne].
            destruct (HIN b0 Hg) as (k3 & Hk3 & _). exists k3.
            assert (EL : LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL) b0
                         = Some k3) by (rewrite LibBlkMap.bmap_rem; [exact Hk3| exact HND| exact Hne| exact HL0]).
            split; [exact EL| exact (LibBlkMap.bmap_In _ _ _ _ EL)].
          - intros b1 b2 k1' k2' Hb1 Hb2 Hk1' Hk2' E.
            destruct (BS b1 Hb1) as [Hg1 Hne1]. destruct (BS b2 Hb2) as [Hg2 Hne2].
            rewrite (LibBlkMap.bmap_rem b _ LBL b1 HND Hne1 HL0) in Hk1'.
            rewrite (LibBlkMap.bmap_rem b _ LBL b2 HND Hne2 HL0) in Hk2'.
            exact (HINJ b1 b2 k1' k2' Hg1 Hg2 Hk1' Hk2' E). }
        

        pose proof (gzc_after_blks_sub g b sm Em HNDB) as BS4.
        pose proof Hrep as Hrep2.
        destruct Hrep2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                           & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap2).
        split.
        { unfold GzCallP.gz_lkeep. intros x e k4 L1x L2x Hkx. rewrite D4 in L2x.
          assert (Hne : x <> b) by (intros ->; rewrite (gzc_lookup_remove_self b _ HND) in L2x; discriminate L2x).
          rewrite <- (LibBlkMap.bmap_rem b _ LBL x HND Hne HL0) in Hkx. exact (LibBlkMap.bmap_In _ _ _ _ Hkx). }
        split.
        { intros a Ha Hw.
          assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha PA AH; lia).
          transitivity (m3 (wa a)).
          { apply MUt. rewrite EW. cbn [outside].
            split; [intro H; apply Hw; left; exact H| split; [intro H; apply Hw; right; exact H| exact I]]. }
          transitivity (m2 (wa a)).
          { apply (proj1 (AG a ltac:(clear - Ha PA AH; lia)
                            ltac:(right; right; exists k0; split; [exact Hk0| clear - Ha HA1 HN1; lia]))). }
          { apply MU. rewrite EW. cbn [outside].
            split; [clear - Ha PA HATL LOSP; lia|].
            split; [intro H; apply Hw; left; exact H| split; [intro H; apply Hw; right; exact H| exact I]]. } }
        split.
        { intros b0 k4 a Hb0 Hb0' Hkb0 Ha.
          destruct (BS4 b0 Hb0') as [Hb0g Hne].
          destruct (HIN b0 Hb0g) as (k1 & Hk1 & HkL1). rewrite Hkb0 in Hk1. injection Hk1 as <-.
          pose proof (Hap2 b0 k4 Hb0 Hkb0) as APk.
          destruct (HB _ _ _ k4 HR0 ltac:(apply in_or_app; right; exact HkL1)) as (B0 & B1 & B2).
          assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha B0 B1 B2 AH; lia).
          assert (Hid4 : blk_id k4 <> pid).
          { intros E. apply Hne. apply (HINJ b0 b k4 (pid, ma, n) Hb0g Hbb Hkb0 Hk). cbn [blk_id fst]. exact E. }
          transitivity (m3 (wa a)).
          { apply MUt. rewrite EW. cbn [outside]. split; [clear - Ha APk; lia| split; [clear - Ha APk; lia| exact I]]. }
          transitivity (m2 (wa a)).
          { apply (proj1 (AG a ltac:(clear - Ha B0 B1 B2 AH; lia)
                            ltac:(right; right; exists k4; split;
                                  [apply gzc_In_lb_remove_keep; [apply in_or_app; right; exact HkL1| exact Hid4]| exact Ha]))). }
          { apply MU. rewrite EW. cbn [outside].
            split; [clear - Ha B2 HATL LOSP; lia|]. split; [clear - Ha APk; lia| split; [clear - Ha APk; lia| exact I]]. } }
        intros b0 Hb0 Hb0'. destruct (BS4 b0 Hb0') as [_ Hne].
        exact (LibBlkMap.bmap_rem b _ LBL b0 HND Hne HL0).
      +  
        apply gzc_nofree_implM; [exact GV| exact HF|]. apply implM_ret.
        assert (Em : gz_msg g = GzNoMsg).
        { destruct Hrest as (_ & _ & Hmsg & _). unfold msg_ok in Hmsg. unfold gz_msg_freed in HF.
          assert (E1 : gz_msg (GzqS.gz_clearerr_eof g) = gz_msg g /\ gz_err (GzqS.gz_clearerr_eof g) = gz_err g)
            by (unfold GzqS.gz_clearerr_eof; destruct (gz_mode g =? GZ_READ); split; reflexivity).
          destruct E1 as [E1 E2]. rewrite E1, E2 in HF. revert Hmsg HF.
          destruct (gz_msg g) eqn:Em0; intros Hmsg HF; try reflexivity.
          destruct Hmsg as (HE & _). destruct (gz_err g =? Z_MEM_ERROR) eqn:EE; [| discriminate].
          exfalso. apply HE. apply Z.eqb_eq in EE. rewrite EE. reflexivity. }
        assert (Hma : ma = 0) by (destruct Hrest as (_ & _ & Hmsg & _); unfold msg_ok in Hmsg; rewrite Em in Hmsg; exact Hmsg).
        subst ma.
        eapply (gzc_nofree_machine ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
                  Ha0' Hp L7 ltac:(lia) Hmode (or_introl eq_refl) ltac:(lia) Her Hc HMI).
        intros a1' a2' a3' m' MU' WM' MI' HC'.
        unfold GzClearerrSU.gzclearerr_postSU.
        exists t0, t1, t2, a0, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, m', LBL.
        split; [reflexivity|].
         
        assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ c_in_blks (LB ++ LBL) (bv_unsigned x) ->
                      ~ c_tsys (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x) -> m' x = m x).
        { intros x Hx Hb Hn. apply MU'. cbn [outside].
          split; [intro; apply Hb, HSELF; lia|]. split; [intro; apply Hb, HSELF; lia| exact I]. }
        split.
        { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
          split; [| split; [exact (conj HFRM HBRK)| split; [exact HND| exact HIDS]]].
          split; [exact MI'|].
          split.
          { apply (stk_transport_disjoint psegsUS _ m m' lo (bv_unsigned sp) HSTK MU' WM'). cbn [disjoint_from].
            split; [right; lia|]. split; [right; lia| exact I]. }
          split.
          { eapply HAT; [exact HAUX| exact HR0| exact WM'|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR x Hx Hb Hn)|].
            apply MU'. cbn [outside]. split; [lia|]. split; [lia| exact I]. }
          split. { eapply HRT; [exact HR0| exact WM'|]. intros x Hx Hb Hn. exact (AGR x Hx Hb Hn). }
          split. { exact HL0. }
          split.
          { eapply HRX; [exact HATL| intros k Hk; destruct (HB _ _ _ k HR0 Hk) as (_ & _ & HK); exact HK| exact WM'|].
            intros x Hlo Hn. apply MU'. cbn [outside].
            split; [intro; apply Hn; left; unfold gzfp; left; lia|].
            split; [intro; apply Hn; left; unfold gzfp; left; lia| exact I]. }
          split.
          { apply (gzc_sys_cells_munch psegsUS AddrUS.d_fabsent _ m m' _ HSYS MU' WM'). cbn [disjoint_from].
            split; [lia|]. split; [lia| exact I]. }
          split.
          { apply (rw_cells_magree psegsUS _ m m' _ _ (magree_of_munch psegsUS _ m m' MU' WM') HERR).
            intros a Ha. cbn [cells_size csize] in Ha. cbv beta. cbn [outside]. split; [lia|]. split; [lia| exact I]. }
          split.
          { eapply HSF; [exact HSCH| exact WM'|]. intros x Hx. destruct (HSB _ Hx) as [Hx0 Hx1].
            apply AGR; [lia| | exact (HSA _ Hx)]. intro Hb. apply (HAX _ _ _ _ HR0 Hb). right. exact Hx. }
          intros k Hk. left. exact Hk. }
        split.
        { apply (gzrep_after_nomsg psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' _ p g pa ia oa nx st0 jk hw ef rs fn ni
                   no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest L1 L2 L3 L4 WM'); [| exact HC'].
          intros a Ha Hw.
          assert (HIB : c_in_blks (LB ++ LBL) a) by (destruct Ha as [Ha|Ha]; [apply HSELF; exact Ha| exact (HOWN a Ha)]).
          destruct (HBLK a HIB) as [Ha0b Ha1b].
          assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha0b Ha1b AH; lia).
          apply MU'. rewrite EW. cbn [outside]. unfold gz_state_w in Hw.
          split; [intro; apply Hw; left; lia|]. split; [intro; apply Hw; right; lia| exact I]. }
        split.
        { unfold gz_in_heap in *. rewrite (gzc_after_blks g Em). exact Hheap. }
         
        pose proof Hrep as Hrep2.
        destruct Hrep2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                           & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap2).
        split; [unfold GzCallP.gz_lkeep; intros x e k4 _ _ Hkx; exact (LibBlkMap.bmap_In _ _ _ _ Hkx)|].
        split.
        { intros a Ha Hw. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha PA AH; lia).
          apply MU'. rewrite EW. cbn [outside].
          split; [intro H; apply Hw; left; exact H| split; [intro H; apply Hw; right; exact H| exact I]]. }
        split.
        { intros b0 k4 a Hb0 _ Hkb0 Ha.
          pose proof (Hap2 b0 k4 Hb0 Hkb0) as APk.
          assert (Hb0g : In b0 (gz_blks g))
            by (unfold gz_owned in Hb0; unfold gz_blks in *; cbn [tl app] in Hb0 |- *; right; exact Hb0).
          destruct (HIN b0 Hb0g) as (k1 & Hk1 & HkL1). rewrite Hkb0 in Hk1. injection Hk1 as <-.
          destruct (HB _ _ _ k4 HR0 ltac:(apply in_or_app; right; exact HkL1)) as (B0 & B1 & B2).
          assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha B0 B1 B2 AH; lia).
          apply MU'. rewrite EW. cbn [outside]. split; [clear - Ha APk; lia| split; [clear - Ha APk; lia| exact I]]. }
        intros b0 _ _. reflexivity.
    -  
      apply gzc_bad_implM; [exact GV|]. apply implM_ret.
      assert (HnR : gz_mode g <> GZ_READ) by (intros E; unfold GzqS.gz_valid in GV; rewrite E in GV; discriminate).
      assert (HnW : gz_mode g <> GZ_WRITE).
      { intros E. unfold GzqS.gz_valid in GV. rewrite E in GV. unfold GZ_WRITE, GZ_READ in GV. discriminate. }
      eapply (gzc_bad_machine ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
                Ha0' Hp L7 ltac:(lia) HnR HnW HMR Hc).
      intros a1' a2'.
      unfold GzClearerrSU.gzclearerr_postSU.
      exists t0, t1, t2, a0, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, m, LBL.
      split; [reflexivity|].
      split; [| split; [exact Hrep| split; [exact Hheap|]]].
      2: { split; [unfold GzCallP.gz_lkeep; intros x e k4 _ _ Hkx; exact (LibBlkMap.bmap_In _ _ _ _ Hkx)|].
           split; [intros a _ _; reflexivity|].
           split; [intros b0 k4 a _ _ _ _; reflexivity| intros b0 _ _; reflexivity]. }
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| split; [exact HND| exact HIDS]]].
      split; [exact HMI|]. split; [exact HSTK|]. split; [exact HAUX|]. split; [exact HR0|]. split; [exact HL0|].
      split; [apply USpPres.rpres_refl|]. split; [exact HSYS|]. split; [exact HERR|]. split; [exact HSCH|].
      intros k Hk. left. exact Hk.
  Qed.
End GzcCases.

 
 
 
Section GzcClosedU.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.

  Local Lemma u_HAX : forall st LB m a, RMalloc_iface.RHEAP st LB m -> c_in_blks LB a -> ~ c_xsys (Z_to_bv 64 RMallocRep.RATP) a.
  Proof using Type.
    intros st LB m a HR HI HX. apply (GzCallConcU.gzc_heap_apart_xsysU st LB m a HR HI).
    unfold GzCallP.gz_xsys. unfold c_xsys, c_tsys in HX. tauto.
  Qed.

  Local Lemma u_HTLS : errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 <= @ATOP rc.
  Proof using Type.
    pose proof (@GzCallConcU.gzc_tsys_belowU rc (errno_addr (Z_to_bv 64 RMallocRep.RATP) + 3)) as H.
    unfold GzCallP.gz_tsys in H. lia.
  Qed.

  Theorem gzclearerr_stmtSU_proof :
    @GzClearerrSU.gzclearerr_stmtSU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof using Type.
    exact (@gzclearerr_stmtSU_proofH rc RF_freeE.rfree_spec_e GzCallConcU.gzc_rheap_belowU u_HAX
             GzCallConcU.gzc_rheap_tsysU GzCallConcU.gzc_rauxv_tsysU u_HTLS GzCallConcU.gzc_rpres_xU
             GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_sched_apart_tsysU GzCallConcU.gzc_sched_dstateU
             GzCallConcU.gzc_sched_frameU GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame).
  Qed.
End GzcClosedU.
