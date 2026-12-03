(*                     (        R3, R7,    ,    ,    ; the     's        assignment, claim                       ,       's
   names): the PROOF of the site                                        at the concrete representation LibRepP.librepP / hpP.
   ROUTE: the 11-15 arm 15 text D17b/DP/Sp/P_resetO2.v l.286-476 (r2_tailO after its walk to the call: the call through the
   contract ZI_RESET2, the model's carriers by P_zleaf.zliftD_leaf with ZtKeepU.ireset2_m_head, InflateCarrier.car_reset2,
   ZtKeepQ.ireset2_m_carq / ireset2_m_carw, the re-file of the slot over the shrunk table by A_shrinkP.lu_shrinkP, the D-state
   facts dinv_hook_R0 / mf_hook_R0, the close by A_closeXP.minvc_close_hookX, the frame by PA_supd.presP_supd), the same
   steps over the r2 vocabulary (Tr2/ArmStmtP, Tr2/LibRepP, Tr2/Sp). The site has no walk: it starts at the call and ends at
   the return, so the 11-15 steps for the arm's choices and its own frame cells (SH05, N5, SH25, WBR) are not needed.
   Section hypotheses = the 11-15 Section laws it uses, by name: srep_def_frame P_resetO2.v:96, srep_inf_frame :98,
   srep_def_map :100, srep_inf_map :102, trep_frame :104, trep_fp :106, ZI_RESET2 :118 (the zlib contract stays a premise,
             ). Local pure lemmas (          ) name their 11-15 source. Twin of inflateReset_siteP_r2_proof.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier InflateCarDef InflateCarReq.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_pieces.   (* zlength_nonneg' only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_zleaf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepU ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure ArmKitP LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_hnO PA_supd ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require A_shrinkP A_closeXP PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import inflateReset2_siteP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 D17b/DslSpec/ArmGrowP.v:38 (restated as         's deflateSetDictionary_siteO_r2_proof.v:84) *)
Lemma hstore_dinv_R2 : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

(** 11-15 P_resetO2.v:135 *)
Lemma hs_rel_same_R2 : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
(** 11-15 P_resetO2.v:144 *)
Lemma forall_blk_remove_R2 : forall (P : N * (bptr * Z) -> Prop) b (bl : list (N * (bptr * Z))), Forall P bl -> Forall P (blk_remove b bl).
Proof.
  intros P b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
  inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'| constructor; [exact Hx| apply IH; exact H']].
Qed.
(** 11-15 P_resetO2.v:149 *)
Lemma ids_ok_blk_remove_R2 : forall b (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (blk_remove b bl) n.
Proof.
  intros b bl n [FA ND]. split; [apply forall_blk_remove_R2; exact FA|]. rewrite <- brem_remove. apply NoDup_brem. exact ND.
Qed.
(** 11-15 P_resetO2.v:153 *)
Lemma ids_ok_fold_R2 : forall fr (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (fold_right blk_remove bl fr) n.
Proof. induction fr as [|b fr IH]; intros bl n H; cbn [fold_right]; [exact H| apply ids_ok_blk_remove_R2; apply IH; exact H]. Qed.
(** 11-15 P_resetO2.v:155 *)
Lemma dinv_hook_R2 : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
(** 11-15 P_resetO2.v:161 *)
Lemma mf_hook_R2 : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
(** 11-15 P_resetO2.v:164 *)
Lemma nodup_app_r_R2 : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. intros A l1. induction l1 as [|x l1 IH]; intros l2 H; cbn in H; [exact H|]. inversion H; subst. apply IH; assumption. Qed.
(** 11-15 P_resetO2.v:166 *)
Lemma nodup_map_inj_R2 : forall {A B} (f : A -> B) l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|w l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|w' l' NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - apply IH; assumption.
Qed.

Section IReset2SiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  (** the zlib contract (11-15 P_resetO2.v:118; RULING     discharges it) *)
  Hypothesis ZI_RESET2 : ZiStmt2DP.inflateReset2_stmtP srep_inf.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.

  (** 11-15 P_resetO2.v:174 *)
  Lemma librepPx_ext_R2 : forall m (d d' : DS) ps LA LBL HA,
    d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_t d' = d_t d ->
    LIBX m d ps LA LBL HA -> LIBX m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA EH EB ET H.
    exact (LibRepP.lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HA H EH ET EB).
  Qed.
  (** 11-15 P_resetO2.v:181 *)
  Lemma slot_fp_dom_R2 : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (Printf_pieces.zlength_nonneg' bs). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (Printf_pieces.zlength_nonneg' bs). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  Theorem inflateReset2_siteP_r2_proof : inflateReset2_siteP_r2_stmt LIB hpP.
  Proof.
    unfold inflateReset2_siteP_r2_stmt.
    intros F d4 st m4 c4 slot hnv z ist wb x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC4 DI4 PC4 AN4 SLT NTH WBR X1E FRM0.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    unfold wz.
    (* ---- open the invariant: the slot's stream (P_resetO2.v l.286-306) ---- *)
    pose proof MC4 as (LA4 & LBL4 & errv4 & V4' & REL4' & WF4 & BAND4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MEMI4 & ST4 & AUX4).
    pose proof LR4 as [HA4 LRX4].
    pose proof (LibRepP.lux_trep LRX4) as TR4. pose proof (LibRepP.lux_slot_rep LRX4) as SL4. pose proof (LibRepP.lux_lbl_rel LRX4) as LBR4.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    rewrite nthN_nth in NTH. rewrite nthN_nth.
    remember (nth (N.to_nat slot) (pws c4) 0) as pv eqn:PWSL4. symmetry in PWSL4.
    pose proof (SL4 (N.to_nat slot) SLT') as SR4. unfold slot_rep in SR4.
    rewrite NTH in SR4. rewrite PWSL4 in SR4. cbn [h_kind h_p kind_of] in SR4.
    destruct SR4 as (_ & PVP & ILA & SREP4). cbn [hpP] in PVP.
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsblkL : In sblk (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 INsblkL) as (SB1 & SB2' & SB3 & SB4 & SB5).
    pose proof (proj2 (di_ids _ DI4)) as ND4.
    assert (NDL : List.NoDup (map blk_id LBL4)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as X. rewrite !map_app in X.
      apply nodup_app_r_R2 in X. apply nodup_app_r_R2 in X. exact X. }
    assert (NTH4 : nth (N.to_nat slot) (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by exact NTH.
    (* the slot's n is a u64 (vm_wf; the 11-15 arm had it as its hypothesis HNR) *)
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF4) as VH. rewrite Forall_forall in VH.
      assert (INh : In (nth (N.to_nat slot) (d_h d4) h_empty) (d_h d4)) by (apply nth_In; rewrite (vw_h_len _ WF4); exact SLT').
      pose proof (VH _ INh) as [_ HN]. rewrite NTH4 in HN. exact HN. }
    (* ==== inflateReset2 (the hooked contract; P_resetO2.v l.307-324) ==== *)
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      eapply (ZI_RESET2 d4 st (ac_lb F ++ LA4) LBL4 HA4 m4) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (wb := wb) (errv := errv4) (z := z) (ist := ist).
      - unfold ZiStmt2DP.zi_hook_pre. rewrite !(unsigned_lit (ac_sp F)) by (clear -ALO CE AL AH AAB AB47; lia).
        split; [rewrite <- app_assoc; exact HP4|]. split; [exact LBR4|]. split; [exact AEF4|].
        split; [exact ERR4|]. split; [exact AUX4|]. split; [exact MEMI4|]. split; [exact ST4|].
        split; [exact CE|]. split; [unfold ZI_STACK_P; clear -ALO; lia|]. split; [clear -AAB; lia|]. split; [exact AB47|].
        split; [exact A16|]. split; [reflexivity|]. split; [exact X1E|]. split; [exact FRM0|].
        split; [pose proof (vw_sched32 _ WF4); lia|]. split; [pose proof (vw_alloc_n _ WF4); lia|].
        split; [unfold ZiStmt2DP.ZI2_TICKS; unfold ZI2_TICKS_R2_r2 in AN4; lia|]. split; [exact (vw_cfg _ WF4)|].
        exact (di_ids _ DI4).
      - exact SREP4.
      - rewrite EPV. change ZSTRM_SIZE' with 112. change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
        clear - SB4 SBSZ CE ALO AAB. lia.
      - exists sblk. split; [apply in_or_app; right; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)|].
        rewrite EPV. change ZSTRM_SIZE' with 112. change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ. lia.
      - exact WBR. }
    cbv beta. intros [[[ist' z'] rcv] d'] st' ms5 [PO5 LEAF5]. cbv beta iota in PO5 |- *.
    (* the call's result is the model's (P_zleaf.zliftD_leaf): the header id cleared or kept; the carriers kept (l.326-337) *)
    assert (HD5 : is_head ist' = is_head ist \/ is_head ist' = 0).
    { destruct (P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
      exact (ZtKeepU.ireset2_m_head _ _ _ _ _ _ _ _ _ _ EZL5). }
    assert (CS5 : InflateCarDef.CAR ist -> InflateCarDef.CAR ist').
    { destruct (P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
      exact (InflateCarrier.car_reset2 _ _ _ _ _ _ _ _ _ _ EZL5). }
    assert (QS5 : InflateCarReq.CARq ist -> InflateCarReq.CARq ist').
    { destruct (P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
      exact (ZtKeepQ.ireset2_m_carq _ _ _ _ _ _ _ _ _ _ EZL5). }
    assert (WS5 : InflateCarReq.CARw ist -> InflateCarReq.CARw ist').
    { destruct (P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
      exact (ZtKeepQ.ireset2_m_carw _ _ _ _ _ _ _ _ _ _ EZL5). }
    destruct PO5 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FRR5 & fc5 & m5 & errv5 & nb & NL & fr & LBL'
                     & -> & FRM5 & RCR & ED' & AN5 & NBF & NBND & LNB & LRL' & LFR & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & PR5 & PP5).
    destruct PP5 as (-> & EFR & PERM5 & SREP5).
    destruct NL as [|b0 NL]; [| destruct LNB]. cbn [app] in HP5, ED', SREP5.
    remember (d_alloc_n d') as n5 eqn:EN5. subst d'.
    set (bl5 := fold_right blk_remove (d_blocks d4) fr) in *.
    set (d5h := sd_alloc_n (sd_blocks d4 bl5) n5) in *.
    rewrite (unsigned_lit (ac_sp F)) in ST5, PR5 by lia.
    (* ---- the freed list: [] or the window (l.346-352) ---- *)
    assert (FRC2 : (fr = [] /\ LBL' = LBL4) \/ (exists bw blk, fr = [bw] /\ bmap (d_blocks d4) LBL4 bw = Some blk /\ LBL' = lb_remove (blk_id blk) LBL4)).
    { clear - LFR. destruct fr as [|bw [|bw' fr']]; [left; split; [reflexivity| exact LFR]| right; destruct LFR as (blk & B1 & B2); exists bw, blk; auto| exfalso; exact LFR]. }
    assert (BL5 : bl5 = brems fr (d_blocks d4)).
    { subst bl5. destruct FRC2 as [[-> _]|(bw & blk & -> & _ & _)]; cbn [fold_right brems]; [reflexivity| rewrite brem_remove; reflexivity]. }
    assert (LBL5 : LBL' = lrems fr (d_blocks d4) LBL4).
    { destruct FRC2 as [[-> ->]|(bw & blk & -> & B1 & ->)]; cbn [lrems]; [reflexivity|].
      symmetry. apply (A_shrinkP.lrem_lb_removeP bw (d_blocks d4) LBL4 blk LBR4 B1 NDL). }
    set (XL := X_strm_state (bmap (d_blocks d4) LBL4) pv ist) in *.
    assert (PR5o : rpres (ac_lb F ++ LA4 ++ LBL4) (ac_sp F) XL m4 m5).
    { destruct FRC2 as [[_ ->]|(bw & blk & -> & B1 & ->)].
      - eapply rpres_weaken; [exact PR5| lia| intros b Hb; rewrite <- app_assoc; exact Hb| intros a Xa; exact Xa].
      - pose proof (A_shrinkP.rpres_hook_oldP (ac_lb F ++ LA4) LBL4 (blk_id blk) _ _ _ _ PR5) as PO.
        eapply rpres_weaken; [exact PO| lia| intros b Hb; rewrite <- app_assoc; exact Hb|].
        intros a [Xa|(b & Hb & Eb & Rb)]; [exact Xa|]. right.
        assert (Hblk : In blk LBL4) by (eapply bmap_In; exact B1).
        pose proof (nodup_map_inj_R2 blk_id LBL4 b blk NDL Hb Hblk Eb) as ->.
        exists bw, blk. split; [| split; [exact B1| exact Rb]].
        eapply Permutation_in; [symmetry; exact PERM5| left; reflexivity]. }
    assert (XDOM : libdom LA4 LBL4 XL).
    { intros a [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in *. rewrite EPV in Xs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (PR5w : rpres (ac_lb F ++ LA4 ++ LBL4) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m4 m5).
    { eapply rpres_weaken; [exact PR5o| lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (XFP : forall a, fp_blks (bmap (d_blocks d4) LBL4) (inf_blks ist) a -> fp_blks (bmap (d_blocks d4) LBL4) (obj_blks (h_p (nth (N.to_nat slot) (d_h d4) h_empty))) a).
    { intros a Xa. rewrite NTH4. cbn [h_p obj_blks]. exact Xa. }
    assert (HLS : lib_payload (h_p (nth (N.to_nat slot) (d_h d4) h_empty)) = true) by (rewrite NTH4; reflexivity).
    assert (FSS : forall a, fp_strm pv a -> fp_strm (nth (N.to_nat slot) (pws c4) 0) a) by (intros a Xa; rewrite PWSL4; exact Xa).
    (* ---- what the call did not touch ---- *)
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d4) LA4 HA4 a
                      \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d4) LBL4) (nth j (pws c4) 0) (nth j (d_h d4) h_empty) a) ->
                 m5 (wa a) = m4 (wa a)).
    { intros a Ha.
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (NX : ~ XL a).
      { intros [Xs|Xa].
        - pose proof (LUX_APART_STRM m4 d4 (pws c4) LA4 LBL4 HA4 st (ac_lb F) (N.to_nat slot) a LRX4 HP4 ND4 SLT' HLS (FSS a Xs)) as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + apply NS. unfold PDSL_STATICS in *. lia.
          + exact (NT Ha).
          + apply (NJ j Hj NE); [| exact FPj].
            apply (lux_words_apart srep_def srep_inf trep tfp m4 d4 (pws c4) LA4 LBL4 HA4 LRX4 j (N.to_nat slot) Hj SLT' NE);
              [exact (slot_fp_some _ _ _ _ FPj)| rewrite NTH4; discriminate].
        - pose proof (XFP a Xa) as Fb.
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + destruct (LUX_APART_BLKS m4 d4 (pws c4) LA4 LBL4 HA4 st (ac_lb F) (N.to_nat slot) j0 a LRX4 HP4 ND4 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          + destruct (LUX_APART_BLKS m4 d4 (pws c4) LA4 LBL4 HA4 st (ac_lb F) (N.to_nat slot) j0 a LRX4 HP4 ND4 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
            exact (NT Ha).
          + destruct (LUX_APART_BLKS m4 d4 (pws c4) LA4 LBL4 HA4 st (ac_lb F) (N.to_nat slot) j a LRX4 HP4 ND4 SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
            exact (NJ FPj). }
      destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
      - apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA4 LBL4 m4 m5 HP4 XDOM CE ltac:(lia) PR5w); unfold PDSL_STATICS in Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (trep_fp _ _ _ _ _ TR4 Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA4 LBL4 m4 m5 HP4 XDOM CE ltac:(lia) PR5w); unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR5o; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
      - destruct (slot_fp_dom_R2 m4 d4 (pws c4) LA4 LBL4 HA4 j a LRX4 Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR5o; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
        + assert (Hb0L : In b0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR5o; [lia| right; right; exists b0; split; [exact Hb0L| lia]| exact NX]. }
    (* ---- re-file the slot over the shrunk table (n = hnv; l.410-440) ---- *)
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}) in *.
    set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
    assert (LRX5 : LIBX m5 d5a (pws c4) LA4 LBL' HA4).
    { assert (PERM' : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d4) h_empty))) (fr ++ obj_blks (h_p e1))).
      { rewrite NTH4. subst e1. cbn [h_p obj_blks]. exact PERM5. }
      assert (SR5 : slot_rep srep_def srep_inf m5 (bmap (brems fr (d_blocks d4)) (lrems fr (d_blocks d4) LBL4)) HA4 LA4 pv e1).
      { unfold slot_rep. subst e1. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|].
        split; [exists sblk; split; [exact INsblk| split; [exact EPV| exact SBSZ]]|].
        rewrite <- BL5, <- LBL5. exact SREP5. }
      assert (APN : lib_payload (h_p e1) = true -> forall a, fp_strm pv a -> tfp (d_t d4) LA4 HA4 a -> False).
      { intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m4 d4 (pws c4) LA4 LBL4 HA4 st (ac_lb F) (N.to_nat slot) a LRX4 HP4 ND4 SLT' _ _)) TF).
        + exact HLS.
        + rewrite PWSL4. exact FS. }
      assert (NW5 : h_p e1 <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d4) h_empty) <> None -> nth j (pws c4) 0 <> pv).
      { intros _. rewrite <- PWSL4. apply (lux_words_same srep_def srep_inf trep tfp m4 d4 (pws c4) LA4 LBL4 HA4 (N.to_nat slot) LRX4 SLT').
        rewrite NTH4. discriminate. }
      assert (ZOK1 : zt_slot_ok (d_t d4) e1).
      { eapply zt_slot_ok_inf_keep;
          [exact (lux_slot_ok srep_def srep_inf trep tfp m4 d4 (pws c4) LA4 LBL4 HA4 (N.to_nat slot) LRX4 SLT')
          | rewrite NTH4; reflexivity| subst e1; reflexivity| exact HD5| exact CS5| exact QS5| exact WS5]. }
      pose proof (A_shrinkP.lu_shrinkP srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame
                    m4 m5 d4 (pws c4) LA4 LBL4 HA4 (N.to_nat slot) e1 pv fr LRX4 SLT' ND4 PERM' AG SR5 APN NW5 ZOK1
                    ltac:(LibRepP.btn) ltac:(subst e1; exact I)) as LS.
      assert (LPS : length (pws c4) = 16%nat) by (exact (LibRepP.lux_ps16 LRX4)).
      rewrite (PA_model.set_nth_nth_error (pws c4) (N.to_nat slot) pv) in LS by (rewrite <- PWSL4; apply nth_error_nth'; rewrite LPS; exact SLT').
      rewrite LBL5. eapply librepPx_ext_R2; [| | | exact LS].
      - subst d5a d5h. cbn. rewrite set_nthN_set_nth. reflexivity.
      - subst d5a d5h. cbn. exact BL5.
      - reflexivity. }
    (* ---- the D-state after the call and after the re-file (l.441-451) ---- *)
    assert (DI5h : dinv d5h).
    { subst d5h. apply dinv_hook_R2; [exact DI4| | pose proof (vw_alloc_n _ WF4); unfold ZiStmt2DP.ZI2_TICKS in AN5; unfold ZI2_TICKS_R2_r2 in AN4; lia].
      subst bl5. apply ids_ok_fold_R2. eapply ids_ok_mono; [exact (di_ids _ DI4)| lia]. }
    assert (MF4h : mf 2 d4 d5h) by (subst d5h; apply mf_hook_R2; [lia| exact PC4| unfold ZiStmt2DP.ZI2_TICKS in AN5; lia]).
    assert (DI5a : dinv d5a) by (subst d5a e1; apply hstore_dinv_R2; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
    assert (WF5a : vm_wf d5a) by exact (di_wf _ DI5a).
    assert (REL5a : vm_rel hpP (ac_pay F) (ac_cfg F) d5a c4).
    { pose proof REL4' as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5a. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_R2; [exact HSR| rewrite (vw_h_len _ (di_wf _ DI5h)); exact SLT'| subst d5h; cbn; exact NTH4| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    (* ---- V and the constant band at m5 (l.452-467) ---- *)
    assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c4).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR5o| exact V4'| left; unfold P_V_OFF; lia|].
      intros a Ha Xa. destruct (xl_heap _ st (ac_lb F) LA4 LBL4 m4 HP4 XDOM a Xa) as [X1 X2].
      rewrite vcells_size in Ha. unfold VSIZE, P_V_OFF in Ha. clear -Ha X1 CE ALO. lia. }
    assert (BAND5 : PCONSTS_any F m5).
    { eapply pconsts_rpresO; [exact BAND4| exact PR5o| unfold P_BAND_OFF; lia| |];
        intros a Ha Xa; destruct (xl_heap _ st (ac_lb F) LA4 LBL4 m4 HP4 XDOM a Xa) as [X1 X2];
        try unfold P_BAND_OFF in Ha; try unfold P_PRIME_OFF in Ha; clear -Ha X1 CE ALO; lia. }
    (* ---- the invariant closed (l.468-475) and the frame (l.476) ---- *)
    assert (MC5a : MINVC F d5a st' m5 c4).
    { assert (PR5wX : rpres (ac_lb F ++ LA4 ++ LBL4) (ac_sp F) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XL) m4 m5).
      { eapply rpres_weaken; [exact PR5w| lia| intros b0 Hb0; exact Hb0| intros a X; left; exact X]. }
      eapply (A_closeXP.minvc_close_hookX LIB hpP F d4 d5a st st' m4 m5 XL c4 c4 LA4 LBL4 LBL' errv5);
        [ exact V4' | exact REL4' | exact WF4 | exact CH4 | exact SCR4 | exact HP4 | exact PAY4 | exact CFG4 | exact IB14 | exact IB24 | exact IB34
        | exact UP4 | exact UR4 | exact SO4 | exact AOK | exact PR5wX | exact XDOM | exact MI5 | exact ST5 | exact SO5 | rewrite app_assoc; exact HP5
        | exact AEF5 | exact ERR5 | exact AUX5 | exists HA4; exact LRX5 | exact V5 | exact REL5a | exact WF5a | reflexivity | | | | | exact BAND5 ];
        subst d5a d5h; reflexivity. }
    assert (PR45P : presP F (winVP F) m4 m5) by exact (presP_supd F st LA4 LBL4 _ m4 m5 HP4 AOK PR5w XDOM).
    (* ==== the site's POST ==== *)
    exists u0, u1, u2, p1, p2, p3, p4, p5, p6, p7, u3, u4, u5, u6, FRR5, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [exact DI5h|]. split; [exact MF4h|]. split; [exact MC5a|]. exact PR45P.
  Qed.
End IReset2SiteProof.
