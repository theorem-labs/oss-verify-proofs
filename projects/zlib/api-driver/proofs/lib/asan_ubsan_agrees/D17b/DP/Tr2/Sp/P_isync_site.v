(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_isync_site.v, the proof of the R3 site
                                       (         's statement         ) at the concrete representation librepP / hpP (    item 2,
       's word       ,                               ). Route: w2 D17b/DP/Sp/P_syncO.v l.433-757 (the slot opened from LibRepP,
   the hooked call through ZiStmt2DP.inflateSync_stmtP, the LibRepP re-file); r2 makes no inflateSyncPoint call, so the re-file
   runs right after inflateSync returns. Section hypotheses = the 11-15 Section's (P_syncO.v l.92-126) that this part uses.
   Helper lemmas copied under     with their 11-15 proofs: P_infpushO.v l.1052-1199 (arm 20's file, no r2 twin),
   A_stageO.rw_cells_C8_lit_eq (A_stageO.v l.77). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier InflateCarrier14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_minv PA_hnO PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_zleaf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RDriver_facts ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require A_closeXP P_infO_lib A_shrinkP PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import inflateSync_site_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(** A_stageO.v l.77 (     A_stageO has no r2 build) *)
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  (* r2: through       's Tr2/Sp/P_infO_lib.rw_cells_C8_eqO (the 11-15 byte-level proof names a BvBase lemma 7706b902 renamed) *)
  intros m A x y H1 H2 Rx Ry. pose proof (P_infO_lib.rw_cells_C8_eqO m A _ _ H1 H2) as E.
  apply (f_equal (@bv_unsigned 64)) in E. rewrite !unsigned_lit in E by lia. exact E.
Qed.

Section ISyncSiteP.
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
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.
  (** the 11-15 interims (P_syncO.v l.117-124): the cursor laws and the total_in read of a library inflate stream *)
  Hypothesis SREP_INF_CUR : forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
  Hypothesis SREP_INF_TIN_P : forall m L HA pv z st, srep_inf m L HA pv z st ->
      rw_cells psegs m (pv + AddrP.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))] /\ 0 <= zs_total_in z < 2^64.
  (** the zlib contract (    b: a premise until its discharge lands) *)
  Hypothesis ZSYNC : inflateSync_stmtP srep_inf.

  (* ----     copies: w2                         l.1090-1106, 1110-1119, 1158-1166, 1178-1199 (arm 20; no r2 twin), verbatim ---- *)
  Lemma forall_blk_remove_R0 : forall (P : N * (bptr * Z) -> Prop) b (bl : list (N * (bptr * Z))), Forall P bl -> Forall P (blk_remove b bl).
  Proof.
    intros P b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
    inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'| constructor; [exact Hx| apply IH; exact H']].
  Qed.
  Lemma ids_ok_blk_remove_R0 : forall b (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (blk_remove b bl) n.
  Proof.
    intros b bl n [FA ND]. split; [apply forall_blk_remove_R0; exact FA|]. rewrite <- brem_remove. apply NoDup_brem. exact ND.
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
  Lemma hs_rel_same_sO : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
    hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
    h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
    hs_rel hp (set_nth i hs e') cs.
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
    - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
  Qed.
  Lemma librepPx_ext_sO : forall m (d d' : DS) ps LA LBL HA,
    d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_t d' = d_t d ->
    LIBX m d ps LA LBL HA -> LIBX m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA EH EB ET H.
    exact (LibRepP.lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HA H EH ET EB).
  Qed.
  Lemma slot_fp_dom_sO : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (zlength_nonneg' bs). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (zlength_nonneg' bs). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  (** THE SITE at librepP / hpP *)
  Theorem inflateSync_site_proofP : inflateSync_site_r2_stmt LIB hpP.
  Proof.
    unfold inflateSync_site_r2_stmt.
    intros F d st m c slot hnv z ist inp inb x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC3 DI3 SLT NTH SIm DICTB3 IBY ILEN CNI4 CAI4 ANR X1E FRM2.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof LR3 as [HA3 LRX3].
    (* ---- V's record is well formed (as P_arm_note.anote_siteL); the slot's handle count is then a 64-bit cell ---- *)
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact INB)) as (BR1 & BR2 & BR3 & BR4 & BR5).
    assert (WFC : vmc_wf c).
    { clear - REL3 WF3 CH3 HP3 V3 BR1 BR2 BR3 BR4 BR5 IB13 IB23 IB33 INB.
      eapply (vm_rel_wf hpP (ac_pay F) (ac_cfg F) d c REL3 WF3); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH3| exact HP3| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V3)). }
    (* ---- the scratch layer: sc_in's block; the statics cell says inp is its payload ---- *)
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1 & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI8' _].
    assert (IN1L' : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L') as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    pose proof (bytes_at_bound _ _ _ _ DICTB3) as DB. unfold to_bytes in DB. rewrite length_map in DB.
    assert (EINP : inp = A1 + 16).
    { unfold wz in SIm.
      replace (Z_to_bv 64 inp) with (Z_to_bv 64 (inp mod 2^64)) in SIm by (first [apply Z_to_bv_mod64' | symmetry; apply Z_to_bv_mod64']).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ SIm SI8' ltac:(apply Z.mod_pos_bound; lia) ltac:(clear - Z1 Z4 AH; lia)) as E.
      destruct (Z.eq_dec inp (2^64)) as [E2|N2].
      - subst inp. rewrite Z_mod_same_full in E. clear - E Z1. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    subst inp.
    assert (TL1 : In (p1', A1, 8208) (scr_tail LA3)).
    { unfold scr_tail. rewrite ELA3, length_app. cbn [length]. replace (length LA0' + 4 - 3)%nat with (length LA0' + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0' + 1 - length LA0')%nat with 1%nat by lia. cbn. tauto. }
    (* ---- the slot's stream representation ---- *)
    pose proof (LibRepP.lux_statics LRX3) as STC3. pose proof (LibRepP.lux_trep LRX3) as TR3. pose proof (LibRepP.lux_slot_rep LRX3) as SL3. pose proof (LibRepP.lux_lbl_rel LRX3) as LBR3.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    rewrite nthN_nth in NTH.
    assert (NTH3 : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by exact NTH.
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL3 : nth (N.to_nat slot) (pws c) 0 = pv) by (subst pv; rewrite nthN_nth; reflexivity).
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      pose proof (hs_rel_nth hpP _ _ (N.to_nat slot) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF3); exact SLT')) as HR.
      rewrite NTH3 in HR. destruct (nth (N.to_nat slot) (mv_h c) (0, 0, 0)) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (_ & _ & _ & HNE).
      pose proof (wf_h _ WFC) as FH. rewrite Forall_forall in FH.
      assert (IN : In (k, p, n) (mv_h c)) by (rewrite <- EC; apply nth_In; rewrite (wf_h_len _ WFC); unfold NHANDLES; clear - SLT'; lia).
      specialize (FH _ IN). clear - FH HNE. cbn in FH. unfold zi31, zu64 in FH. subst n. tauto. }
    pose proof (SL3 (N.to_nat slot) SLT') as SR3. unfold slot_rep in SR3.
    rewrite NTH3, PWSL3 in SR3. cbn [h_kind h_p kind_of] in SR3.
    destruct SR3 as (_ & PVP & ILA & SREP3).
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsblkL : In sblk (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INsblkL) as (SB1' & SB2' & SB3' & SB4' & SB5').
    pose proof (proj2 (di_ids _ DI3)) as ND3.
    change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (PV8 : pv mod 8 = 0) by (rewrite EPV; clear - SB2'; Z.div_mod_to_equations; lia).
    pose proof (scr_facts_of st (ac_lb F) LA3 LBL3 [(A1 + 16, A1 + 8208)] m HP3
                  ltac:(intros iv [<-|[]]; exists (p1', A1, 8208); split; [exact TL1| cbn; clear - Z1 Z4; lia])) as SF.
    set (nst := zlength inb) in *.
    assert (NR : 0 <= nst <= 8192) by (subst nst; pose proof (zlength_nonneg' inb); zlen; lia).
    assert (N0 : 0 <= nst) by lia.
    assert (INAP : forall a, A1 + 16 <= a < A1 + 16 + nst -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL3) (inf_blks ist) a).
    { intros a Ha. split.
      - intros Fs. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) sblk (or_introl eq_refl) INsblkL (lib_arena_not_tail st (ac_lb F) LA3 LBL3 m sblk HP3 (LibRepP.pay_arena_sub _ _ INsblk))) as [X|X];
          cbn [fst snd] in X; clear - X Ha Fs EPV SBSZ NR; lia.
      - intros (b0 & blk0 & Hb0 & Hblk0 & R0).
        assert (INb : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) blk0 (or_introl eq_refl) INb (lbl_not_tail st (ac_lb F) LA3 LBL3 m blk0 HP3 (bmap_In _ _ _ _ Hblk0))) as [X|X];
          cbn [fst snd] in X; clear - X Ha R0 NR; lia. }
    destruct (SREP_INF_CUR _ _ _ _ _ _ SREP3) as (ni & ai & no & ao & CNI & CAI & CNO & CAO).
    (* the slot's three carriers (LibRepP revision 8) *)
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA3 LBL3 HA3 (N.to_nat slot) LRX3 SLT') as ZOK0.
    pose proof (zt_slot_ok_car _ _ z ist ZOK0 ltac:(rewrite NTH3; reflexivity)) as CARs.
    pose proof (zt_slot_ok_carq _ _ z ist ZOK0 ltac:(rewrite NTH3; reflexivity)) as CQs.
    pose proof (zt_slot_ok_carw _ _ z ist ZOK0 ltac:(rewrite NTH3; reflexivity)) as CWs.
    (* ==== inflateSync (ZiStmt2DP.inflateSync_stmtP: HOOKED, over zliftD), at sp = SPF ==== *)
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      eapply (ZSYNC d st (ac_lb F ++ LA3) LBL3 HA3 m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (errv := errv3) (z := z) (ist := ist)
        (inb := inb) (inp := A1 + 16) (no := bv_unsigned no) (ao := bv_unsigned ao).
      - unfold zi_hook_pre. rewrite !(unsigned_lit (ac_sp F)) by (clear -ALO CE AL AH AAB AB47; lia).
        split; [rewrite <- app_assoc; exact HP3|]. split; [exact LBR3|]. split; [exact AEF3|].
        split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MEMI3|]. split; [exact ST3|].
        split; [exact CE|]. split; [unfold ZI_STACK_P; clear -ALO; lia|]. split; [clear -AAB; lia|]. split; [exact AB47|].
        split; [exact A16|]. split; [first [reflexivity| exact X1E]|]. split; [first [exact X1E| vm_compute; reflexivity]|]. split; [exact FRM2|].
        split; [pose proof (vw_sched32 _ WF3); lia|]. split; [pose proof (vw_alloc_n _ WF3); lia|].
        split; [unfold ZI2_TICKS; unfold ZIS_TICKS_r2 in ANR; lia|]. split; [exact (vw_cfg _ WF3)|].
        exact (di_ids _ DI3).
      - exact SREP3.
      - exact CQs.
      - exact CWs.
      - exact (proj1 (InflateCarrier.car_wcl_bits _ CARs)).
      - exact (proj2 (InflateCarrier.car_wcl_bits _ CARs)).
      - unfold ZSTRM_SIZE'. clear - EPV SB4' SBSZ CE ALO AAB. lia.
      - exists sblk. split; [apply in_or_app; right; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold ZSTRM_SIZE'. clear - EPV SBSZ. lia.
      - unfold zi_cursors. rewrite !Z_to_bv_bv_unsigned. rewrite ?Z.add_0_r. fold nst.
        change AddrP.o_z_stream__next_in with 0 in CNI4. change AddrP.o_z_stream__avail_in with 8 in CAI4. rewrite Z.add_0_r in CNI4, CNI.
        unfold wz in CNI4, CAI4.
        split; [exact CNI4|]. split; [exact CAI4|]. split; [exact CNO| exact CAO].
      - exact DICTB3.
      - exact IBY.
      - fold nst. clear - NR; lia.
      - fold nst. exact INAP.
      - fold nst. rewrite !(unsigned_lit (ac_sp F)) by (clear -ALO CE AL AH AAB AB47; lia). right; right. exists (p1', A1, 8208). split.
        + apply in_or_app; right. exact (In_scr_tail _ _ TL1).
        + cbn. clear - NR N0. lia. }
    cbv beta. intros [[ist' zr] d'] st' ms5 [PO5 LEAF5]. cbv beta iota in PO5.
    (* the call's result is the model's (P_zleaf.zliftD_leaf): the header id cleared or kept; the carriers kept *)
    destruct (P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF5) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
    pose proof (ZtKeepQ.isync14_head _ _ _ _ _ _ _ _ _ EZL5) as HD5.
    pose proof (InflateCarrier14.car_sync14 _ _ _ _ _ _ _ _ EZL5 CARs CQs CWs) as CS5.
    pose proof (InflateCarrier14.carw_sync14 _ _ _ _ _ _ _ _ EZL5 CWs) as WS5.
    clear EZL5 LEAF5.
    destruct PO5 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FRR5 & fc5 & m5 & errv5 & nbl & NL & frl & LBL'
                     & -> & FRM5 & RCR & ED' & AN5 & NBF & NBND & LNB & LRL' & LFR & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & PR5 & PP5).
    destruct PP5 as (-> & EFR & PERM5 & SREP5 & CONS & CUR5 & CQ5).
    destruct NL as [|b0 NL]; [| destruct LNB]. cbn [app] in HP5, ED', SREP5.
    fold nst in CONS, CUR5.
    remember (d_alloc_n d') as n5 eqn:EN5. subst d'.
    set (bl5 := fold_right blk_remove (d_blocks d) frl) in *.
    set (d5h := sd_alloc_n (sd_blocks d bl5) n5) in *.
    rewrite (unsigned_lit (ac_sp F)) in ST5, PR5 by (clear -ALO CE AL AH AAB AB47; lia).
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
    (* ---- the segment m -> m5: the stream's footprint only (a freed window is part of it) ---- *)
    assert (INsblkL' : In sblk (ac_lb F ++ LA3 ++ LBL')) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    assert (SREP5' : srep_inf m5 (bmap bl5 LBL') HA3 pv (zr_strm zr) ist') by exact SREP5.
    destruct (SREP_INF_TIN_P _ _ _ _ _ _ SREP5) as (TIN6 & TINR).
    pose proof CUR5 as (_ & AI5 & _ & _).
    assert (NDL : List.NoDup (map blk_id LBL3)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as X. rewrite !map_app in X.
      apply nodup_app_r_R0 in X. apply nodup_app_r_R0 in X. exact X. }
    assert (FRC2 : (frl = [] /\ LBL' = LBL3) \/ (exists bw blk, frl = [bw] /\ bmap (d_blocks d) LBL3 bw = Some blk /\ LBL' = lb_remove (blk_id blk) LBL3)).
    { clear - LFR. destruct frl as [|bw [|bw' fr']]; [left; split; [reflexivity| exact LFR]| right; destruct LFR as (blk & B1 & B2); exists bw, blk; auto| exfalso; exact LFR]. }
    assert (BL5 : bl5 = brems frl (d_blocks d)).
    { subst bl5. destruct FRC2 as [[-> _]|(bw & blk & -> & _ & _)]; cbn [fold_right brems]; [reflexivity| rewrite brem_remove; reflexivity]. }
    assert (LBL5 : LBL' = lrems frl (d_blocks d) LBL3).
    { destruct FRC2 as [[-> ->]|(bw & blk & -> & B1 & ->)]; cbn [lrems]; [reflexivity|].
      symmetry. apply (A_shrinkP.lrem_lb_removeP bw (d_blocks d) LBL3 blk LBR3 B1 NDL). }
    set (XL := X_strm_state (bmap (d_blocks d) LBL3) pv ist) in *.
    assert (HOLD : forall (X : Z -> Prop) ma mb, (forall a, X a -> XL a) ->
              rpres ((ac_lb F ++ LA3) ++ LBL') (ac_sp F) X ma mb -> rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) XL ma mb).
    { intros X ma mb XS PR.
      destruct FRC2 as [[_ ->]|(bw & blk & -> & B1 & ->)].
      - eapply rpres_weaken; [exact PR| clear; lia| intros b Hb; rewrite <- app_assoc; exact Hb| exact XS].
      - pose proof (A_shrinkP.rpres_hook_oldP (ac_lb F ++ LA3) LBL3 (blk_id blk) _ _ _ _ PR) as PO.
        eapply rpres_weaken; [exact PO| clear; lia| intros b Hb; rewrite <- app_assoc; exact Hb|].
        intros a [Xa|(b & Hb & Eb & Rb)]; [exact (XS a Xa)|]. right.
        assert (Hblk : In blk LBL3) by (eapply bmap_In; exact B1).
        pose proof (nodup_map_inj_R0 blk_id LBL3 b blk NDL Hb Hblk Eb) as ->.
        exists bw, blk. split; [| split; [exact B1| exact Rb]].
        eapply Permutation_in; [symmetry; exact PERM5| left; reflexivity]. }
    assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) XL m m5) by (apply (HOLD _ m m5 (fun a Xa => Xa)); exact PR5).
    clear HOLD.
    assert (XDOM : libdom LA3 LBL3 XL).
    { intros a [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in *. rewrite EPV in Xs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (PR36w : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m5).
    { eapply rpres_weaken; [exact PR36| lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (XFP : forall a, fp_blks (bmap (d_blocks d) LBL3) (inf_blks ist) a -> fp_blks (bmap (d_blocks d) LBL3) (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a).
    { intros a Xa. rewrite NTH3. cbn [h_p obj_blks]. exact Xa. }
    assert (HLS : lib_payload (h_p (nth (N.to_nat slot) (d_h d) h_empty)) = true) by (rewrite NTH3; reflexivity).
    assert (FSS : forall a, fp_strm pv a -> fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (intros a Xa; rewrite PWSL3; exact Xa).
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA3 HA3 a
                      \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d) LBL3) (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                 m5 (wa a) = m (wa a)).
    { intros a Ha.
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (NX : ~ XL a).
      { intros [Xs|Xa].
        - pose proof (LUX_APART_STRM m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) a LRX3 HP3 ND3 SLT' HLS (FSS a Xs)) as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + apply NS. unfold PDSL_STATICS in *. lia.
          + exact (NT Ha).
          + apply (NJ j Hj NE); [| exact FPj].
            apply (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA3 LBL3 HA3 LRX3 j (N.to_nat slot) Hj SLT' NE);
              [exact (slot_fp_some _ _ _ _ FPj)| rewrite NTH3; discriminate].
        - pose proof (XFP a Xa) as Fb.
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + destruct (LUX_APART_BLKS m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) j0 a LRX3 HP3 ND3 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          + destruct (LUX_APART_BLKS m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) j0 a LRX3 HP3 ND3 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
            exact (NT Ha).
          + destruct (LUX_APART_BLKS m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) j a LRX3 HP3 ND3 SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
            exact (NJ FPj). }
      destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
      - apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA3 LBL3 m m5 HP3 XDOM CE ltac:(lia) PR36w); unfold PDSL_STATICS in Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (trep_fp _ _ _ _ _ TR3 Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA3 LBL3 m m5 HP3 XDOM CE ltac:(lia) PR36w); unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR36; [clear - R0 R1 R4 AL AH; lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
      - destruct (slot_fp_dom_sO m d (pws c) LA3 LBL3 HA3 j a LRX3 Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR36; [clear - R0 R1 R4 AL AH; lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
        + assert (Hb0L : In b0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR36; [clear - R0 R1 R4 AL AH; lia| right; right; exists b0; split; [exact Hb0L| clear - R0; lia]| exact NX]. }
    (* ---- re-file the slot over the shrunk table (n = hnv): LIBX at m5 for d5a ---- *)
    assert (LRX6 : LIBX m5 d5a (pws c) LA3 LBL' HA3).
    { assert (PERM' : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (frl ++ obj_blks (h_p e1))).
      { rewrite NTH3. subst e1. cbn [h_p obj_blks]. exact PERM5. }
      assert (SR5 : slot_rep srep_def srep_inf m5 (bmap (brems frl (d_blocks d)) (lrems frl (d_blocks d) LBL3)) HA3 LA3 pv e1).
      { unfold slot_rep. subst e1. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|].
        split; [exists sblk; split; [exact INsblk| split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; exact SBSZ]]|].
        rewrite <- BL5, <- LBL5. exact SREP5'. }
      assert (APN : lib_payload (h_p e1) = true -> forall a, fp_strm pv a -> tfp (d_t d) LA3 HA3 a -> False).
      { intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) a LRX3 HP3 ND3 SLT' _ _)) TF).
        + exact HLS.
        + rewrite PWSL3. exact FS. }
      assert (NW5 : h_p e1 <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv).
      { intros _. rewrite <- PWSL3. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA3 LBL3 HA3 (N.to_nat slot) LRX3 SLT').
        rewrite NTH3. discriminate. }
      assert (ZOK1 : zt_slot_ok (d_t d) e1).
      { eapply zt_slot_ok_inf_keep;
          [exact ZOK0 | rewrite NTH3; reflexivity| subst e1; reflexivity| exact HD5| intros _; exact CS5| intros _; exact CQ5| intros _; exact WS5]. }
      pose proof (A_shrinkP.lu_shrinkP srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame
                    m m5 d (pws c) LA3 LBL3 HA3 (N.to_nat slot) e1 pv frl LRX3 SLT' ND3 PERM' AG SR5 APN NW5 ZOK1
                    ltac:(LibRepP.btn) ltac:(subst e1; exact I)) as LS.
      assert (LPS : length (pws c) = 16%nat) by (exact (LibRepP.lux_ps16 LRX3)).
      rewrite (PA_model.set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL3; apply nth_error_nth'; rewrite LPS; exact SLT').
      rewrite LBL5. eapply librepPx_ext_sO; [| | | exact LS].
      - subst d5a d5h. cbn. rewrite set_nthN_set_nth. reflexivity.
      - subst d5a d5h. cbn. exact BL5.
      - reflexivity. }
    (* ---- the D-states after the call (d5h) and after the re-file (d5a) ---- *)
    assert (DI5h : dinv d5h).
    { subst d5h. apply dinv_hook_R0; [exact DI3| | unfold ZI2_TICKS in AN5; unfold ZIS_TICKS_r2 in ANR; lia].
      subst bl5. apply ids_ok_fold_R0. eapply ids_ok_mono; [exact (di_ids _ DI3)| lia]. }
    assert (DI5a : dinv d5a) by (subst d5a e1; apply hstore_dinv; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
    assert (WF5a : vm_wf d5a) by exact (di_wf _ DI5a).
    assert (REL5a : vm_rel hpP (ac_pay F) (ac_cfg F) d5a c).
    { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5a. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_sO; [exact HSR| rewrite (vw_h_len _ (di_wf _ DI5h)); exact SLT'| subst d5h; cbn; exact NTH3| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    (* ---- V and the band at m5 ---- *)
    assert (NXF : forall a, ac_lo F <= a -> ~ XL a).
    { intros a Ha X. destruct (xl_heap XL st (ac_lb F) LA3 LBL3 m HP3 XDOM a X) as [X1 _]. lia. }
    assert (V6 : VAT psegs m5 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR36| exact V3| left; unfold P_V_OFF; lia|]. intros a Ha. apply NXF. unfold P_V_OFF in Ha. lia. }
    assert (BAND6 : PCONSTS_any F m5).
    { eapply pconsts_rpresO. 1: exact BAND3. 1: exact PR36.
      all: first [ unfold P_BAND_OFF; lia
                 | intros a Ha Xa; apply (NXF a); [unfold P_BAND_OFF, P_PRIME_OFF in Ha; lia| exact Xa] ]. }
    assert (MC6 : MINVC F d5a st' m5 c).
    { assert (PR36wX : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XL) m m5).
      { eapply rpres_weaken; [exact PR36w| lia| intros b0 Hb0; exact Hb0| intros a X; left; exact X]. }
      eapply (A_closeXP.minvc_close_hookX LIB hpP F d d5a st st' m m5 XL c c LA3 LBL3 LBL' errv5);
        [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
        | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36wX | exact XDOM | exact MI5 | exact ST5 | exact SO5 | rewrite app_assoc; exact HP5
        | exact AEF5 | exact ERR5 | exact AUX5 | exists HA3; exact LRX6 | exact V6 | exact REL5a | exact WF5a | reflexivity | | | | | exact BAND6 ];
        subst d5a d5h; reflexivity. }
    assert (PR36U : presP F (winVP F) m m5) by exact (presP_supd F st LA3 LBL3 _ m m5 HP3 AOK PR36w XDOM).
    (* ---- the post ---- *)
    exists u0, u1, u2, k1, k2, k3, k4, k5, k6, k7, u3, u4, u5, u6, FRR5, fc5, m5, frl.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [subst d5h; reflexivity|].
    split; [subst d5h; cbn; unfold ZI2_TICKS, ZIS_TICKS_r2 in *; lia|].
    split; [destruct FRC2 as [[-> _]|(bw & blk & -> & _ & _)]; cbn; lia|].
    split; [exact MC6|]. split; [exact PR36U|]. split; [exact CONS|].
    split; [change AddrP.o_z_stream__avail_in with 8; unfold wz; exact AI5|].
    split; [change AddrP.o_z_stream__total_in with 16; unfold wz; exact TIN6| exact TINR].
  Qed.

End ISyncSiteP.
