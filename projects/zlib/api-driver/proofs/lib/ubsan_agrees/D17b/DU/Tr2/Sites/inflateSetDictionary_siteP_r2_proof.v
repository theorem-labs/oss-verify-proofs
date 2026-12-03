(*                      (claim                                     ;         R3.4, R7,    ,     b,      ;       's direction       ):
   PROOF of the UBSan (DU) site                                                  (mine, md5         ) at the concrete DU
   representation librep := D17b/DU/Tr2/LibRepP.librepP srep_def srep_inf trep tfp (         ,         ), hp := hpP.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateSetDictionary_siteP_r2_proof (   ,    ).
   THE DU TWIN of          's plain proof                                                     (        ), the same route
   (11-15                         l.353-545; UBSan 11-15 names). DIFFERENCES from the plain twin, each listed:
   (1) imports: the DU image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface, DU RDriver_facts), the DU
       Tr2 vocabulary {PSpFrame, ArmStmtP, LibRepP}, USpPres for PSpPres, the DU Tr2/Sp twins {P_fr_lib, PA_minv, PA_supd,
       A_closeXP (         ,         ), ZiStmtDU (      ), ZiStmt2DU (         ,         )}, DU/Sp/U_zleaf for DP/Sp/P_zleaf;
   (2) the contract premise ZI_SD : ZiStmt2DU.inflateSetDictionary_stmtU srep_inf (        the DU twin of the plain premise;
       the 11-15 UBSan text, unchanged), so ZI_STACK_U for ZI_STACK_P and the hook cells HookU.hook_X for ZdStmtDP.hook_XP;
   (3) the DU pactx_ok has six conjuncts (no pk_cfg conjunct; R6 / C1 is plain only), and the DU PCONSTS has three bands
       (C at SPF+48, A at SPF+96, B at SPF+152), each carried through the call's preservation;
   (4) D17b/DslSpec/ArmGrowP is not built on r2: its hstore_dinv is restated (   , 11-15 ArmGrowP.v:38).
   Section premises: the plain twin's (the 11-15 Section of P_setdictO.v l.89-116, same names): srep_def_frame,
   srep_inf_frame, srep_def_map, srep_inf_map, trep_frame, trep_fp and ZI_SD. The plain twin's header follows. *)
(*                       PROOF of the site                                               (         's text, md5         ) at the
   concrete instance librep := Tr2/LibRepP.librepP srep_def srep_inf trep tfp, hp := LibRepP.hpP (      's direction,       ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.inflateSetDictionary_siteP_r2_proof (RULING    ).
   Route: the 11-15 arm-16 proof D17b/DP/Sp/P_setdictO.v l.353-545 (the slot facts, the call through ZI_SD, the LibRepP
   re-file of the slot over the grant by lu_replace, the relation closed by A_closeXP.minvc_close_hookX), over the r2
   vocabulary: Tr2/LibRepP (70232a51), Tr2/Sp/ZiStmt2DP (1ed58f32), Tr2/Sp/A_closeXP (27f9a2ff) + Tr2/Sp/PA_supd (3ae727cf),
   Tr2/Sp/PA_minv, D17b/DP/RDriver_facts and Sp/P_zleaf (11-15 texts, unchanged on r2). The site starts at the call
   (inflateSetDictionary's entry), so the arm's own walk, stage and note of l.206-352 / 546- are not part of it.
   Section premises (the 11-15 Section of P_setdictO.v l.89-116, same names): srep_def_frame, srep_inf_frame, srep_def_map,
   srep_inf_map, trep_frame, trep_fp and ZI_SD : ZiStmt2DP.inflateSetDictionary_stmtU srep_inf. Small pure lemmas without a
   built r2 twin are restated under their 11-15 names (          ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarrier.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_zleaf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepI ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_minv PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_closeXP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import inflateSetDictionary_siteP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(** 11-15 P_infO_lib.v l.85 (rw_cells_C8_eqO);     *)
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

(** 11-15 PA_model.v l.339 (set_nth_nth_error);     *)
Lemma set_nth_nth_error : forall {A} (l : list A) i a, nth_error l i = Some a -> set_nth i l a = l.
Proof. induction l as [|x l IH]; intros [|i] a H; cbn in H |- *; try discriminate; [inversion H; reflexivity| rewrite (IH i a H); reflexivity]. Qed.

(** 11-15 D17b/DslSpec/ArmGrowP.v:38 (ArmGrowP is not built on r2);     *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply SpinePure.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

Section ISetDictSiteProof.
  Context {rc : runConstT}.
  (** 11-15 P_setdictO.v l.89-103 *)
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
  (** 11-15 P_setdictO.v l.116: M2's inflateSetDictionary (the r2 UBSan statement text, DU Tr2/Sp/ZiStmt2DU) *)
  Hypothesis ZI_SD : inflateSetDictionary_stmtU srep_inf.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.

  (** 11-15 P_setdictO.v l.146-204 (   ) *)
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
  Lemma hs_rel_same_sO : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
    hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
    h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
    hs_rel hp (set_nth i hs e') cs.
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
    - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
  Qed.
  Lemma dinv_hook_sO : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
  Proof.
    intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
    constructor; cbn; try assumption.
    destruct W; constructor; cbn; try assumption; lia.
  Qed.
  Lemma librepPx_ext_sO : forall m (d d' : DS) ps LA LBL HA,
    d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_t d' = d_t d ->
    LIBX m d ps LA LBL HA -> LIBX m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA EH EB ET H.
    exact (lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HA H EH ET EB).
  Qed.
  Lemma slot_fp_dom_sO : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. pose proof (Printf_pieces.zlength_nonneg' bs). zlen. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. pose proof (Printf_pieces.zlength_nonneg' bs). zlen. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  Lemma inflateSetDictionary_siteP_r2_proof : inflateSetDictionary_siteP_r2_stmt LIB hpP.
  Proof.
    unfold inflateSetDictionary_siteP_r2_stmt.
    intros F d st m c slot hnv z ist dp dc x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC DI SLT NTH SDC DCB DCR DCL ANR X1E FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [HA LRX] & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* ---- sc_dict ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (DPR : 0 <= dp <= 2^64) by (destruct DCB as (D0 & D1 & _); lia).
    assert (ESD : dp = A3 + 16).
    { pose proof (rw_cells_C8_eqO _ _ _ _ SDC SD24) as E. apply (f_equal bv_unsigned) in E.
      rewrite (unsigned_lit (A3 + 16)) in E by (clear - Z1 Z4 AH; lia).
      rewrite Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with (2^64) in E.
      destruct (Z.eq_dec dp (2^64)) as [Eq|Ne].
      - subst dp. rewrite Z_mod_same_full in E. clear - E Z1. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    subst dp.
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)).
    { (unfold scr_tail; rewrite ELA, length_app; cbn [length]; replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia;
      rewrite skipn_app, skipn_all2 by lia; replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia; cbn; tauto). }
    (* ---- the slot's stream representation ---- *)
    pose proof (lux_trep LRX) as TR3. pose proof (lux_slot_rep LRX) as SL3. pose proof (lux_lbl_rel LRX) as LBR3.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    set (pv := nthN slot (pws c) 0) in *.
    assert (NTH3 : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite <- nthN_nth; exact NTH).
    assert (PWSL3 : nth (N.to_nat slot) (pws c) 0 = pv) by (subst pv; rewrite nthN_nth; reflexivity).
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF) as VH. rewrite Forall_forall in VH.
      pose proof (VH _ (nth_In (d_h d) h_empty ltac:(rewrite (vw_h_len _ WF); exact SLT'))) as X. rewrite NTH3 in X. cbn in X. lia. }
    pose proof (SL3 (N.to_nat slot) SLT') as SR3. unfold slot_rep in SR3.
    rewrite NTH3, PWSL3 in SR3. cbn [h_kind h_p kind_of] in SR3.
    destruct SR3 as (_ & PVP & ILA & SREP3). unfold hpP in PVP.
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact (pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1' & SB2' & SB3' & SB4' & SB5').
    pose proof (proj2 (di_ids _ DI)) as ND3.
    set (XL := X_strm_state (bmap (d_blocks d) LBL) pv ist) in *.
    assert (XDOM : libdom LA LBL XL).
    { intros a [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists sblk. split; [exact (pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in *. rewrite EPV in Xs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    set (nst := zlength dc) in *.
    assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (Printf_pieces.zlength_nonneg' dc); lia).
    (* the dictionary buffer (sc_dict's payload) lies apart from the stream and its blocks *)
    assert (DAP : forall a, A3 + 16 <= a < A3 + 16 + nst -> ~ XL a).
    { intros a Ha. apply (xl_not_in XL st (ac_lb F) LA LBL m HP XDOM (p3, A3, 32784)); [exact IN3L| | | cbn; lia].
      - intros Hb. exact (lbl_not_tail st (ac_lb F) LA LBL m _ HP Hb TL3).
      - intros Hb. exact (lib_arena_not_tail st (ac_lb F) LA LBL m _ HP Hb TL3). }
    (* ==== inflateSetDictionary (M2's statement, sp = SPF) ==== *)
    unfold P_INFLATESETDICTIONARY_r2, wz.
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      unfold inflateSetDictionary_stmtU in ZI_SD.
      eapply (ZI_SD d st (ac_lb F ++ LA) LBL HA m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (dp := A3 + 16) (dc := dc) (errv := errv) (z := z) (ist := ist).
      - unfold zi_hook_pre. rewrite !(unsigned_lit (ac_sp F)) by (clear -ALO CE AL AH AAB AB47; lia).
        split; [rewrite <- app_assoc; exact HP|]. split; [exact LBR3|]. split; [exact ALLOCINJ|].
        split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|]. split; [exact ST|].
        split; [exact CE|]. split; [unfold ZI_STACK_U; clear -ALO; lia|]. split; [clear -AAB; lia|]. split; [exact AB47|].
        split; [exact A16|]. split; [reflexivity|]. split; [exact X1E|]. split; [exact FRM|].
        split; [pose proof (vw_sched32 _ WF); lia|]. split; [pose proof (vw_alloc_n _ WF); lia|].
        split; [unfold ZI2_TICKS, ZI2_TICKS_r2 in *; lia|]. split; [exact (vw_cfg _ WF)|].
        exact (di_ids _ DI).
      - exact SREP3.
      - exact DCB.
      - exact DCR.
      - subst nst. lia.
      - exists sblk. split; [rewrite <- app_assoc; exact INsblkL|].
        change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ. unfold ZSTRM_SIZE'. lia.
      - exists (p3, A3, 32784). split; [rewrite <- app_assoc; exact IN3L|]. cbn [blk_addr blk_size fst snd]. subst nst. lia.
      - intros a Ha. pose proof (DAP a Ha) as NX. split; intros X; apply NX; [left; exact X| right; exact X]. }
    cbv beta. intros [[ist' zr] d'] st' ms4 [PO4 LEAF4]. cbv beta iota in PO4.
    destruct PO4 as (u0 & u1 & u2 & p1x & p2x & p3x & p4x & p5x & p6x & p7x & u3 & u4 & u5 & u6 & FRR4 & fc4 & m4 & errv4 & nb & NL & frl & LBL'
                     & -> & FRM4 & RCR & ED' & AN4 & NBF & NBND & LNB & LRL' & LFR & HP4 & SO4 & AEF4 & MI4 & ST4 & ERR4 & AUX4 & PR4 & PP4).
    destruct PP4 as (-> & PERM4 & SREP4).
    cbn [fold_right] in ED', LRL'. subst LBL'.
    remember (d_alloc_n d') as n4 eqn:EN4. subst d'.
    set (d4h := sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n4) in *.
    set (rcv := zr_rc zr) in *.
    rewrite (unsigned_lit (ac_sp F)) in ST4, PR4 by lia.
    (* ---- the call's preservation, over the old list ---- *)
    assert (PR4o : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (fun a => XL a \/ HookU.hook_X a) m m4).
    { eapply rpres_weaken; [exact PR4| lia| intros b Hb; rewrite <- app_assoc; exact Hb|].
      intros a [X|[X|X]]; [left; left; exact X| left; right; exact X| right; exact X]. }
    assert (PR4w : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XL) m m4).
    { eapply rpres_weaken; [exact PR4o| lia| intros b0 Hb0; exact Hb0|]. intros a [X|X]; [left; right; exact X| right; exact X]. }
    (* ---- re-file the slot over the grant: librepPx at m4 for d5 ---- *)
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (d5 := sd_h d4h (set_nthN slot (d_h d4h) e1)) in *.
    assert (XFP : forall a, fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a -> fp_blks (bmap (d_blocks d) LBL) (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a).
    { intros a Xa. rewrite NTH3. cbn [h_p obj_blks]. exact Xa. }
    assert (HLS : lib_payload (h_p (nth (N.to_nat slot) (d_h d) h_empty)) = true) by (rewrite NTH3; reflexivity).
    assert (FSS : forall a, fp_strm pv a -> fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (intros a Xa; rewrite PWSL3; exact Xa).
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                      \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d) LBL) (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                 m4 (wa a) = m (wa a)).
    { intros a Ha. pose proof ATOP_lo as AL'.
      assert (NH : ~ HookU.hook_X a).
      { intros HX. pose proof (A_closeXP.hook_X_img a HX) as HI.
        destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
        - unfold HookU.hook_X, PAEF_BLOCK, PDSL_STATICS in HX, Ha. lia.
        - destruct (trep_fp _ _ _ _ _ TR3 Ha) as [IH|(b0 & Hb0 & R0)].
          + unfold ihdr_range, PDSL_STATICS in IH. unfold HookU.hook_X, PAEF_BLOCK in HX. lia.
          + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & R2 & R3 & R4 & R5). lia.
        - destruct (slot_fp_dom_sO m d (pws c) LA LBL HA j a LRX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & R2 & R3 & R4 & R5). lia.
          + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & R2 & R3 & R4 & R5). lia. }
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (NX : ~ XL a).
      { intros [Xs|Xa].
        - pose proof (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND3 SLT' HLS (FSS a Xs)) as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + apply NS. unfold PDSL_STATICS in *. lia.
          + exact (NT Ha).
          + apply (NJ j Hj NE); [| exact FPj].
            pose proof (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX) as WA.
            apply (WA j (N.to_nat slot) Hj SLT' NE); [exact (slot_fp_some _ _ _ _ FPj)| rewrite NTH3; discriminate].
        - pose proof (XFP a Xa) as Fb.
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND3 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          + destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND3 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
            exact (NT Ha).
          + destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j a LRX HP ND3 SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
            exact (NJ FPj). }
      assert (NXH : ~ (XL a \/ HookU.hook_X a)) by (intros [X|X]; [exact (NX X)| exact (NH X)]).
      destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
      - apply (A_closeXP.pl_imgX (ac_lo F) (ac_sp F) _ st (ac_lb F) LA LBL m m4 HP XDOM CE ltac:(lia) PR4w); [unfold PDSL_STATICS in Ha; lia| unfold PDSL_STATICS in Ha; lia| | exact NH].
        unfold PDSL_STATICS in Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (trep_fp _ _ _ _ _ TR3 Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (A_closeXP.pl_imgX (ac_lo F) (ac_sp F) _ st (ac_lb F) LA LBL m m4 HP XDOM CE ltac:(lia) PR4w); [lia| lia| | exact NH].
          unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR4o; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NXH].
      - destruct (slot_fp_dom_sO m d (pws c) LA LBL HA j a LRX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR4o; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NXH].
        + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR4o; [lia| right; right; exists b0; split; [exact Hb0L| lia]| exact NXH]. }
    assert (LRX4 : LIBX m4 d5 (pws c) LA (NL ++ LBL) HA).
    { assert (FRESH : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
      { intros b x Hb Hx E. pose proof (NBF b Hb) as B. pose proof (proj1 (di_ids _ DI)) as FA. rewrite Forall_forall in FA.
        pose proof (FA x Hx) as X. rewrite E in X. lia. }
      assert (PERM' : Permutation (map fst nb ++ obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (obj_blks (h_p e1))).
      { rewrite NTH3. subst e1. cbn [h_p obj_blks]. exact PERM4. }
      assert (SR4 : slot_rep srep_def srep_inf m4 (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv e1).
      { unfold slot_rep. subst e1. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|].
        split; [exists sblk; split; [exact INsblk| split; [exact EPV| exact SBSZ]]|]. exact SREP4. }
      assert (APN : lib_payload (h_p e1) = true -> forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False).
      { intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND3 SLT' _ _)) TF).
        + exact HLS.
        + rewrite PWSL3. exact FS. }
      assert (NWS : h_p e1 <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv).
      { intros _. rewrite <- PWSL3. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT').
        rewrite NTH3. cbn [h_p]. discriminate. }
      assert (ZOK4 : zt_slot_ok (d_t d) e1).
      { destruct (U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF4) as (g4 & EZL4). cbv beta in EZL4. cbn [fst] in EZL4.
        eapply zt_slot_ok_inf_keep;
          [exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT')
          | rewrite NTH3; reflexivity| subst e1; reflexivity| left; exact (ZtKeepI.isetdict_head _ _ _ _ _ _ _ _ _ EZL4)
          | exact (InflateCarrier.car_setdict _ _ _ _ _ _ _ _ _ DCR
                     ltac:(subst nst; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia) EZL4)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.ZtKeepQ.isetdict_carq _ _ _ _ _ _ _ _ _ EZL4)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.ZtKeepQ.isetdict_carw _ _ _ _ _ _ _ _ _ EZL4)]. }
      pose proof (lu_replace srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m m4 d (pws c) LA LBL HA (N.to_nat slot) e1 pv nb NL LRX SLT' LNB FRESH PERM' AG SR4 APN NWS ZOK4
                    ltac:(btn) ltac:(subst e1; exact I)) as LS.
      assert (LPS : length (pws c) = 16%nat) by (exact (lux_ps16 LRX)).
      rewrite (set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL3; apply nth_error_nth'; rewrite LPS; exact SLT').
      eapply librepPx_ext_sO; [| | | exact LS].
      - subst d5 d4h. cbn. rewrite set_nthN_set_nth. reflexivity.
      - subst d5 d4h. cbn. reflexivity.
      - reflexivity. }
    (* ---- the D-states ---- *)
    assert (DI4h : dinv d4h).
    { subst d4h. apply dinv_hook_sO; [exact DI| | pose proof (vw_alloc_n _ WF); unfold ZI2_TICKS, ZI2_TICKS_r2 in *; lia].
      eapply ids_ok_grant_sO; [exact (di_ids _ DI)| lia| exact NBF| exact NBND]. }
    assert (DI5 : dinv d5) by (subst d5 e1; apply hstore_dinv; [exact DI4h| reflexivity| unfold K_INF; lia| exact HNR]).
    assert (WF5 : vm_wf d5) by exact (di_wf _ DI5).
    assert (REL5 : vm_rel hpP (ac_pay F) (ac_cfg F) d5 c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_sO; [exact HSR| rewrite (vw_h_len _ (di_wf _ DI4h)); exact SLT'| subst d4h; cbn; exact NTH3| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    (* ---- V and the band at m4 ---- *)
    assert (NXF : forall a, ac_lo F <= a -> ~ (XL a \/ HookU.hook_X a)).
    { intros a Ha [X|X]; [destruct (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a X) as [X1 _]; lia| pose proof (A_closeXP.hook_X_img a X); lia]. }
    assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR4o| exact V| left; unfold P_V_OFF; lia|]. intros a Ha. apply NXF. unfold P_V_OFF in Ha. lia. }
    assert (BAND4 : PCONSTS_any F m4).
    { destruct BAND as (af & rp & PCC & PCA & PCB). exists af, rp. unfold PCONSTS. split; [| split].
      - eapply rpres_rw_cells; [exact PR4o| exact PCC| left; unfold P_BANDC_OFF; lia|]. intros a Ha. apply NXF. unfold P_BANDC_OFF, const_cellsC in Ha. cbn in Ha. lia.
      - eapply rpres_rw_cells; [exact PR4o| exact PCA| left; unfold P_BAND_OFF; lia|]. intros a Ha. apply NXF. unfold P_BAND_OFF, const_cells in Ha. cbn in Ha. lia.
      - eapply rpres_rw_cells; [exact PR4o| exact PCB| left; unfold P_BANDB_OFF; lia|]. rewrite const_cellsB_size. intros a Ha. apply NXF. unfold P_BANDB_OFF in Ha. lia. }
    assert (MC5 : MemInvPc LIB hpP F d5 st' m4 c).
    { eapply (A_closeXP.minvc_close_hookX LIB hpP F d d5 st st' m m4 XL c c LA LBL (NL ++ LBL) errv4);
        [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK | exact PR4w | exact XDOM | exact MI4 | exact ST4 | exact SO4 | rewrite app_assoc; exact HP4
        | exact AEF4 | exact ERR4 | exact AUX4 | exists HA; exact LRX4 | exact V4 | exact REL5 | exact WF5 | reflexivity | | | | | exact BAND4 ];
        subst d5 d4h; reflexivity. }
    assert (PR34 : presP F (winVP F) m m4) by (eapply (A_closeXP.presP_supdX F st LA LBL XL m m4); [exact HP| exact AOK| exact PR4w| exact XDOM]).
    (* ---- the post ---- *)
    exists u0, u1, u2, p1x, p2x, p3x, p4x, p5x, p6x, p7x, u3, u4, u5, u6, FRR4, fc4, m4, nb.
    split; [reflexivity|]. split; [exact FRM4|]. split; [exact RCR|].
    split; [subst d4h; cbn; reflexivity|]. split; [subst d4h; cbn; exact AN4|].
    split; [subst d4h; cbn; exact NBF|]. split; [exact NBND|].
    split; [subst d5 d4h e1; exact MC5| exact PR34].
  Qed.
End ISetDictSiteProof.
