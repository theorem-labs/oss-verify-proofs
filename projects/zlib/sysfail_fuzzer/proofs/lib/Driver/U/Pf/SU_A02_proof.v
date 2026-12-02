(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zlines12.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D A12D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU keep_capSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof keep_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_lib PA_model PA_minv PA_minvR H_u16 H_bounded A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZcStmtDU ZcStmtDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A02_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A02.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require ModelInv.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import report_siteGPSU note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
Local Ltac gzt := try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *;
                  try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S in *.

 
 
 
 
Lemma su2_aa_st : SU2_AA = PDSL_STATICS.
Proof. vm_compute. reflexivity. Qed.
Lemma su2_aa8_st : SU2_AA8 = PDSL_STATICS + 8.
Proof. vm_compute. reflexivity. Qed.
Lemma su2_aa16_st : SU2_AA16 = PDSL_STATICS + 16.
Proof. vm_compute. reflexivity. Qed.
 
Lemma su2_img_lo {rc : runConstT} : AddrUS.img_hi <= @ATOP rc.
Proof. pose proof (@ATOP_lo rc) as H. eapply Z.le_trans; [| exact H]. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma su2_statics_img : AddrUS.img_lo <= PDSL_STATICS /\ PDSL_STATICS + 88 <= AddrUS.img_hi.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
 
Lemma su2_stdout_img :
  AddrUS.img_lo <= AddrUS.d___stdout_FILE /\ AddrUS.d___stdout_FILE + 232 <= AddrUS.img_hi
  /\ AddrUS.img_lo <= (addr! (AddrUS.d_stdout__buf + 0x8)) /\ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= AddrUS.img_hi.
Proof. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma su2_statics_stdout :
  (PDSL_STATICS + 24 <= AddrUS.d___stdout_FILE \/ AddrUS.d___stdout_FILE + 232 <= PDSL_STATICS + 16)
  /\ (PDSL_STATICS + 24 <= (addr! (AddrUS.d_stdout__buf + 0x8)) \/ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= PDSL_STATICS + 16).
Proof.
  assert (E1 : ((PDSL_STATICS + 24 <=? AddrUS.d___stdout_FILE) || (AddrUS.d___stdout_FILE + 232 <=? PDSL_STATICS + 16))%bool = true)
    by (vm_compute; reflexivity).
  assert (E2 : ((PDSL_STATICS + 24 <=? (addr! (AddrUS.d_stdout__buf + 0x8)))
                || ((addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <=? PDSL_STATICS + 16))%bool = true)
    by (vm_compute; reflexivity).
  apply orb_true_iff in E1. apply orb_true_iff in E2. rewrite !Z.leb_le in E1, E2. tauto.
Qed.

Lemma implMD_ret_bindU2 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assocU2 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MonadX.implM_bind_assoc. exact H. Qed.

 
Lemma rw_cells_C8_eqU2 : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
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
Lemma rw_cells_C8_lit_eqU2 : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y R1 R2 Hx Hy. pose proof (rw_cells_C8_eqU2 _ _ _ _ R1 R2) as E. apply (f_equal bv_unsigned) in E.
  rewrite !unsigned_lit in E by lia. exact E.
Qed.

 
Lemma stk_two_storesU2 : forall (m m' : mem) lo hi A A' B B' (x y : word),
  stk psegsUS m lo hi -> munch [(A, A'); (B, B')] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' A [C8 x] -> rw_cells psegsUS m' B [C8 y] -> A' = A + 8 -> B' = B + 8 ->
  lo <= B -> B + 8 <= A -> A + 8 <= hi ->
  stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A A' B B' x y S MU WM CA CB -> -> L1 L2 L3.
  pose proof S as (S0 & S1 & _).
  destruct (stk_split psegsUS m lo B hi S ltac:(lia)) as [T1 R1].
  destruct (stk_split psegsUS m B (B + 8) hi R1 ltac:(lia)) as [_ R2].
  destruct (stk_split psegsUS m (B + 8) A hi R2 ltac:(lia)) as [T3 R3].
  destruct (stk_split psegsUS m A (A + 8) hi R3 ltac:(lia)) as [_ T5].
  assert (U1 : stk psegsUS m' lo B) by (eapply stk_transport_disjoint; [exact T1| exact MU| exact WM|]; cbn; lia).
  assert (U3 : stk psegsUS m' (B + 8) A) by (eapply stk_transport_disjoint; [exact T3| exact MU| exact WM|]; cbn; lia).
  assert (U5 : stk psegsUS m' (A + 8) hi) by (eapply stk_transport_disjoint; [exact T5| exact MU| exact WM|]; cbn; lia).
  pose proof (stk_of_rw_cells psegsUS m' _ _ CA) as TA. pose proof (stk_of_rw_cells psegsUS m' _ _ CB) as TB.
  replace (A + Z.of_nat (cells_size [C8 x])) with (A + 8) in TA by (cbn; lia).
  replace (B + Z.of_nat (cells_size [C8 y])) with (B + 8) in TB by (cbn; lia).
  eapply (stk_merge psegsUS m' lo B); [exact U1| |lia].
  eapply (stk_merge psegsUS m' B (B + 8)); [exact TB| |lia].
  eapply (stk_merge psegsUS m' (B + 8) A); [exact U3| |lia].
  eapply (stk_merge psegsUS m' A (A + 8)); [exact TA| exact U5| lia].
Qed.

 
Lemma stk_rpresU2 {rc : runConstT} : forall L SP X (m m' : mem) lo hi, stk psegsUS m lo hi -> rpres L SP X m m' -> SP <= lo ->
  (forall a, lo <= a < hi -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros L SP X m m' lo hi (H0 & H1 & H) RP SL NX. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as (W & b & R). destruct (RP a ltac:(lia) ltac:(left; lia) (NX a Ha)) as (E & WV).
  split; [exact (WV W)|]. exists b. unfold mrd in *. rewrite E. exact R.
Qed.
 
Lemma stk_rpres_cellU2 {rc : runConstT} : forall L SP X (m m' : mem) lo hi A (x : word),
  stk psegsUS m lo hi -> rpres L SP X m m' -> SP <= lo -> rw_cells psegsUS m' A [C8 x] -> lo <= A -> A + 8 <= hi ->
  (forall a, lo <= a < hi -> ~ (A <= a < A + 8) -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros L SP X m m' lo hi A x S RP SL CA L1 L2 NX.
  destruct (stk_split psegsUS m lo A hi S ltac:(lia)) as [T1 R1].
  destruct (stk_split psegsUS m A (A + 8) hi R1 ltac:(lia)) as [_ T3].
  assert (U1 : stk psegsUS m' lo A) by (eapply stk_rpresU2; [exact T1| exact RP| lia| intros a Ha; apply NX; lia]).
  assert (U3 : stk psegsUS m' (A + 8) hi) by (eapply stk_rpresU2; [exact T3| exact RP| lia| intros a Ha; apply NX; lia]).
  pose proof (stk_of_rw_cells psegsUS m' _ _ CA) as TA.
  replace (A + Z.of_nat (cells_size [C8 x])) with (A + 8) in TA by (cbn; lia).
  eapply (stk_merge psegsUS m' lo A); [exact U1| |lia].
  eapply (stk_merge psegsUS m' A (A + 8)); [exact TA| exact U3| lia].
Qed.
Lemma stk_rpres_2cellsU2 {rc : runConstT} : forall L SP X (m m' : mem) lo hi A B (x y : word),
  stk psegsUS m lo hi -> rpres L SP X m m' -> SP <= lo -> rw_cells psegsUS m' A [C8 x] -> rw_cells psegsUS m' B [C8 y] ->
  lo <= B -> B + 8 <= A -> A + 8 <= hi ->
  (forall a, lo <= a < hi -> ~ (A <= a < A + 8) -> ~ (B <= a < B + 8) -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros L SP X m m' lo hi A B x y S RP SL CA CB L1 L2 L3 NX.
  destruct (stk_split psegsUS m lo B hi S ltac:(lia)) as [T1 R1].
  destruct (stk_split psegsUS m B (B + 8) hi R1 ltac:(lia)) as [_ R2].
  destruct (stk_split psegsUS m (B + 8) A hi R2 ltac:(lia)) as [T3 R3].
  destruct (stk_split psegsUS m A (A + 8) hi R3 ltac:(lia)) as [_ T5].
  assert (U1 : stk psegsUS m' lo B) by (eapply stk_rpresU2; [exact T1| exact RP| lia| intros a Ha; apply NX; lia]).
  assert (U3 : stk psegsUS m' (B + 8) A) by (eapply stk_rpresU2; [exact T3| exact RP| lia| intros a Ha; apply NX; lia]).
  assert (U5 : stk psegsUS m' (A + 8) hi) by (eapply stk_rpresU2; [exact T5| exact RP| lia| intros a Ha; apply NX; lia]).
  pose proof (stk_of_rw_cells psegsUS m' _ _ CA) as TA. pose proof (stk_of_rw_cells psegsUS m' _ _ CB) as TB.
  replace (A + Z.of_nat (cells_size [C8 x])) with (A + 8) in TA by (cbn; lia).
  replace (B + Z.of_nat (cells_size [C8 y])) with (B + 8) in TB by (cbn; lia).
  eapply (stk_merge psegsUS m' lo B); [exact U1| |lia].
  eapply (stk_merge psegsUS m' B (B + 8)); [exact TB| |lia].
  eapply (stk_merge psegsUS m' (B + 8) A); [exact U3| |lia].
  eapply (stk_merge psegsUS m' A (A + 8)); [exact TA| exact U5| lia].
Qed.

 
Lemma arena_chain_cellU2 {rc : runConstT} : forall m head ar LA b A sz, arena_chain psegsUS m head ar LA -> In (b, A, sz) LA ->
  exists nx, rw_cells psegsUS m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin; cbn in CH, Hin;
    try contradiction.
  destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
  - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
  - exact (IH nx LA b A sz CH' Hin).
Qed.

 
Lemma rw_cells_merge3U2 : forall m A (a b c : nat) (x y z : list byte),
  rw_cells psegsUS m A [CB a x; CB b y; CB c z] -> rw_cells psegsUS m A [CB (a + (b + c)) (x ++ y ++ z)].
Proof.
  intros m A a b c x y z H.
  pose proof (rw_cells_merge psegsUS m A [] [CB a x; CB b y; CB c z] [] H) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes app Nat.add] in X.
  rewrite !app_nil_r, !Nat.add_0_r in X. exact X.
Qed.

 
Lemma scr_sep23U2 {rc : runConstT} : forall st (LB LA LBL LA0 : list block) m (b4 b3 b2 b1 : block),
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] ->
  blk_addr b3 + blk_size b3 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b3.
Proof.
  intros st LB LA LBL LA0 m b4 b3 b2 b1 HP ELA.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H3 : In b3 (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (H2 : In b2 (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (NE : blk_id b3 <> blk_id b2).
  { rewrite ELA in ND. rewrite !map_app in ND. cbn [map] in ND.
    apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. apply NoDup_app_remove_l in ND.
    inversion ND as [|i1 l1 N1 ND1]; subst. inversion ND1 as [|i2 l2 N2 ND2]; subst.
    intros E. apply N2. rewrite E. cbn; tauto. }
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H3 H2 NE).
Qed.

 
Lemma zt_set_errno_flagsU2 : forall (t : DslZlibS.zt) e,
  DslZlibS.zt_in_ok (DslZlibS.zt_set_errno t e) = DslZlibS.zt_in_ok t /\ DslZlibS.zt_out_ok (DslZlibS.zt_set_errno t e) = DslZlibS.zt_out_ok t
  /\ DslZlibS.zt_dict_ok (DslZlibS.zt_set_errno t e) = DslZlibS.zt_dict_ok t /\ DslZlibS.zt_win_ok (DslZlibS.zt_set_errno t e) = DslZlibS.zt_win_ok t
  /\ DslZlibS.zt_sys (DslZlibS.zt_set_errno t e) = DslZlibS.zt_sys t /\ DslZlibS.zt_errno (DslZlibS.zt_set_errno t e) = e.
Proof. intros t e. destruct t; repeat split; reflexivity. Qed.
Lemma zt_set_sys_sameU2 : forall (t : DslZlibS.zt), DslZlibS.zt_set_sys t (DslZlibS.zt_sys t) = t.
Proof. intros t. destruct t; reflexivity. Qed.
Lemma su2_paef_img : AddrUS.img_lo <= PAEF_BLOCK /\ PAEF_BLOCK + 12 <= AddrUS.img_hi.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma sd_t_wfU2 : forall (D : DS) x, vm_wf D -> vm_wf (sd_t D x).
Proof. intros D x W. destruct W; destruct D; constructor; cbn in *; assumption. Qed.
Lemma sd_t_dinvU2 : forall (D : DS) x, dinv D -> dinv (sd_t D x).
Proof. intros D x [W L A H0 HB HI]. constructor; try (destruct D; cbn in *; assumption). apply sd_t_wfU2. exact W. Qed.
Lemma sd_t_mfU2 : forall k (d D : DS) x, mf k d D -> mf k d (sd_t D x).
Proof. intros k d D x M. destruct M; destruct D; constructor; cbn in *; assumption. Qed.
Lemma sd_t_relU2 : forall hp PAY CFG (D : DS) (c : vmc) x, vm_rel hp PAY CFG D c -> vm_rel hp PAY CFG (sd_t D x) c.
Proof. intros hp PAY CFG D c x R. unfold vm_rel in *. destruct D; cbn in *. exact R. Qed.
 
Lemma zc_fix_formU2 : forall (L : list ZHooksD.zev) (d5 d1 : DS),
  d1 = sd_alloc_n d5 (d_alloc_n d1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L d1
  = sd_t (sd_alloc_n d5 (d_alloc_n d1))
      (DslZlibS.zt_set_errno (d_t d5) (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L then DslZlibS.ENOMEM
                                      else DslZlibS.zt_errno (d_t d5))).
Proof.
  intros L d5 d1 E.
  assert (T : d_t d1 = d_t d5) by (rewrite E; destruct d5; reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L).
  - rewrite T. rewrite E at 1. reflexivity.
  - pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zt_set_errno_same as ZS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zt_set_errno_same_stmt in ZS.
    rewrite ZS. rewrite E at 1. destruct d5; reflexivity.
Qed.

 
Lemma udigits_aux_lengthU2 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthU2 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthU2 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthU2 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthU2 (- v)). pose proof (udecZ_lengthU2 v). destruct (v <? 0); cbn [length]; lia. Qed.

Definition unc_lineU2 (two n used rcv : Z) : list Z :=
  s"uncompress two=" ++ sdecZ two ++ s" in=" ++ udecZ n ++ s" used=" ++ udecZ used ++ s" rc=" ++ sdecZ rcv ++ nl.
Lemma unc_lineU2_len : forall two n used rcv, 1 <= zlength (unc_lineU2 two n used rcv) <= 239.
Proof.
  intros two n used rcv. unfold unc_lineU2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthU2 two) as L1. pose proof (udecZ_lengthU2 n) as L2. pose proof (udecZ_lengthU2 used) as L3.
  pose proof (sdecZ_lengthU2 rcv) as L4. cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (sdecZ two). generalize dependent (udecZ n). generalize dependent (udecZ used).
  generalize dependent (sdecZ rcv). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma unc_lineU2_bytes : forall two n used rcv, Forall (fun ch => 0 <= ch < 256) (unc_lineU2 two n used rcv).
Proof.
  intros two n used rcv. unfold unc_lineU2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32U2 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nilU2 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cs_CB8192U2 : forall (j : list byte), Z.of_nat (cells_size [CB 8192 j]) = 8192. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB32768U2 : forall (j : list byte), Z.of_nat (cells_size [CB 32768 j]) = 32768. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB16384U2 : forall (j : list byte), Z.of_nat (cells_size [CB 16384 j]) = 16384. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB2U2 : forall (a b : nat) (x y : list byte), cells_size [CB a x; CB b y] = (a + b)%nat.
Proof. intros a b x y. cbn [cells_size csize]. lia. Qed.
Lemma cs_mapC8U2 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.
Lemma prstep_stepsU2 : forall (d1 d2 : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _). destruct d1; reflexivity. Qed.
Lemma set_pc_set_pcU2 : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.
Lemma set_pc_progU2 : forall (v : vmc) x, mv_prog (set_pc v x) = mv_prog v.
Proof. intros v x. destruct v; reflexivity. Qed.

 
Lemma rc_exitU2 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? rcv mod 2^64) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv.
Proof.
  intros rcv R. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR.
  destruct (Z.eqb_spec rcv 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcv mod 2^64).
  { pose proof (Z.mod_pos_bound rcv (2^64) ltac:(lia)) as B. pose proof (Z.div_mod rcv (2^64) ltac:(lia)) as D.
    set (q := rcv / 2^64) in *. set (r := rcv mod 2^64) in *. clearbody q r. lia. }
  apply Z.ltb_lt in P. rewrite P. reflexivity.
Qed.
Lemma mod64_zeroU2 : forall r, -2^31 <= r < 2^31 -> r mod 2^64 = 0 -> r = 0.
Proof.
  intros r R E. pose proof (Z.div_mod r (2^64) ltac:(lia)) as D. rewrite E in D.
  set (q := r / 2^64) in *. clearbody q. lia.
Qed.
Lemma rc_rangeU2 : forall rcv, 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv <= 2.
Proof. intros rcv. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (rcv =? 0); lia. Qed.

 
Local Ltac liU2 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32U2].
Local Ltac luU2 H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

Section Arm2SU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_TSYS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LawTsysSU.LR_TSYS_lawSU librep.
   
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
   
  Hypothesis KILL_SU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv
                         librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z2S : zstepS 2%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK2S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep
                      zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 2%N.
  Hypothesis BKK2S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep
                       zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 2%N.
   
  Hypothesis ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_libDUE.
   
  Hypothesis STAGE : stage_sitePSU_stmt librep hp.
  Hypothesis NOTE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.note_siteGSU_stmt.
  Hypothesis REPORT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.report_siteGPSU.report_siteGPSU_stmt.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.keep_siteOSU_stmt
                      gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
   
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.keep_capSU.keep_viewSU librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

   
  Lemma keep_depthU2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= 20592.
  Proof using GZS_LE.
    pose proof GZS_LE as G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S in G.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.HPUT_DEPTH_SU.
    assert (CK : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.KILL_STACK_SU <=? 20480) = true) by (vm_compute; reflexivity).
    apply Z.leb_le in CK.
    lazymatch goal with |- Z.max ?z _ <= _ => assert (CZ : (z <=? 20592) = true) by (vm_compute; reflexivity) end.
    apply Z.leb_le in CZ. lia.
  Qed.

   
   
   
  Lemma su2_tailU : forall (F : actxSU) (d : DS) (m : mem) (sv : list word) (D : DS) (st : PState) (mJ : mem) (c : vmc)
      (n two used rcv dl ao : Z) (out : list Z) (w80 : word) (l0 l1 l2 : list byte) (k : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d D -> 0 <= k <= 5 -> dinv D ->
    MemInvSUc librep hp F D st mJ c ->
    rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME) [CB 80 l0] -> rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME + 80) [C8 w80] ->
    rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME + 88) [CB 40 l1] ->
    rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 dl)] ->
    rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME + 136) [CB 112 l2] ->
    rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m mJ -> frm0 fc ->
    rw_cells psegsUS mJ (PDSL_STATICS + 16) [C8 (Z_to_bv 64 ao)] -> bytes_at psegsUS mJ ao (to_bytes out) ->
    16 <= ao -> ao + 16384 <= ATOP -> (ao + 16384 <= AddrUS.img_lo \/ AddrUS.img_hi <= ao) ->
    zlength out <= 16384 -> Forall (fun b => 0 <= b < 256) out -> (rcv = 0 -> dl = zlength out) -> 0 <= dl <= 16384 ->
    -2^31 <= rcv < 2^31 -> 0 <= n <= 8192 -> 0 <= used < 2^64 -> (two = 0 \/ two = 1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    implM psegsUS
      (bindD (znote ps_so set_so_ps (unc_lineU2 two n used rcv))
         (fun _ => bindD (if ((rcv =? Z_OK) && (dl <=? Z.of_N SC_OUT))%bool
                          then bindD (zreport ps_so set_so_ps (s"  out") rcv out)
                                     (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD raw_malloc raw_free K_RAW out)
                          else ret tt)
                   (fun _ => ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv))) D) st
      (arm_postSU librep hp F 2%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 n) x10 x11 x12 x13 (Z_to_bv 64 used) x15 x16 x17
               (Z_to_bv 64 rcv) (Z_to_bv 64 two) (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU2_J) fc None mJ (seg_rom psegsUS)).
  Proof.
    intros until fc. intros AOK ROOM LSV MFD K05 DID MCJ L0J W80J L1J DLJ L2J SVJ PRJ FCJ AOJ OUTJ AO16 AOT AOI OLEN OBYT EDL DLR RCR NR UR TWO LOCJ.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (@su2_img_lo rc) as IMH.
    pose proof su2_statics_img as (STL & STH).
    pose proof su2_stdout_img as (SOF1 & SOF2 & SOB1 & SOB2).
    pose proof su2_statics_stdout as (SSF & SSB).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; clear; lia).
    assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8U2, LSV; reflexivity).
    pose proof (Z.mod_pos_bound rcv (2^64) ltac:(clear; lia)) as RZB.
    assert (NV : forall a, SPD <= a < ac_sp F -> ~ winVSU F a).
    { intros a Ha X. unfold winVSU, SU_V_OFF in X. clear - Ha X ESPD. unfold SU_DS_FRAME in *. lia. }
    assert (SPB : 0 <= SPD <= 2^64) by (clear - ALO ALS AL AAB AB47 ESPD; unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *; lia).
    assert (VND : (SU_VNOTE_DEPTH <=? 20592) = true) by (vm_compute; reflexivity). apply Z.leb_le in VND.
    pose proof keep_depthU2 as KDP.
    assert (PCD : d_pc D <= d_fe D) by (pose proof (mf_pc _ _ _ MFD) as Q1; pose proof (mf_fe _ _ _ MFD) as Q2; clear - Q1 Q2; lia).
    assert (OBD : d_out_bytes D + 239 * 3 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as Q. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - Q RM3 K05. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su2_s9.
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD D st mJ c ZF_uncompress_two (unc_lineU2 two n used rcv)
                [PA_i two; PA_lu n; PA_lu used; PA_i rcv] SU2_FMT [] []);
        [ exact AOK | exact MCJ
        | apply rw_cells_nilU2; exact SPB
        | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
        | unfold SPD, SU_DS_FRAME; clear - A16; lia
        | apply Z.le_refl
        | unfold ARM_STACK_SU in *; clear - ALS VND; lia
        | cbn [u64s map app]; apply bytes_at_nil; exact SPB
        | vm_compute; reflexivity
        | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app];
          assert (TWR : -2^31 <= two < 2^31) by (clear - TWO; lia);
          split; [liU2 TWR|]; split; [luU2 NR|]; split; [luU2 UR|]; split; [liU2 RCR| exact I]
        | unfold unc_lineU2, nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zlines12.zline_uncompress;
          clear - TWO NR UR RCR; lia
        | vm_compute; reflexivity
        | apply unc_lineU2_len
        | apply unc_lineU2_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME in *; clear - ESPD; lia
        | clear - OBD; lia
        | exact FCJ ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6 & MC6
                     & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6.
    rewrite (ret_pc_even SU2_RET_NOTE) by (unfold SU2_RET_NOTE; cbn; clear; lia).
    set (ln1 := unc_lineU2 two n used rcv) in *.
    assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; apply unc_lineU2_len).
    assert (MF6 : mf 1 D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true ln1 D))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PCD]).
    set (D6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true ln1 D) in *.
     
    assert (L06 : rw_cells psegsUS m6 SPD [CB 80 l0]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) mJ m6);
        [exact L0J| exact PR6| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
    assert (W806 : rw_cells psegsUS m6 (SPD + 80) [C8 w80]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) mJ m6);
        [exact W80J| exact PR6| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
    assert (L16 : rw_cells psegsUS m6 (SPD + 88) [CB 40 l1]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) mJ m6);
        [exact L1J| exact PR6| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
    assert (DL6 : rw_cells psegsUS m6 (SPD + 128) [C8 (Z_to_bv 64 dl)]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) mJ m6);
        [exact DLJ| exact PR6| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
    assert (L26 : rw_cells psegsUS m6 (SPD + 136) [CB 112 l2]).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) mJ m6);
        [exact L2J| exact PR6| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
    assert (SV6 : rw_cells psegsUS m6 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) mJ m6);
        [exact SVJ| exact PR6| unfold SPD, SU_DS_SAVES_OFF; clear; lia| rewrite CSV; clear - ESPD AAB AB47; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. rewrite CSV in Ha. clear - Ha ESPD. unfold SU_DS_SAVES_OFF, SU_DS_FRAME in *. lia. }
    assert (AO6 : rw_cells psegsUS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 ao)]).
    { eapply rw_cells_transport; [exact AOJ| exact MU6| exact WM6|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.noteW_GSU. cbn.
      clear - ALO ALS AL AH IMH STL STH ESPD SSF SSB. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    assert (OUT6 : bytes_at psegsUS m6 ao (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTJ| exact MU6|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.noteW_GSU.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes. cbn [disjoint_from fst snd].
      unfold zlength in OLEN. clear - AO16 AOT AOI OLEN ALO ALS AL AH IMH ESPD SOF1 SOF2 SOB1 SOB2. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & _ & _ & _).
    assert (PR06 : presSU F (winArmSU F) m m6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRJ|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.presSU_weakenO; [| exact PR6]. intros a Ha. left. exact Ha. }
    assert (LB6 : rw_cells psegsUS m6 SPD ([] ++ [CB 80 l0; C8 w80; CB 40 l1; C8 (Z_to_bv 64 dl); CB 112 l2] ++ [])).
    { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact L06|]. cbn [cells_size csize].
      replace (SPD + Z.of_nat 80) with (SPD + 80) by (clear; lia). apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact W806|].
      cbn [cells_size csize]. replace (SPD + 80 + Z.of_nat 8) with (SPD + 88) by (clear; lia).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact L16|]. cbn [cells_size csize].
      replace (SPD + 88 + Z.of_nat 40) with (SPD + 128) by (clear; lia). apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact DL6|].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by (clear; lia). exact L26. }
    pose proof (rw_cells_merge psegsUS m6 _ [] _ [] LB6) as LB6'. cbn [app cells_size csize Nat.add] in LB6'.
     
    rewrite <- (Z_to_bv_mod64 rcv).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su2_s10 _ SPD (rcv mod 2^64) dl ao m6 FR6 fc6).
    { clear - ALO ALS AL IMH. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    { clear - AAB AB47. unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. lia. }
    { clear - A16. unfold SPD, SU_DS_FRAME in *. Z.div_mod_to_equations. lia. }
    { exact MEMI6. }
    { exact RZB. }
    { clear - DLR. lia. }
    { clear - AO16 AOT AH. lia. }
    { exact DL6. }
    { rewrite su2_aa16_st. exact AO6. }
    -  
      intros RNZ.
      assert (RNZ' : rcv <> 0) by (intros E; apply RNZ; rewrite E; reflexivity).
      apply evt_done.
      replace ((rcv =? Z_OK) && (dl <=? Z.of_N SC_OUT))%bool with false
        by (unfold Z_OK; rewrite (proj2 (Z.eqb_neq rcv 0) RNZ'); reflexivity).
      apply implMD_ret_bindU2. apply implMD_ret.
      eapply (su2_s13 _ (rcv mod 2^64) m6 FR6 fc6); [exact RZB|].
      apply evt_done.
      rewrite (rc_exitU2 rcv RCR).
      assert (MF06 : mf (k + 1) d D6) by (eapply mf_trans; [exact MFD| exact MF6| clear - K05; lia| clear; lia]).
      assert (AF6 : arm_frame d D6) by (eapply mf_arm_frame; [exact MF06| clear - K05; unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      unfold arm_postSU. cbv beta iota.
      do 27 eexists. exists FR6, fc6, m6. eexists.
      split; [reflexivity|].
      split; [exact FC6|].
      split; [apply rc_rangeU2|].
      split; [eexists; exact MC6|].
      split; [exact SV6|].
      split; [exact LB6'|].
      split; [exact PR06|].
      exact AF6.
    -  
      intros _ GT. exfalso. clear - GT DLR. lia.
    -  
      intros R0 DLE.
      pose proof (mod64_zeroU2 rcv RCR R0) as ->.
      specialize (EDL eq_refl). subst dl.
      apply evt_done.
      replace ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool with true
        by (unfold Z_OK; cbn [Z.eqb andb]; symmetry; apply Z.leb_le; change (Z.of_N SC_OUT) with 16384; clear - OLEN; lia).
      assert (PC6 : d_pc D6 <= d_fe D6) by (pose proof (mf_pc _ _ _ MF6) as Q1; pose proof (mf_fe _ _ _ MF6) as Q2; clear - Q1 Q2 PCD; lia).
      assert (OB6 : d_out_bytes D6 + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF6) as Q. clear - Q OBD. lia. }
      assert (OBD' : d_out_bytes D + 239 < 2^63) by (clear - OBD; lia).
      assert (DI6 : dinv D6) by (subst D6; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| exact OBD'| exact DID]).
      apply implMD_bind_assocU2.
      eapply implMD_bind.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD D6 st6 m6 _ (s"  out") out SU2_RFMT ao 0 []);
          [ exact AOK | exact MC6
          | apply rw_cells_nilU2; exact SPB
          | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | unfold ARM_STACK_SU in *; clear - ALS VND; lia
          | vm_compute; reflexivity
          | cbn; clear; lia
          | clear; lia
          | exact OBYT
          | unfold u8ro, F_fmt_fp_lib.zb; exact OUT6
          | clear - AO16; lia
          | clear - AOT AH OLEN; lia
          | exact OB6
          | exact FC6 ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (n0 & n1 & n2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & n3 & n4 & n5 & n6 & FR7 & fc7 & m7 & -> & FC7 & Ed7 & MC7
                       & FRc7 & PR7 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7.
      rewrite (ret_pc_even SU2_RET_REP) by (unfold SU2_RET_REP; cbn; clear; lia).
      set (l2r := firstn 239 (report_line (s"  out") 0 out)) in *.
      assert (LL2 : zlength l2r <= 239) by (subst l2r; unfold zlength; rewrite length_firstn; clear; lia).
      assert (MF7 : mf 1 D6 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2r D6))
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [exact LL2| exact PC6]).
      assert (DI7 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2r D6))
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
      set (D7 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2r D6) in *.
      assert (PC7 : d_pc D7 <= d_fe D7) by (pose proof (mf_pc _ _ _ MF7) as Q1; pose proof (mf_fe _ _ _ MF7) as Q2; clear - Q1 Q2 PC6; lia).
       
      assert (L07 : rw_cells psegsUS m7 SPD [CB 80 l0]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m6 m7);
          [exact L06| exact PR7| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (W807 : rw_cells psegsUS m7 (SPD + 80) [C8 w80]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m6 m7);
          [exact W806| exact PR7| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (L17 : rw_cells psegsUS m7 (SPD + 88) [CB 40 l1]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m6 m7);
          [exact L16| exact PR7| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (DL7 : rw_cells psegsUS m7 (SPD + 128) [C8 (Z_to_bv 64 (zlength out))]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m6 m7);
          [exact DL6| exact PR7| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (L27 : rw_cells psegsUS m7 (SPD + 136) [CB 112 l2]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m6 m7);
          [exact L26| exact PR7| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (SV7 : rw_cells psegsUS m7 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m6 m7);
          [exact SV6| exact PR7| unfold SPD, SU_DS_SAVES_OFF; clear; lia| rewrite CSV; clear - ESPD AAB AB47; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. rewrite CSV in Ha. clear - Ha ESPD. unfold SU_DS_SAVES_OFF, SU_DS_FRAME in *. lia. }
      assert (AO7 : rw_cells psegsUS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 ao)]).
      { eapply rw_cells_transport; [exact AO6| exact MU7| exact WM7|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.noteW_GSU. cbn.
        clear - ALO ALS AL AH IMH STL STH ESPD SSF SSB. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
      assert (OUT7 : bytes_at psegsUS m7 ao (to_bytes out)).
      { eapply bytes_at_transport; [exact OUT6| exact MU7|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.noteW_GSU.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes. cbn [disjoint_from fst snd].
        unfold zlength in OLEN. clear - AO16 AOT AOI OLEN ALO ALS AL AH IMH ESPD SOF1 SOF2 SOB1 SOB2. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
      pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & _ & _ & _).
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su2_s11 _ SPD (zlength out) ao m7 FR7 fc7);
        [ clear - ALO ALS AL IMH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia
        | clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; Z.div_mod_to_equations; lia
        | exact MEMI7 | clear - OLEN; unfold zlength in *; lia | clear - AO16 AOT AH; lia | exact DL7 | rewrite su2_aa16_st; exact AO7 |].
      apply evt_done.
       
      destruct (proj1 (MemInvSUc_NL librep hp F D7 st7 m7 _) MC7) as (LA7 & LBL7 & NL7 & LR7).
      pose proof NL7 as (_ & _ & _ & _ & SCR7 & HP7 & _).
      pose proof SCR7 as (_ & _ & _ & _ & LA0' & pp1 & pp2 & pp3 & pp4 & A1' & A2' & A3' & A4' & _ & _ & _ & ELA7 & SCC7 & _ & _ & _).
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC7) as [_ SCC72]. cbn [cells_size csize Nat.add] in SCC72.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC72) as [SO7' _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO7' by (clear; lia).
      assert (IN2L7 : In (pp2, A2', 16400) (ac_lb F ++ LA7 ++ LBL7)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; right; right; left; reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN2L7) as (X1 & X2 & X3 & X4 & X5).
      cbn in X1, X2, X3, X4, X5.
      assert (EA2 : A2' + 16 = ao).
      { apply (rw_cells_C8_lit_eqU2 _ _ _ _ SO7' AO7); clear - X1 X4 AO16 AOT AH; lia. }
      eapply implMD_bind.
      { eapply (KEEP KILL_SU HPUT_SU KEEPFILE LR_FRAME F SPD [] D7 st7 m7 _ LA7 LBL7 K_RAW out ao (pp2, A2', 16400));
          [ exact AOK
          | exact NL7 | exact LR7
          | apply rw_cells_nilU2; exact SPB
          | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | unfold ARM_STACK_SU in *; clear - ALS KDP; lia
          | exact DI7 | exact PC7
          | left; reflexivity
          | exact OBYT
          | clear - OLEN; unfold zlength in *; lia
          | exact OUT7 | exact IN2L7
          | cbn [blk_addr blk_size fst snd]; clear - EA2; lia
          | cbn [blk_addr blk_size fst snd]; clear - EA2 OLEN; unfold zlength in *; lia
          | unfold SU2_RET_KEEP; rewrite unsigned_lit by (cbn; clear; lia); cbn; reflexivity
          | exact FC7
          | apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LocalePresSU.LOCALE_OK_presSU F _ _ _ PR7);
            apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LocalePresSU.LOCALE_OK_presSU F _ _ _ PR06); exact LOCJ
          | pose proof (mf_alloc_n _ _ _ MFD) as Q1; pose proof (mf_alloc_n _ _ _ MF6) as Q2; pose proof (mf_alloc_n _ _ _ MF7) as Q3;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - Q1 Q2 Q3 K05 RM2; lia ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (ra8 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR8 & fc8 & m8 & c8 & -> & FC8
                       & MC8 & FRc8 & PR8 & DI8 & MF8).
      cbn [snd] in MC8, DI8, MF8.
      apply implMD_ret.
      rewrite (ret_pc_even SU2_RET_KEEP) by (unfold SU2_RET_KEEP; cbn; clear; lia).
       
      eapply su2_s12.
      eapply (su2_s13 _ (0 mod 2^64) m8 FR8 fc8); [clear; lia|].
      apply evt_done.
      rewrite (rc_exitU2 0 ltac:(clear; lia)).
       
      assert (L08 : rw_cells psegsUS m8 SPD [CB 80 l0]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m7 m8);
          [exact L07| exact PR8| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (W808 : rw_cells psegsUS m8 (SPD + 80) [C8 w80]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m7 m8);
          [exact W807| exact PR8| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (L18 : rw_cells psegsUS m8 (SPD + 88) [CB 40 l1]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m7 m8);
          [exact L17| exact PR8| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (DL8 : rw_cells psegsUS m8 (SPD + 128) [C8 (Z_to_bv 64 (zlength out))]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m7 m8);
          [exact DL7| exact PR8| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (L28 : rw_cells psegsUS m8 (SPD + 136) [CB 112 l2]).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m7 m8);
          [exact L27| exact PR8| unfold SPD; clear; lia| cbn; clear - ESPD AAB AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. clear - Ha ESPD. unfold SU_DS_FRAME in *. lia. }
      assert (SV8 : rw_cells psegsUS m8 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winVSU F) m7 m8);
          [exact SV7| exact PR8| unfold SPD, SU_DS_SAVES_OFF; clear; lia| rewrite CSV; clear - ESPD AAB AB47; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. rewrite CSV in Ha. clear - Ha ESPD. unfold SU_DS_SAVES_OFF, SU_DS_FRAME in *. lia. }
      assert (LB8 : rw_cells psegsUS m8 SPD ([] ++ [CB 80 l0; C8 w80; CB 40 l1; C8 (Z_to_bv 64 (zlength out)); CB 112 l2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact L08|]. cbn [cells_size csize].
        replace (SPD + Z.of_nat 80) with (SPD + 80) by (clear; lia). apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact W808|].
        cbn [cells_size csize]. replace (SPD + 80 + Z.of_nat 8) with (SPD + 88) by (clear; lia).
        apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact L18|]. cbn [cells_size csize].
        replace (SPD + 88 + Z.of_nat 40) with (SPD + 128) by (clear; lia). apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact DL8|].
        cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by (clear; lia). exact L28. }
      pose proof (rw_cells_merge psegsUS m8 _ [] _ [] LB8) as LB8'. cbn [app cells_size csize Nat.add] in LB8'.
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR06|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.presSU_weakenO; [| exact PR7]. intros a Ha. left. exact Ha.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.presSU_weakenO; [| exact PR8]. intros a Ha. left. exact Ha. }
      assert (MF08 : mf (k + 1 + 1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S) d d8).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MFD| exact MF6| clear - K05; lia| clear; lia]| exact MF7| clear - K05; lia| clear; lia]
                         | exact MF8| clear - K05; lia| gzt; clear; lia]. }
      assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| gzt; clear - K05; unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      unfold arm_postSU. cbv beta iota.
      do 27 eexists. exists FR8, fc8, m8. eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [apply rc_rangeU2|].
      split; [exists c8; exact MC8|].
      split; [exact SV8|].
      split; [exact LB8'|].
      split; [exact PR08|].
      exact AF8.
  Qed.

   
  

   
  Lemma su2_branchesU :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (s2 : word)
      (s3 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : @suactx_ok rc F)
      (ROOM : arm_room d)
      (LSV : length sv = 13%nat)
      (LOC0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP)),
    let SPD : Z := ac_sp F - SU_DS_FRAME in
    forall (FC : frm0 fc)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : @ATOP rc <= ac_lo F)
      (ALS : ac_lo F + ARM_STACK_SU <= SPD)
      (AAB : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (RM2 : @d_alloc_n bptr zt zobj d + ARM_TICKS_MAX < 2 ^ 31),
    let l0 : list byte := @firstn byte 80 loc in
    let l1 : list byte := @firstn byte 40 (@skipn byte 8 (@skipn byte 80 loc)) in
    let l2 : list byte := @firstn byte 112 (@skipn byte 8 (@skipn byte 40 (@skipn byte 8 (@skipn byte 80 loc)))) in
    forall (CSV : Z.of_nat (cells_size (@map word cell C8 sv)) = 104)
      (A1 : Z)
      (A2 : Z)
      (Y1 : 0 < A1)
      (Y4 : A1 + 8208 <= @ATOP rc)
      (Y5 : A1 + 8208 <= AddrUS.img_lo \/ AddrUS.img_hi <= A1)
      (Z1 : 0 < A2)
      (Z4 : A2 + 16400 <= @ATOP rc)
      (Z5 : A2 + 16400 <= AddrUS.img_lo \/ AddrUS.img_hi <= A2)
      (inb : list Z)
      (d3 : DS)
      (y5 : word)
      (y6 : word)
      (y7 : word)
      (z16 : word)
      (z17 : word)
      (z28 : word)
      (z29 : word)
      (z30 : word)
      (z31 : word)
      (c4 : vmc)
      (IBY : @Forall Z (fun b : Z => 0 <= b < 256) inb)
      (NINR : 0 <= @zlength Z inb <= 8192),
    let P3 : list byte := to_bytes (@d_prog bptr zt zobj d3) in
    forall (w14 : word)
      (w15 : word),
    let u16p : Z := H_u16.u16_pc c4 P3 in
    let bnd : Z := H_bounded.bounded_val c4 P3 16384 in
    forall (OCV : Z.of_N (A26D.boundedD SC_OUT d3).1 = bnd),
    let d4 : DS := (A26D.boundedD SC_OUT d3).2 in
    forall (CAPR : 0 <= bnd <= 16384),
    let P4 : list byte := to_bytes (@d_prog bptr zt zobj d4) in
    forall (wb : bool)
      (d5 : DS),
    let c5 : vmc := dsl_flag_spec_r2.flag_vmc (set_pc c4 u16p) P4 in
    forall (DI5 : dinv d5)
      (y71 : word)
      (y711 : word)
      (y712 : word)
      (y713 : word)
      (m7 : mem)
      (MI7 : mem_inv psegsUS m7)
      (SIN7 : rw_cells psegsUS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))])
      (SOUT7 : rw_cells psegsUS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
      (LA7 : list block)
      (LBL7 : list block)
      (V7m : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c5)
      (REL7m : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF7m : @vm_wf zt zobj d5)
      (CH7 : arena_chain psegsUS m7 (mv_arena c5) (@d_arena bptr zt zobj d5) LA7)
      (HP7 : @RHEAP rc st (ac_lb F ++ LA7 ++ LBL7) m7)
      (C6B7 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (MC7 : MemInvSUc librep hp F d5 st m7 c5)
      (SO7 : stdout_file m7 (ps_so st))
      (PAY7 : bytes_at psegsUS m7 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d5)))
      (CFG7 : bytes_at psegsUS m7 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d5)))
      (IB17 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB27 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d5) <= ac_pay F)
      (IB37 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR7 : rw_cells psegsUS m7 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))])
      (UP7 : stdout_ptr_cells m7)
      (UR7 : prelro_cells0 m7)
      (SYS7 : TrampSysStmtSU.sys_cells m7 (zt_sys (@d_t bptr zt zobj d5)))
      (SB7 : sbufs_cellsSU m7)
      (MEMI7 : mem_inv psegsUS m7)
      (AUX7 : @rauxv_ok rc m7 (ac_ab F))
      (GZB7 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g)
      (TIN7 : zt_in_ok (@d_t bptr zt zobj d5) = true)
      (TOUT7 : zt_out_ok (@d_t bptr zt zobj d5) = true)
      (T37 : zt_dict_ok (@d_t bptr zt zobj d5) = true)
      (T47 : zt_win_ok (@d_t bptr zt zobj d5) = true)
      (LA07 : list block)
      (q1 : bptr)
      (q2 : bptr)
      (q3 : bptr)
      (q4 : bptr)
      (B3 : Z)
      (B4 : Z)
      (k1 : list byte)
      (k2 : list byte)
      (k3 : list byte)
      (K1 : rw_cells psegsUS m7 (A1 + 16) [CB 8192 k1])
      (ELA7 : LA7 = LA07 ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, A2, 16400); (q1, A1, 8208)])
      (SCC7 : rw_cells psegsUS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))])
      (K3 : rw_cells psegsUS m7 (B3 + 16) [CB 32768 k3])
      (IN1L7 : @In (bptr * Z * Z) (q1, A1, 8208) (ac_lb F ++ LA7 ++ LBL7))
      (IN2L7 : @In (bptr * Z * Z) (q2, A2, 16400) (ac_lb F ++ LA7 ++ LBL7))
      (IN3L7 : @In (bptr * Z * Z) (q3, B3, 32784) (ac_lb F ++ LA7 ++ LBL7))
      (X31 : 0 < B3)
      (X34 : B3 + 32784 <= @ATOP rc)
      (X35 : B3 + 32784 <= AddrUS.img_lo \/ AddrUS.img_hi <= B3)
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (D23 : B3 + 32784 <= A2 \/ A2 + 16400 <= B3)
      (INB7 : bytes_at psegsUS m7 (A1 + 16) (to_bytes inb))
      (PAD7 : bytes_at psegsUS m7 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0]))
      (nr : nat)
      (NRZ : Z.of_nat nr = 16384 - bnd)
      (DSTlo : rw_cells psegsUS m7 (A2 + 16) [CB (Z.to_nat bnd) (@firstn byte (Z.to_nat bnd) k2)])
      (DSThi : rw_cells psegsUS m7 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat bnd) (@firstn byte (Z.to_nat bnd) k2)])) [CB nr (@firstn byte nr (@skipn byte (Z.to_nat bnd) k2))])
      (D128_7 : rw_cells psegsUS m7 (SPD + 128) [C8 (Z_to_bv 64 bnd)])
      (D80_7 : rw_cells psegsUS m7 (SPD + 80) [C8 (Z_to_bv 64 (@zlength Z inb))])
      (FL0_7 : rw_cells psegsUS m7 SPD [CB 80 l0])
      (FL1_7 : rw_cells psegsUS m7 (SPD + 88) [CB 40 l1])
      (FL2_7 : rw_cells psegsUS m7 (SPD + 136) [CB 112 l2])
      (SV7 : rw_cells psegsUS m7 (SPD + SU_DS_SAVES_OFF) (@map word cell C8 sv))
      (PRA7 : presSU F (winArmSU F) m m7)
      (MF05 : mf 0 d d5)
      (ALN5 : @d_alloc_n bptr zt zobj d <= @d_alloc_n bptr zt zobj d5 <= @d_alloc_n bptr zt zobj d + 0)
      (PC5 : @d_pc bptr zt zobj d5 <= @d_fe bptr zt zobj d5),
    let S2 : list (Z * Z) := [(A2 + 16, A2 + 16 + 16384)] in
    forall (SI2 : PA_minv.scr_ivs LA7 S2)
      (STlo7c : stk psegsUS m7 (ac_lo F) SPD)
      (STh7 : stk psegsUS m7 SPD (ac_sp F)),
    let LZ : list ZHooksD.zev := @ZHooksSFacts.zlog bptr (Z * list Z * Z * Z) ZHooksD.req_zc ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => @InflateHead.uncompress2_hm ivar_16 ZHooksD.zghost hk bnd inb (@zlength Z inb)) d5 in
    let e2 : Z := if ZHooksS.has_deny LZ then DslZlibS.ENOMEM else zt_errno (@d_t bptr zt zobj d5) in
    forall (ZF1 : zt_in_ok (zt_set_errno (@d_t bptr zt zobj d5) e2) = zt_in_ok (@d_t bptr zt zobj d5))
      (ZF2 : zt_out_ok (zt_set_errno (@d_t bptr zt zobj d5) e2) = zt_out_ok (@d_t bptr zt zobj d5))
      (ZF3 : zt_dict_ok (zt_set_errno (@d_t bptr zt zobj d5) e2) = zt_dict_ok (@d_t bptr zt zobj d5))
      (ZF4 : zt_win_ok (zt_set_errno (@d_t bptr zt zobj d5) e2) = zt_win_ok (@d_t bptr zt zobj d5))
      (ZF5 : zt_sys (zt_set_errno (@d_t bptr zt zobj d5) e2) = zt_sys (@d_t bptr zt zobj d5))
      (ZF6 : zt_errno (zt_set_errno (@d_t bptr zt zobj d5) e2) = e2)
      (LR7' : librep m7 (@sd_t bptr zt zobj d5 (zt_set_errno (@d_t bptr zt zobj d5) e2)) (pws c5) LA7 LBL7),
    evt psegsUS (fun ms' : machine_state => @implM PState psegsUS (Z * DS) ((' (rc0, out, dlen', slen') <- @ZHooksS.zliftZC PState bptr raw_malloc raw_free (Z * list Z * Z * Z) ZHooksD.req_zc ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => @InflateHead.uncompress2_hm ivar_16 ZHooksD.zghost hk (Z.of_N (A26D.boundedD SC_OUT d3).1) inb (@zlength Z inb));; @znote PState bptr ps_so set_so_ps (s "uncompress two=" ++ sdecZ (if wb then 1 else 0) ++ s " in=" ++ udecZ (@zlength Z inb) ++ s " used=" ++ udecZ (if wb then slen' else @zlength Z inb) ++ s " rc=" ++ sdecZ rc0 ++ nl);;; (if (rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then @zreport PState bptr ps_so set_so_ps (s "  out") rc0 out;;; @ZArmsD.keepD PState bptr raw_malloc raw_free K_RAW out else @ret PState bptr zt zobj () ());;; @ret PState bptr zt zobj Z (ZArmsD.rc_okZ rc0)) d5) st (@arm_postSU rc librep hp F 2 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR y71 (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (@zlength Z inb)) (Z_to_bv 64 (Z.b2z wb)) y711 y712 y713 w14 w15 z16 z17 s2 s3 (Z_to_bv 64 SU2_AA) s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (Z_to_bv 64 SU2_RET_FLAG) fc (@None word) m7 (seg_rom psegsUS)).
  Proof.
    intros F d st s2 s3 s5 s6 s7 s8 s9 s10 s11 sv loc FR fc m AOK ROOM LSV LOC0 SPD FC A16 ALO ALS AAB AB47 RM2 l0 l1 l2 CSV A1 A2 Y1 Y4 Y5 Z1 Z4 Z5 inb d3 y5 y6 y7 z16 z17 z28 z29 z30 z31 c4 IBY NINR P3 w14 w15 u16p bnd OCV d4 CAPR P4 wb d5 c5 DI5 y71 y711 y712 y713 m7 MI7 SIN7 SOUT7 LA7 LBL7 V7m REL7m WF7m CH7 HP7 C6B7 MC7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 SYS7 SB7 MEMI7 AUX7 GZB7 TIN7 TOUT7 T37 T47 LA07 q1 q2 q3 q4 B3 B4 k1 k2 k3 K1 ELA7 SCC7 K3 IN1L7 IN2L7 IN3L7 X31 X34 X35 D12 D23 INB7 PAD7 nr NRZ DSTlo DSThi D128_7 D80_7 FL0_7 FL1_7 FL2_7 SV7 PRA7 MF05 ALN5 PC5 S2 SI2 STlo7c STh7 LZ e2 ZF1 ZF2 ZF3 ZF4 ZF5 ZF6 LR7'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (@su2_img_lo rc) as IMH. pose proof su2_statics_img as (STL & STH). pose proof su2_paef_img as (PAL & PAH).
    pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AEF7 & _).
    pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G7L).
    lazymatch type of G7L with _ /\ _ => destruct G7L as [_ ASTRm7] | _ => clear G7L end. clear MC7.
     
    eapply (su2_s5 _ SPD (A1 + 16) (A2 + 16) (Z.b2z wb) m7 FR fc).
    { clear - ALO ALS AL IMH. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    { clear - AAB AB47. unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. lia. }
    { exact MI7. }
    { clear - Y1 Y4 AH. lia. }
    { clear - Z1 Z4 AH. lia. }
    { destruct wb; cbn; clear; lia. }
    { rewrite su2_aa8_st. exact SIN7. }
    { rewrite su2_aa16_st. exact SOUT7. }
    -  
      intros FV0. destruct wb; [cbn in FV0; discriminate|]. cbn [Z.b2z].
      eapply su2_s8.
      apply evt_done.
      rewrite OCV.
      eapply implMD_bind with (Q1 := fun r st' ms' =>
        let '(res3, slen') := fst r in let '(rcv, out, dlen') := res3 in
        exists d1, snd r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix LZ d1
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_postu_e d5 st (ac_lb F ++ LA7 ++ LBL7) m7
               (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny LZ)
               (ac_lo F) (ac_ab F) (A2 + 16) bnd (SPD + 128) 0
               (Z_to_bv 64 SU2_RET_UNC) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) s2 (Z_to_bv 64 0) (Z_to_bv 64 SU2_AA) s5 s6 s7 s8 s9 s10 s11
               rcv out dlen' slen' d1 st' ms').
      { pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zliftZC_implM_of PState bptr raw_malloc raw_free) as ZOF.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zliftZC_implM_of_stmt in ZOF.
        apply ZOF. clear ZOF.
        eapply implM_mono.
        - eapply ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_uncompress_e ZC) d5 st (ac_lb F ++ LA7 ++ LBL7) m7
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (SPD + 128) (A1 + 16) bnd inb (firstn (Z.to_nat bnd) k2) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))));
            rewrite ?unsigned_lit by (clear - ALO ALS AL AAB AB47 A16; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia);
            first [ exact UR7 | exact PAD7 | exact HP7 | exact AEF7 | exact ERR7 | exact C6B7 | exact AUX7 | exact MEMI7 | exact STlo7c | exact ALO
                  | exact FC | exact INB7 | exact IBY | exact DSTlo | exact D128_7 | exact (vw_sched32 _ WF7m) | exact (vw_cfg _ WF7m)
                  | exact (proj1 (vw_alloc_n _ WF7m)) | exact AB47 | reflexivity | idtac ].
          all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_STACK_U; clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia).
          all: try (clear - A16; unfold SPD, SU_DS_FRAME in *; Z.div_mod_to_equations; lia).
          all: try (unfold SU2_RET_UNC; rewrite unsigned_lit by (cbn; clear; lia); cbn; reflexivity).
          all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_TICKS, ARM_TICKS_MAX in *; clear - ALN5 RM2; lia).
          all: try (clear - NINR; lia). all: try (clear - Y1; lia). all: try (clear - CAPR; lia). all: try (clear - Z1; lia).
          all: try (right; right; exists (q1, A1, 8208); split; [exact IN1L7| cbn; clear - NINR; lia]).
          all: try (right; right; exists (q2, A2, 16400); split; [exact IN2L7| cbn; clear - CAPR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO ALS AL; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (clear - D12 NINR CAPR; lia).
          all: try (right; clear - Z4 AL ALO ALS CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (right; clear - Y4 AL ALO ALS NINR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (left; clear - Z4 AL ALO ALS CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (left; clear - Y4 AL ALO ALS NINR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (destruct Z5 as [Q|Q]; [left| right]; clear - Q CAPR; lia).
          all: try (destruct Y5 as [Q|Q]; [left| right]; clear - Q NINR; lia).
          all: try (right; clear - IMH AL ALO ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (clear - Z4 AL ALO ALS AAB CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia).
          all: try (clear - Y4 AL ALO ALS AAB NINR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia).
          all: fail "zside1".
        - intros [[[[rcv out] dlen'] slen'] d1] st' ms' PO. cbn [fst snd]. exists d1. split; [reflexivity| exact PO]. }
      cbv beta. intros [[[rcv out] dlen'] slen'] D2 st6 ms6 PQ. cbv beta iota delta [fst snd] in PQ. destruct PQ as (d1 & ED2 & PO).
      cbv beta iota.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_postu_e in PO.
      destruct PO as (w0 & w1 & w2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & w3 & w4 & w5 & w6 & FR8 & fc8 & m8 & junk8 & -> & C6B8 & FC8 & HP8
                      & SO8 & ED1 & TK8 & AEF8 & MI8 & ST8 & ERR8 & AUX8 & OB & OL & DST8 & DLC8 & _ & PR8 & RCR & EDL8 & DLR8 & SLR).
      rewrite ?unsigned_lit in ST8, PR8 by (clear - ALO ALS AL AAB AB47; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia).
      rewrite (ret_pc_even SU2_RET_UNC) by (unfold SU2_RET_UNC; cbn; clear; lia).
      assert (ED2' : D2 = sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)).
      { rewrite ED2. apply zc_fix_formU2. exact ED1. }
      clear ED2. subst D2.
       
      assert (PRX8 : rpres (ac_lb F ++ LA7 ++ LBL7) (ac_sp F - SU_DS_FRAME)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.armX (ac_lo F) (ac_sp F) S2) m7 m8).
      { eapply rpres_weaken; [exact PR8| unfold SPD; clear; lia| intros b Hb; exact Hb|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.armX, S2.
        intros a [X|[X|[[NZ X]|X]]].
        - right. left. exists (A2 + 16, A2 + 16 + 16384). split; [left; reflexivity| cbn; clear - X CAPR; lia].
        - left. left. clear - X ALS. unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *. lia.
        - exfalso. apply NZ. reflexivity.
        - right. right. exact X. }
       
      assert (STh8 : stk psegsUS m8 SPD (ac_sp F)).
      { eapply (stk_rpres_cellU2 _ _ _ m7 m8 SPD (ac_sp F) (SPD + 128)); [exact STh7| exact PR8| clear; lia| exact DLC8| ..].
        all: try (clear; unfold SPD, SU_DS_FRAME in *; lia).
        intros a Ha N1 X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]].
        - clear - X Ha Z4 AL ALO ALS CAPR. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
        - apply N1. exact X.
        - apply NZ. reflexivity.
        - clear - X Ha PAH IMH AL ALO ALS. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (ST8' : stk psegsUS m8 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST8| exact STh8| clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]).
       
      assert (SCC8 : rw_cells psegsUS m8 (PDSL_STATICS + 8)
                       [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.statics_ptrs_R.
        all: try first [exact HP7 | exact SI2 | exact ALO | exact PRX8 | exact SCC7].
        all: try (cbn; clear; lia).
        all: try (clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia). }
      assert (K18 : rw_cells psegsUS m8 (A1 + 16) [CB 8192 k1]).
      { eapply rpres_rw_cells; [exact PR8| exact K1| |].
        - right. right. exists (q1, A1, 8208). split; [exact IN1L7| rewrite cs_CB8192U2; cbn [blk_addr blk_size fst snd]; clear; lia].
        - intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X. rewrite cs_CB8192U2 in Ha.
          destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
            clear - X Ha D12 CAPR Y1 Y4 Y5 AL ALO ALS PAL PAH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (K38 : rw_cells psegsUS m8 (B3 + 16) [CB 32768 k3]).
      { eapply rpres_rw_cells; [exact PR8| exact K3| |].
        - right. right. exists (q3, B3, 32784). split; [exact IN3L7| rewrite cs_CB32768U2; cbn [blk_addr blk_size fst snd]; clear; lia].
        - intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X. rewrite cs_CB32768U2 in Ha.
          destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
            clear - X Ha D23 CAPR X31 X34 X35 AL ALO ALS PAL PAH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (DSThi8 : rw_cells psegsUS m8 (A2 + 16 + bnd)
                         [CB nr (firstn nr (skipn (Z.to_nat bnd) k2))]).
      { replace (A2 + 16 + bnd) with (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat bnd) (firstn (Z.to_nat bnd) k2)]))
          by (cbn [cells_size csize]; clear - CAPR; lia).
        eapply rpres_rw_cells; [exact PR8| exact DSThi| |].
        - right. right. exists (q2, A2, 16400). split; [exact IN2L7| cbn [cells_size csize blk_addr blk_size fst snd]; clear - CAPR NRZ; lia].
        - intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X. cbn [cells_size csize] in Ha.
          destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
            clear - X Ha CAPR NRZ Z1 Z4 Z5 AL ALO ALS PAL PAH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (OUTF8 : rw_cells psegsUS m8 (A2 + 16)
                        [CB 16384 (to_bytes out ++ junk8 ++ firstn nr (skipn (Z.to_nat bnd) k2))]).
      { assert (M3 : rw_cells psegsUS m8 (A2 + 16) ([CB (length out) (to_bytes out); CB (Z.to_nat (bnd - zlength out)) junk8]
                                                     ++ [CB nr (firstn nr (skipn (Z.to_nat bnd) k2))])).
        { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact DST8|].
          assert (SZ : A2 + 16 + Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (bnd - zlength out)) junk8]) = A2 + 16 + bnd).
          { rewrite cs_CB2U2. clear - OB. unfold zlength in *. lia. }
          rewrite SZ. exact DSThi8. }
        cbn [app] in M3. apply rw_cells_merge3U2 in M3.
        replace (length out + (Z.to_nat (bnd - zlength out) + nr))%nat with 16384%nat in M3
          by (transitivity (Z.to_nat 16384); [vm_compute; reflexivity| clear - OB CAPR NRZ; unfold zlength in *; lia]).
        exact M3. }
      assert (SCR8 : scratch_ok m8 (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)) LA7).
      { unfold scratch_ok. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.d_t_sd_t, ZF1, ZF2, ZF3, ZF4.
        split; [exact TIN7|]. split; [exact TOUT7|]. split; [exact T37|]. split; [exact T47|].
        exists LA07, q1, q2, q3, q4, A1, A2, B3, B4, k1, (to_bytes out ++ junk8 ++ firstn nr (skipn (Z.to_nat bnd) k2)), k3.
        split; [exact ELA7|]. split; [exact SCC8|]. split; [exact K18|]. split; [exact OUTF8| exact K38]. }
       
      assert (V8 : VAT psegsUS m8 (ac_sp F + SU_V_OFF) c5).
      { unfold VAT in *. eapply rpres_rw_cells; [exact PR8| exact V7m| left; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia|].
        rewrite vcells_size. intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
          clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (FL0_8 : rw_cells psegsUS m8 SPD [CB 80 l0]).
      { eapply rpres_rw_cells; [exact PR8| exact FL0_7| left; clear; lia|]. cbn [cells_size csize].
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
          clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (D80_8 : rw_cells psegsUS m8 (SPD + 80) [C8 (Z_to_bv 64 (zlength inb))]).
      { eapply rpres_rw_cells; [exact PR8| exact D80_7| left; clear; lia|]. cbn [cells_size csize].
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
          clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (FL1_8 : rw_cells psegsUS m8 (SPD + 88) [CB 40 l1]).
      { eapply rpres_rw_cells; [exact PR8| exact FL1_7| left; clear; lia|]. cbn [cells_size csize].
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
          clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (FL2_8 : rw_cells psegsUS m8 (SPD + 136) [CB 112 l2]).
      { eapply rpres_rw_cells; [exact PR8| exact FL2_7| left; clear; lia|]. cbn [cells_size csize].
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
          clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (SV8 : rw_cells psegsUS m8 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply rpres_rw_cells; [exact PR8| exact SV7| left; clear; unfold SU_DS_SAVES_OFF; lia|]. rewrite CSV.
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[NZ X]|X]]]; [| | exfalso; apply NZ; reflexivity|];
          clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia. }
       
      assert (ERR8' : rw_cells psegsUS m8 RERRNO [C4 (Z_to_bv 64 e2)]).
      { unfold e2. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny LZ); exact ERR8. }
      assert (ALN1 : d_alloc_n d5 <= d_alloc_n d1 < 2^31).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_TICKS, ARM_TICKS_MAX in *. clear - TK8 ALN5 RM2. lia. }
      assert (REL8 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)) c5).
      { apply sd_t_relU2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.sd_alloc_n_rel. exact REL7m. }
      assert (WF8 : vm_wf (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2))).
      { apply sd_t_wfU2. pose proof (vw_alloc_n _ WF7m) as VA7.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.sd_alloc_n_wf; [exact WF7m| clear - ALN1 VA7; lia]. }
      assert (MC8 : MemInvSUc librep hp F (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)) st6 m8 c5).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.minvc_close_lib librep hp LR_FRAME_S LR_VM F
                  (sd_t d5 (DslZlibS.zt_set_errno (d_t d5) e2)) _ st st6 m7 m8 S2 c5 c5 LA7 LBL7).
        all: lazymatch goal with |- (forall _ _, _) /\ _ => split; [exact GZB7 | exact ASTRm7] | _ => idtac end.
        all: first [ exact V7m | exact (sd_t_relU2 hp _ _ _ _ _ REL7m) | exact (sd_t_wfU2 _ _ WF7m) | exact CH7 | exact HP7 | exact LR7'
                   | exact PAY7 | exact CFG7 | exact IB17 | exact IB27 | exact IB37 | exact UP7 | exact UR7 | exact SO7
                   | (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.d_t_sd_t, ZF5; exact SYS7)
                   | exact SB7 | exact GZB7 | exact AOK | exact PRX8 | exact SI2 | exact MI8 | exact ST8' | exact SO8 | exact HP8 | exact C6B8
                   | (rewrite ED1 in AEF8; exact AEF8)
                   | (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.d_t_sd_t, ZF6; exact ERR8')
                   | exact AUX8 | exact SCR8 | exact V8 | exact REL8 | exact WF8 | reflexivity ]. }
      assert (MF8 : mf 5 d (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2))).
      { apply sd_t_mfU2. replace 5 with (0 + 5) by reflexivity.
        eapply mf_trans; [exact MF05| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.tick_mf; [exact PC5| | clear; lia]| clear; lia| clear; lia].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_TICKS in TK8. clear - TK8. lia. }
      assert (DI8 : dinv (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2))).
      { apply sd_t_dinvU2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.tick_dinv; [exact DI5| clear - ALN1; lia]. }
      assert (PRA8 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA7|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.presSU_armR;
          first [exact HP7 | exact AOK | exact PRX8 | exact SI2 | (intros; exact I)]. }
       
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC8) as [_ SCC82]. cbn [cells_size csize Nat.add] in SCC82.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC82) as [SO16_8 _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO16_8 by (clear; lia).
      clear SCC82.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) DST8) as [OUTB8 _].
      pose proof (rw_cells_bytes_at _ _ _ _ OUTB8) as OUTB8'. cbn [cells_bytes cbytes] in OUTB8'. rewrite app_nil_r in OUTB8'.
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply su2_s8r.
      apply evt_done.
      eapply (su2_tailU F d m sv _ st6 m8 c5 (zlength inb) 0 (zlength inb) rcv dlen' (A2 + 16) out (Z_to_bv 64 (zlength inb)) l0 l1 l2 5).
      all: first [ exact AOK | exact ROOM | exact LSV | exact LOC0 | exact MF8 | exact DI8 | exact MC8 | exact FL0_8 | exact D80_8 | exact FL1_8 | exact DLC8
                 | exact FL2_8 | exact SV8 | exact PRA8 | exact FC8 | exact SO16_8 | exact OUTB8' | exact OL | exact EDL8 | exact RCR
                 | (clear; lia) | (clear - OB CAPR; lia) | (clear - DLR8 CAPR; lia) | (clear - NINR; lia)
                 | (clear - Z1; lia) | (clear - Z4; lia)
                 | (destruct Z5 as [Q|Q]; [left| right]; clear - Q; lia)
                 | (left; reflexivity) ].
    -  
      intros FV1. destruct wb; [|cbn in FV1; exfalso; apply FV1; reflexivity]. cbn [Z.b2z].
      eapply su2_s6;
        [ clear - ALO ALS AL IMH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia
        | clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      apply evt_done.
      rewrite OCV.
      eapply implMD_bind with (Q1 := fun r st' ms' =>
        let '(res3, slen') := fst r in let '(rcv, out, dlen') := res3 in
        exists d1, snd r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix LZ d1
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_postu_e d5 st (ac_lb F ++ LA7 ++ LBL7) m7
               (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny LZ)
               (ac_lo F) (ac_ab F) (A2 + 16) bnd (SPD + 128) (SPD + 80)
               (Z_to_bv 64 SU2_RET_UNC2) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) s2 (Z_to_bv 64 1) (Z_to_bv 64 SU2_AA) s5 s6 s7 s8 s9 s10 s11
               rcv out dlen' slen' d1 st' ms').
      { pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zliftZC_implM_of PState bptr raw_malloc raw_free) as ZOF.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zliftZC_implM_of_stmt in ZOF.
        apply ZOF. clear ZOF.
        eapply implM_mono.
        - eapply ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_uncompress2_e ZC) d5 st (ac_lb F ++ LA7 ++ LBL7) m7
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (SPD + 128) (A1 + 16) (SPD + 80) bnd inb (firstn (Z.to_nat bnd) k2) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))));
            rewrite ?unsigned_lit by (clear - ALO ALS AL AAB AB47 A16; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia);
            first [ exact UR7 | exact PAD7 | exact HP7 | exact AEF7 | exact ERR7 | exact C6B7 | exact AUX7 | exact MEMI7 | exact STlo7c | exact ALO
                  | exact FC | exact INB7 | exact IBY | exact DSTlo | exact D128_7 | exact D80_7 | exact (vw_sched32 _ WF7m) | exact (vw_cfg _ WF7m)
                  | exact (proj1 (vw_alloc_n _ WF7m)) | exact AB47 | reflexivity | idtac ].
          all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_STACK_U; clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia).
          all: try (clear - A16; unfold SPD, SU_DS_FRAME in *; Z.div_mod_to_equations; lia).
          all: try (unfold SU2_RET_UNC2; rewrite unsigned_lit by (cbn; clear; lia); cbn; reflexivity).
          all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_TICKS, ARM_TICKS_MAX in *; clear - ALN5 RM2; lia).
          all: try (clear - NINR; lia). all: try (clear - Y1; lia). all: try (clear - CAPR; lia). all: try (clear - Z1; lia).
          all: try (right; right; exists (q1, A1, 8208); split; [exact IN1L7| cbn; clear - NINR; lia]).
          all: try (right; right; exists (q2, A2, 16400); split; [exact IN2L7| cbn; clear - CAPR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO ALS AL; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (clear - D12 NINR CAPR; lia).
          all: try (right; clear - Z4 AL ALO ALS CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (right; clear - Y4 AL ALO ALS NINR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (left; clear - Z4 AL ALO ALS CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (left; clear - Y4 AL ALO ALS NINR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (destruct Z5 as [Q|Q]; [left| right]; clear - Q CAPR; lia).
          all: try (destruct Y5 as [Q|Q]; [left| right]; clear - Q NINR; lia).
          all: try (right; clear - IMH AL ALO ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
          all: try (clear - Z4 AL ALO ALS AAB CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia).
          all: try (clear - Y4 AL ALO ALS AAB NINR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia).
          all: fail "zside".
        - intros [[[[rcv out] dlen'] slen'] d1] st' ms' PO. cbn [fst snd]. exists d1. split; [reflexivity| exact PO]. }
      cbv beta. intros [[[rcv out] dlen'] slen'] D2 st6 ms6 PQ. cbv beta iota delta [fst snd] in PQ. destruct PQ as (d1 & ED2 & PO).
      cbv beta iota.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_postu_e in PO.
      destruct PO as (w0 & w1 & w2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & w3 & w4 & w5 & w6 & FR8 & fc8 & m8 & junk8 & -> & C6B8 & FC8 & HP8
                      & SO8 & ED1 & TK8 & AEF8 & MI8 & ST8 & ERR8 & AUX8 & OB & OL & DST8 & DLC8 & SLC8 & PR8 & RCR & EDL8 & DLR8 & SLR).
      rewrite ?unsigned_lit in ST8, PR8 by (clear - ALO ALS AL AAB AB47; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia).
      specialize (SLC8 ltac:(clear - ALO ALS AL; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      rewrite (ret_pc_even SU2_RET_UNC2) by (unfold SU2_RET_UNC2; cbn; clear; lia).
      assert (ED2' : D2 = sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)).
      { rewrite ED2. apply zc_fix_formU2. exact ED1. }
      clear ED2. subst D2.
       
      assert (PRX8 : rpres (ac_lb F ++ LA7 ++ LBL7) (ac_sp F - SU_DS_FRAME)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.armX (ac_lo F) (ac_sp F) S2) m7 m8).
      { eapply rpres_weaken; [exact PR8| unfold SPD; clear; lia| intros b Hb; exact Hb|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.armX, S2.
        intros a [X|[X|[[_ X]|X]]].
        - right. left. exists (A2 + 16, A2 + 16 + 16384). split; [left; reflexivity| cbn; clear - X CAPR; lia].
        - left. left. clear - X ALS. unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *. lia.
        - left. left. clear - X ALS. unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *. lia.
        - right. right. exact X. }
       
      assert (STh8 : stk psegsUS m8 SPD (ac_sp F)).
      { eapply (stk_rpres_2cellsU2 _ _ _ m7 m8 SPD (ac_sp F) (SPD + 128) (SPD + 80)); [exact STh7| exact PR8| clear; lia| exact DLC8| exact SLC8| ..].
        all: try (clear; unfold SPD, SU_DS_FRAME in *; lia).
        intros a Ha N1 N2 X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[_ X]|X]]].
        - clear - X Ha Z4 AL ALO ALS CAPR. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
        - apply N1. exact X.
        - apply N2. exact X.
        - clear - X Ha PAH IMH AL ALO ALS. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (ST8' : stk psegsUS m8 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST8| exact STh8| clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]).
       
      assert (SCC8 : rw_cells psegsUS m8 (PDSL_STATICS + 8)
                       [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.statics_ptrs_R.
        all: try first [exact HP7 | exact SI2 | exact ALO | exact PRX8 | exact SCC7].
        all: try (cbn; clear; lia).
        all: try (clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia). }
      assert (K18 : rw_cells psegsUS m8 (A1 + 16) [CB 8192 k1]).
      { eapply rpres_rw_cells; [exact PR8| exact K1| |].
        - right. right. exists (q1, A1, 8208). split; [exact IN1L7| rewrite cs_CB8192U2; cbn [blk_addr blk_size fst snd]; clear; lia].
        - intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X. rewrite cs_CB8192U2 in Ha.
          destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha D12 CAPR Y1 Y4 Y5 AL ALO ALS PAL PAH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (K38 : rw_cells psegsUS m8 (B3 + 16) [CB 32768 k3]).
      { eapply rpres_rw_cells; [exact PR8| exact K3| |].
        - right. right. exists (q3, B3, 32784). split; [exact IN3L7| rewrite cs_CB32768U2; cbn [blk_addr blk_size fst snd]; clear; lia].
        - intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X. rewrite cs_CB32768U2 in Ha.
          destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha D23 CAPR X31 X34 X35 AL ALO ALS PAL PAH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (DSThi8 : rw_cells psegsUS m8 (A2 + 16 + bnd)
                         [CB nr (firstn nr (skipn (Z.to_nat bnd) k2))]).
      { replace (A2 + 16 + bnd) with (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat bnd) (firstn (Z.to_nat bnd) k2)]))
          by (cbn [cells_size csize]; clear - CAPR; lia).
        eapply rpres_rw_cells; [exact PR8| exact DSThi| |].
        - right. right. exists (q2, A2, 16400). split; [exact IN2L7| cbn [cells_size csize blk_addr blk_size fst snd]; clear - CAPR NRZ; lia].
        - intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X. cbn [cells_size csize] in Ha.
          destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha CAPR NRZ Z1 Z4 Z5 AL ALO ALS PAL PAH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (OUTF8 : rw_cells psegsUS m8 (A2 + 16)
                        [CB 16384 (to_bytes out ++ junk8 ++ firstn nr (skipn (Z.to_nat bnd) k2))]).
      { assert (M3 : rw_cells psegsUS m8 (A2 + 16) ([CB (length out) (to_bytes out); CB (Z.to_nat (bnd - zlength out)) junk8]
                                                     ++ [CB nr (firstn nr (skipn (Z.to_nat bnd) k2))])).
        { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact DST8|].
          assert (SZ : A2 + 16 + Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (bnd - zlength out)) junk8]) = A2 + 16 + bnd).
          { rewrite cs_CB2U2. clear - OB. unfold zlength in *. lia. }
          rewrite SZ. exact DSThi8. }
        cbn [app] in M3. apply rw_cells_merge3U2 in M3.
        replace (length out + (Z.to_nat (bnd - zlength out) + nr))%nat with 16384%nat in M3
          by (transitivity (Z.to_nat 16384); [vm_compute; reflexivity| clear - OB CAPR NRZ; unfold zlength in *; lia]).
        exact M3. }
      assert (SCR8 : scratch_ok m8 (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)) LA7).
      { unfold scratch_ok. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.d_t_sd_t, ZF1, ZF2, ZF3, ZF4.
        split; [exact TIN7|]. split; [exact TOUT7|]. split; [exact T37|]. split; [exact T47|].
        exists LA07, q1, q2, q3, q4, A1, A2, B3, B4, k1, (to_bytes out ++ junk8 ++ firstn nr (skipn (Z.to_nat bnd) k2)), k3.
        split; [exact ELA7|]. split; [exact SCC8|]. split; [exact K18|]. split; [exact OUTF8| exact K38]. }
       
      assert (V8 : VAT psegsUS m8 (ac_sp F + SU_V_OFF) c5).
      { unfold VAT in *. eapply rpres_rw_cells; [exact PR8| exact V7m| left; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia|].
        rewrite vcells_size. intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (FL0_8 : rw_cells psegsUS m8 SPD [CB 80 l0]).
      { eapply rpres_rw_cells; [exact PR8| exact FL0_7| left; clear; lia|]. cbn.
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (FL1_8 : rw_cells psegsUS m8 (SPD + 88) [CB 40 l1]).
      { eapply rpres_rw_cells; [exact PR8| exact FL1_7| left; clear; lia|]. cbn.
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (FL2_8 : rw_cells psegsUS m8 (SPD + 136) [CB 112 l2]).
      { eapply rpres_rw_cells; [exact PR8| exact FL2_7| left; clear; lia|]. cbn.
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (SV8 : rw_cells psegsUS m8 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply rpres_rw_cells; [exact PR8| exact SV7| left; clear; unfold SU_DS_SAVES_OFF; lia|]. rewrite CSV.
        intros a Ha X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.zcX in X.
        destruct X as [X|[X|[[_ X]|X]]]; clear - X Ha Z4 AL ALO ALS IMH PAH CAPR; unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia. }
       
      assert (ERR8' : rw_cells psegsUS m8 RERRNO [C4 (Z_to_bv 64 e2)]).
      { unfold e2. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny LZ); exact ERR8. }
      assert (ALN1 : d_alloc_n d5 <= d_alloc_n d1 < 2^31).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_TICKS, ARM_TICKS_MAX in *. clear - TK8 ALN5 RM2. lia. }
      assert (REL8 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)) c5).
      { apply sd_t_relU2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.sd_alloc_n_rel. exact REL7m. }
      assert (WF8 : vm_wf (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2))).
      { apply sd_t_wfU2. pose proof (vw_alloc_n _ WF7m) as VA7.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.sd_alloc_n_wf; [exact WF7m| clear - ALN1 VA7; lia]. }
      assert (MC8 : MemInvSUc librep hp F (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2)) st6 m8 c5).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.minvc_close_lib librep hp LR_FRAME_S LR_VM F
                  (sd_t d5 (DslZlibS.zt_set_errno (d_t d5) e2)) _ st st6 m7 m8 S2 c5 c5 LA7 LBL7).
        all: lazymatch goal with |- (forall _ _, _) /\ _ => split; [exact GZB7 | exact ASTRm7] | _ => idtac end.
        all: first [ exact V7m | exact (sd_t_relU2 hp _ _ _ _ _ REL7m) | exact (sd_t_wfU2 _ _ WF7m) | exact CH7 | exact HP7 | exact LR7'
                   | exact PAY7 | exact CFG7 | exact IB17 | exact IB27 | exact IB37 | exact UP7 | exact UR7 | exact SO7
                   | (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.d_t_sd_t, ZF5; exact SYS7)
                   | exact SB7 | exact GZB7 | exact AOK | exact PRX8 | exact SI2 | exact MI8 | exact ST8' | exact SO8 | exact HP8 | exact C6B8
                   | (rewrite ED1 in AEF8; exact AEF8)
                   | (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.d_t_sd_t, ZF6; exact ERR8')
                   | exact AUX8 | exact SCR8 | exact V8 | exact REL8 | exact WF8 | reflexivity ]. }
      assert (MF8 : mf 5 d (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2))).
      { apply sd_t_mfU2. replace 5 with (0 + 5) by reflexivity.
        eapply mf_trans; [exact MF05| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.tick_mf; [exact PC5| | clear; lia]| clear; lia| clear; lia].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDU.ZC_TICKS in TK8. clear - TK8. lia. }
      assert (DI8 : dinv (sd_t (sd_alloc_n d5 (d_alloc_n d1)) (DslZlibS.zt_set_errno (d_t d5) e2))).
      { apply sd_t_dinvU2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A12D.tick_dinv; [exact DI5| clear - ALN1; lia]. }
      assert (PRA8 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA7|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvR.presSU_armR;
          first [exact HP7 | exact AOK | exact PRX8 | exact SI2 | (intros; exact I)]. }
       
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC8) as [_ SCC82]. cbn [cells_size csize Nat.add] in SCC82.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC82) as [SO16_8 _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO16_8 by (clear; lia).
      clear SCC82.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) DST8) as [OUTB8 _].
      pose proof (rw_cells_bytes_at _ _ _ _ OUTB8) as OUTB8'. cbn [cells_bytes cbytes] in OUTB8'. rewrite app_nil_r in OUTB8'.
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su2_s7 _ SPD (Z_to_bv 64 slen') m8 FR8 fc8);
        [ clear - ALO ALS AL IMH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia
        | clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; Z.div_mod_to_equations; lia
        | exact MI8 | exact SLC8 |].
      apply evt_done.
      eapply (su2_tailU F d m sv _ st6 m8 c5 (zlength inb) 1 slen' rcv dlen' (A2 + 16) out (Z_to_bv 64 slen') l0 l1 l2 5).
      all: first [ exact AOK | exact ROOM | exact LSV | exact LOC0 | exact MF8 | exact DI8 | exact MC8 | exact FL0_8 | exact SLC8 | exact FL1_8 | exact DLC8
                 | exact FL2_8 | exact SV8 | exact PRA8 | exact FC8 | exact SO16_8 | exact OUTB8' | exact OL | exact EDL8 | exact RCR
                 | (clear; lia) | (clear - OB CAPR; lia) | (clear - DLR8 CAPR; lia) | (clear - NINR; lia) | (clear - SLR; lia)
                 | (clear - Z1; lia) | (clear - Z4; lia)
                 | (destruct Z5 as [Q|Q]; [left| right]; clear - Q; lia)
                 | (right; reflexivity) ].
  Qed.

   
  Theorem uncompress_SU : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR EXK.
    pose proof EXK as (_ & _ & LOC0).
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AFC & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 2%N d) with (zstepS 2%N d).
    rewrite Z2S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress.
    rewrite <- su2_entry_arm. unfold wz in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (@su2_img_lo rc) as IMH. pose proof su2_statics_img as (STL & STH).
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; clear; lia).
     
    pose proof (rw_cells_split_CB psegsUS m SPD [] 248 loc [] [80; 8; 40; 8; 112]%nat ltac:(exact LOC) ltac:(reflexivity)) as FS0.
    cbn [mk_CB_cells app] in FS0.
    lazymatch type of FS0 with rw_cells _ _ _ (CB 80 ?b1 :: CB 8 ?b2 :: CB 40 ?b3 :: CB 8 ?b4 :: CB 112 ?b5 :: _) =>
      set (l0 := b1) in FS0; set (j80 := b2) in FS0; set (l1 := b3) in FS0; set (j128 := b4) in FS0; set (l2 := b5) in FS0 end.
    pose proof (rw_cells_cb_wordsSU m SPD [CB 80 l0] 1 j80 [CB 40 l1; CB 8 j128; CB 112 l2] FS0) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w80 := zjunk _) in LW.
    pose proof (rw_cells_cb_wordsSU m SPD [CB 80 l0; C8 (Z_to_bv 64 w80); CB 40 l1] 1 j128 [CB 112 l2] LW) as LW2.
    cbn [zcells zjunks app map firstn skipn] in LW2.
    set (w128 := zjunk _) in LW2.
    clear FS0 LW.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LW2) as [FL0 LW3]. cbn [cells_size csize Nat.add] in LW3.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LW3) as [F80 LW4]. cbn [cells_size csize Nat.add] in LW4.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LW4) as [FL1 LW5]. cbn [cells_size csize Nat.add] in LW5.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LW5) as [F128 FL2]. cbn [cells_size csize Nat.add] in FL2.
    clear LW2 LW3 LW4 LW5.
    replace (SPD + Z.of_nat 80) with (SPD + 80) in F80 by (clear; lia).
    replace (SPD + Z.of_nat 80 + Z.of_nat 8) with (SPD + 88) in FL1 by (clear; lia).
    replace (SPD + Z.of_nat 80 + Z.of_nat 8 + Z.of_nat 40) with (SPD + 128) in F128 by (clear; lia).
    replace (SPD + Z.of_nat 80 + Z.of_nat 8 + Z.of_nat 40 + Z.of_nat 8) with (SPD + 136) in FL2 by (clear; lia).
    assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8U2, LSV; reflexivity).
     
    pose proof SCR as (TIN & TOUT & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC) as [SIN SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2) as [SOUT _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUT by (clear; lia).
    clear SCC2.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5).
    cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (Z1 & Z2 & Z3 & Z4 & Z5).
    cbn in Z1, Z2, Z3, Z4, Z5.
     
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite TIN, TOUT. cbn [andb negb].
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su2_s0 _ (A1 + 16) m FR fc).
    { exact MEMI. }
    { clear - Y1 Y4 AH. lia. }
    { rewrite su2_aa8_st. exact SIN. }
    { intros E. exfalso. clear - E Y1. lia. }
    intros _.
    eapply (su2_s1 _ (A2 + 16) m FR fc).
    { exact MEMI. }
    { clear - Z1 Z4 AH. lia. }
    { rewrite su2_aa16_st. exact SOUT. }
    { intros E. exfalso. clear - E Z1. lia. }
    intros _.
     
    eapply su2_s2.
    apply evt_done.
    eapply implMD_bind.
    { eapply (STAGE F d st m c SPD (A1 + 16) 0%nat K_ZBUF FR fc).
      all: first [ exact AOK | exact MI | exact DI | (right; reflexivity) | (clear; lia)
                 | exact SIN
                 | (clear - Y1 Y4 AH; lia)
                 | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; clear; lia)
                 | (clear - ALS; unfold SPD, STAGE_DEPTHP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c4 & -> & -> & MC4 & EH4
                     & EA4 & K34 & MF34 & DI4 & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
    rewrite (ret_pc_even SU2_RET_STAGE) by (unfold SU2_RET_STAGE; cbn; clear; lia).
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
    unfold STAGE_DEPTHP in MU4. unfold wz in *.
    assert (NINR : 0 <= zlength inb <= 8192) by (clear - ILEN; pose proof (zlength_nonneg' inb); lia).
     
    assert (FL0_4 : rw_cells psegsUS m4 SPD [CB 80 l0]).
    { eapply rw_cells_transport; [exact FL0| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (F80_4 : rw_cells psegsUS m4 (SPD + 80) [C8 (Z_to_bv 64 w80)]).
    { eapply rw_cells_transport; [exact F80| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (FL1_4 : rw_cells psegsUS m4 (SPD + 88) [CB 40 l1]).
    { eapply rw_cells_transport; [exact FL1| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (F128_4 : rw_cells psegsUS m4 (SPD + 128) [C8 (Z_to_bv 64 w128)]).
    { eapply rw_cells_transport; [exact F128| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (FL2_4 : rw_cells psegsUS m4 (SPD + 136) [CB 112 l2]).
    { eapply rw_cells_transport; [exact FL2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (SV4 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC| exact MU4| exact WM4|]. cbn. rewrite CSV.
      clear - Y1 Y4 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *. lia. }
    assert (SIN4 : rw_cells psegsUS m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 Y5 AH AL ALO ALS A16 IMH STL STH. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (SOUT4 : rw_cells psegsUS m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOUT| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y4 Y5 AH AL ALO ALS A16 IMH STL STH. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
     
    pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & C6B4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                       & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d3 st m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34)
      as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & Grest).
    pose proof PRE4 as (_ & _ & _ & _ & PL4 & PCFE4 & FEPL4 & _ & _).
    assert (PLO4 : mv_prog c4 + mv_prog_len c4 <= ac_lo F).
    { rewrite <- PL4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes, G1. clear - PTOP4 ALO. unfold zlength in PTOP4. lia. }
    destruct (stk_split psegsUS m4 (ac_lo F) SPD (ac_sp F) ST4 ltac:(clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL4 STH4].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su2_s3.
    eapply evt_cut; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.U_u16_SU_proof.U_dsl_bounded_SU_proof
                               SPD (ac_sp F + SU_V_OFF) c4 (to_bytes (d_prog d3)) 16384 (ac_lo F) m4);
                     [ exact V4| rewrite G1; unfold u8ro; exact PAY4| exact MEMI4| exact PRE4| clear; lia| exact STL4
                     | clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| clear; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia| exact PLO4]|].
    cbv beta. intros ms5 (z1 & w11 & w12 & w13 & w14 & w15 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & STL5).
    rewrite (ret_pc_even SU2_RET_B) by (unfold SU2_RET_B; cbn; clear; lia).
    set (P3 := to_bytes (d_prog d3)) in *.
    set (u16p := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c4 P3) in *.
    set (bnd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.bounded_val c4 P3 16384) in *.
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|].
    cbv beta zeta.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c4 REL4 WF4)
      as (OCV & RELb & WFb & Kb).
    change (Z.of_N SC_OUT) with 16384 in OCV. fold P3 in OCV, RELb. fold u16p in RELb. fold bnd in OCV.
    set (d4 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d3)) in *.
    pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsUS m5 _ SPD); [exact STL5| | clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply stk_transport_disjoint; [exact STH4| exact MU5| exact WM5|]. cbn. clear. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.boundedD_prstep SC_OUT d3) as PS34. fold d4 in PS34.
    pose proof (prstep_stepsU2 _ _ PS34) as SS4.
    assert (MC5 : MemInvSUc librep hp F d4 st m5 (set_pc c4 u16p)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m4 m5
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c4 (set_pc c4 u16p));
        first [ exact AOK | exact MC4 | exact MU5 | exact WM5 | exact MI5 | exact ST5 | exact V5 | exact RELb | exact WFb | exact SS4
              | (rewrite SS4; apply Z.le_refl)
              | (destruct c4; reflexivity)
              | assumption
              | (repeat constructor; cbn; clear - ALS; unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (clear - MF34; pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS34 PC3 DI4) as DI4'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS34 PC3) as MF4'.
    assert (CAPR : 0 <= bnd <= 16384).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.bounded_val_range c4 P3 16384 ltac:(clear; lia) PCFE4) as (B1 & B2 & B3).
      fold bnd in B1. clear - B1 B2. lia. }
     
    assert (F80_5 : rw_cells psegsUS m5 (SPD + 80) [C8 (Z_to_bv 64 w80)]).
    { eapply rw_cells_transport; [exact F80_4| exact MU5| exact WM5|]. cbn. clear. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    assert (F128_5 : rw_cells psegsUS m5 (SPD + 128) [C8 (Z_to_bv 64 w128)]).
    { eapply rw_cells_transport; [exact F128_4| exact MU5| exact WM5|]. cbn. clear. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su2_s4 _ SPD (Z_to_bv 64 w128) (Z_to_bv 64 w80) m5 FR fc).
    { clear - ALO ALS AL IMH. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    { clear - AAB AB47. unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. lia. }
    { unfold SPD, SU_DS_FRAME. clear - A16. lia. }
    { exact MI5. } { exact F128_5. } { exact F80_5. }
    intros m6 MU6 WM6 MI6 D128 D80.
    assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
    { eapply (stk_two_storesU2 m5 m6 (ac_lo F) (ac_sp F) (SPD + 128) (SPD + 136) (SPD + 80) (SPD + 88));
        [exact ST5| exact MU6| exact WM6| exact D128| exact D80| ..];
        clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) (set_pc c4 u16p)).
    { unfold VAT in *. eapply rw_cells_transport; [exact V5| exact MU6| exact WM6|].
      rewrite vcells_size. cbn. clear. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    assert (MC6 : MemInvSUc librep hp F d4 st m6 (set_pc c4 u16p)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st m5 m6
                [(SPD + 128, SPD + 136); (SPD + 80, SPD + 88)] (set_pc c4 u16p) (set_pc c4 u16p));
        first [ exact AOK | exact MC5 | exact MU6 | exact WM6 | exact MI6 | exact ST6 | exact V6 | exact RELb | exact WFb
              | reflexivity | apply Z.le_refl
              | (repeat constructor; cbn; clear - ALS; unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD);
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|].
    cbv beta zeta.
    pose proof MC6 as (LA6 & LBL6 & V6m & REL6 & WF6 & CH6 & SCR6 & HP6 & C6B6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                       & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6m & AUX6 & GZB6).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d4 st m6 (set_pc c4 u16p) LA6 LBL6 AOK V6m REL6 WF6 CH6 HP6
                  IB16 IB26 IB36) as (WFC6 & PRE6 & PPOS6 & PTOP6).
    pose proof REL6 as (E61 & E62 & E63 & E64 & E65 & _).
    pose proof REL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB6 & ENB6).
    set (P4 := to_bytes (d_prog d4)) in *.
    assert (PB6' : u8ro psegsUS m6 (mv_prog (set_pc c4 u16p)) P4) by (rewrite E61; exact PAY6).
    assert (FOK6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_ok (set_pc c4 u16p)).
    { pose proof (vw_bits _ WF6) as RB. pose proof (vw_nbits _ WF6) as RNB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_ok. rewrite EB6, ENB6. clear - RB RNB. lia. }
    destruct (stk_split psegsUS m6 (ac_lo F) SPD (ac_sp F) ST6 ltac:(clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo6 SThi6].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d4 (set_pc c4 u16p) REL6 WF6)
      as FSIM.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf d4
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.dinv_pc d4 DI4')) as MF5.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv d4 DI4') as DI5.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4) as [wb d5] eqn:EF5. cbn [fst snd] in FSIM, MF5, DI5 |- *.
    destruct FSIM as (FV & REL7 & WF7 & DK5).
    fold P4 in FV, REL7.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2_proof.dsl_flag_spec_r2
                SPD (ac_sp F + SU_V_OFF) (set_pc c4 u16p) P4 (ac_lo F) m6 FR fc);
        [exact V6m| exact PB6'| exact MEMI6| exact PRE6| exact FOK6| exact STlo6| clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia
        | clear; unfold SPD, SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | clear - E61 E62 PTOP6 ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms7 (y71 & y711 & y712 & y713 & m7 & -> & MU7 & WM7 & MI7 & V7 & PB7 & STlo7).
    rewrite (ret_pc_even SU2_RET_FLAG) by (unfold SU2_RET_FLAG; cbn; clear; lia).
    rewrite <- FV.
    set (c5 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_vmc (set_pc c4 u16p) P4) in *.
    assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STlo7| eapply stk_transport_disjoint; [exact SThi6| exact MU7| exact WM7| cbn; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
      | clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (DST5 : d_steps d5 = d_steps d4)
      by exact (af_steps _ _ (mf_arm_frame 0 d4 d5 MF5 ltac:(first [ (clear; unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK5 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC7 : MemInvSUc librep hp F d5 st m7 c5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st m6 m7 _ (set_pc c4 u16p) c5
                AOK MC6 MU7 WM7);
        try first [exact MI7| exact ST7| exact V7| exact REL7| exact WF7| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST5| exact (Z.eq_le_incl _ _ (eq_sym DST5))
                  | (subst c5; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_vmc; destruct c4; reflexivity)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; clear - ALS; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; clear - ALS; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; clear - ALS; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
     
    assert (SIN7 : rw_cells psegsUS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SIN4| exact MU5| exact WM5|]| exact MU6| exact WM6|]
                                 | exact MU7| exact WM7|].
      all: cbn; clear - AH AL ALO ALS A16 IMH STL STH; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (SOUT7 : rw_cells psegsUS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SOUT4| exact MU5| exact WM5|]| exact MU6| exact WM6|]
                                 | exact MU7| exact WM7|].
      all: cbn; clear - AH AL ALO ALS A16 IMH STL STH; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
     
    pose proof su2_paef_img as (PAL & PAH).
    pose proof MC7 as (LA7 & LBL7 & V7m & REL7m & WF7m & CH7 & SCR7 & HP7 & C6B7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37
                       & ERR7 & UP7 & UR7 & SYS7 & SB7 & MEMI7 & ST7m & AUX7 & GZB7).
    lazymatch type of GZB7 with _ /\ _ => destruct GZB7 as [GZB7 ASTRm7] | _ => idtac end.
    pose proof SCR7 as (TIN7 & TOUT7 & T37 & T47 & LA07 & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA7 & SCC7 & K1 & K2 & K3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC7) as [SI7' SCC72]. cbn [cells_size csize Nat.add] in SCC72.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC72) as [SO7' _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO7' by (clear; lia).
    clear SCC72.
    assert (IN1L7 : In (q1, B1, 8208) (ac_lb F ++ LA7 ++ LBL7)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN2L7 : In (q2, B2, 16400) (ac_lb F ++ LA7 ++ LBL7)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN3L7 : In (q3, B3, 32784) (ac_lb F ++ LA7 ++ LBL7)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; clear; cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN1L7) as (X11 & X12 & X13 & X14 & X15).
    cbn in X11, X12, X13, X14, X15.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN2L7) as (X21 & X22 & X23 & X24 & X25).
    cbn in X21, X22, X23, X24, X25.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN3L7) as (X31 & X32 & X33 & X34 & X35).
    cbn in X31, X32, X33, X34, X35.
    assert (EB1 : B1 + 16 = A1 + 16) by (apply (rw_cells_C8_lit_eqU2 _ _ _ _ SI7' SIN7); clear - X11 X14 Y1 Y4 AH; lia).
    assert (EB2 : B2 + 16 = A2 + 16) by (apply (rw_cells_C8_lit_eqU2 _ _ _ _ SO7' SOUT7); clear - X21 X24 Z1 Z4 AH; lia).
    assert (EB1' : B1 = A1) by (clear - EB1; lia). assert (EB2' : B2 = A2) by (clear - EB2; lia). subst B1 B2. clear EB1 EB2 SI7' SO7'.
     
    assert (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2).
    { assert (Hb2 : In (q2, A2, 16400) (LA07 ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, A2, 16400)]))
        by (apply in_or_app; right; right; right; left; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.scr_last_sep st (ac_lb F) LA7 LBL7 LA07 m7 _ _ _ _ _ HP7 ELA7 Hb2) as X.
      cbn [blk_addr blk_size fst snd] in X. clear - X. lia. }
    assert (D23 : B3 + 32784 <= A2 \/ A2 + 16400 <= B3).
    { pose proof (scr_sep23U2 st (ac_lb F) LA7 LBL7 LA07 m7 _ _ _ _ HP7 ELA7) as X. cbn [blk_addr blk_size fst snd] in X. clear - X. lia. }
     
    assert (INB7 : bytes_at psegsUS m7 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU5|]| exact MU6|]| exact MU7|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn;
        clear - Y1 Y4 AH AL ALO ALS A16 NINR; unfold zlength in NINR; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (IN1LA : In (q1, A1, 8208) LA7) by (rewrite ELA7; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (PAD7 : bytes_at psegsUS m7 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])).
    { destruct (arena_chain_cellU2 _ _ _ _ _ _ _ CH7 IN1LA) as (nx & CC).
      pose proof (proj1 (rw_cells_app psegsUS m7 A1 [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
      pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
      replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
        by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
      apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
      replace (A1 + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A1 + 16 - 4) in ZB2 by (cbn; clear; lia).
      exact ZB2. }
     
    assert (NRE : exists nr : nat, nr = (Z.to_nat 16384 - Z.to_nat bnd)%nat) by (eexists; reflexivity).
    destruct NRE as (nr & ENR).
    assert (NRZ : Z.of_nat nr = 16384 - bnd) by (rewrite ENR; clear - CAPR; lia).
    clear ENR.
    assert (E16384 : sum_nat [Z.to_nat bnd; nr] = 16384%nat)
      by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - CAPR NRZ; lia| vm_compute; reflexivity]).
    pose proof (rw_cells_split_CB psegsUS m7 (A2 + 16) [] 16384 k2 [] [Z.to_nat bnd; nr] K2 E16384) as DSTs.
    cbn [mk_CB_cells app] in DSTs.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
     
    assert (D128_7 : rw_cells psegsUS m7 (SPD + 128) [C8 (Z_to_bv 64 bnd)]).
    { eapply rw_cells_transport; [exact D128| exact MU7| exact WM7|]. cbn. clear. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    assert (D80_7 : rw_cells psegsUS m7 (SPD + 80) [C8 (Z_to_bv 64 (zlength inb))]).
    { eapply rw_cells_transport; [exact D80| exact MU7| exact WM7|]. cbn. clear. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    assert (FL0_7 : rw_cells psegsUS m7 SPD [CB 80 l0]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact FL0_4| exact MU5| exact WM5|]| exact MU6| exact WM6|]
                                 | exact MU7| exact WM7|].
      all: cbn; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (FL1_7 : rw_cells psegsUS m7 (SPD + 88) [CB 40 l1]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact FL1_4| exact MU5| exact WM5|]| exact MU6| exact WM6|]
                                 | exact MU7| exact WM7|].
      all: cbn; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (FL2_7 : rw_cells psegsUS m7 (SPD + 136) [CB 112 l2]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact FL2_4| exact MU5| exact WM5|]| exact MU6| exact WM6|]
                                 | exact MU7| exact WM7|].
      all: cbn; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (SV7 : rw_cells psegsUS m7 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SV4| exact MU5| exact WM5|]| exact MU6| exact WM6|]
                                 | exact MU7| exact WM7|].
      all: cbn; rewrite ?CSV; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia. }
     
    assert (MU47 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD); (SPD + 128, SPD + 136); (SPD + 80, SPD + 88);
                          (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (SPD - 16, SPD)] m4 m7).
    { eapply munch_trans; [eapply munch_trans|].
      - eapply munch_weaken; [| exact MU5]. unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx. tauto.
      - eapply munch_weaken; [| exact MU6]. unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx. tauto.
      - eapply munch_weaken; [| exact MU7]. unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx. tauto. }
    assert (WM47 : wmono psegsUS m4 m7) by (eapply wmono_trans; [eapply wmono_trans; [exact WM5| exact WM6]| exact WM7]).
    assert (PRA7 : presSU F (winArmSU F) m m7).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.presSU_weakenO; [| exact PR34]. intros a Ha. left. exact Ha.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA4 LBL4 m4 m7 _ [] HP4 AOK MU47 WM47).
        + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [clear; unfold SU_V_OFF; lia| clear; unfold SU_V_OFF; lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk;
            [clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| clear; unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk;
            [clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| clear; unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk;
            [clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| clear; unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [clear; unfold SU_V_OFF; lia| clear; unfold SU_V_OFF; lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk;
            [clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| clear; unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil.
        + intros iv []. }
     
    assert (MF05 : mf 0 d d5).
    { replace 0 with (0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MF34| exact MF4'| clear; lia| clear; lia]| exact MF5| clear; lia| clear; lia]. }
    pose proof (mf_alloc_n _ _ _ MF05) as ALN5.
    assert (PC5 : d_pc d5 <= d_fe d5).
    { pose proof (mf_pc _ _ _ MF05) as Q1. pose proof (mf_fe _ _ _ MF05) as Q2. clear - Q1 Q2 RM1. lia. }
     
    set (S2 := [(A2 + 16, A2 + 16 + 16384)]).
    assert (TL2 : In (q2, A2, 16400) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.scr_tail LA7)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.scr_tail. rewrite ELA7, length_app. cbn [length].
      replace (length LA07 + 4 - 3)%nat with (length LA07 + 1)%nat by (clear; lia).
      rewrite skipn_app, skipn_all2 by (clear; lia). replace (length LA07 + 1 - length LA07)%nat with 1%nat by (clear; lia).
      cbn [skipn app]. right; left; reflexivity. }
    assert (SI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.scr_ivs LA7 S2).
    { intros iv [<-|[]]. exists (q2, A2, 16400). split; [exact TL2| cbn; clear; lia]. }
    destruct (stk_split psegsUS m7 (ac_lo F) SPD (ac_sp F) ST7 ltac:(clear - ALS; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo7c STh7].
    set (LZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_zc
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
                 (fun hk => InflateHead.uncompress2_hm ivar_16 hk bnd inb (zlength inb)) d5).
    set (e2 := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny LZ then DslZlibS.ENOMEM else DslZlibS.zt_errno (d_t d5)).
    pose proof (zt_set_errno_flagsU2 (d_t d5) e2) as (ZF1 & ZF2 & ZF3 & ZF4 & ZF5 & ZF6).
     
    assert (LR7' : librep m7 (sd_t d5 (DslZlibS.zt_set_errno (d_t d5) e2)) (pws c5) LA7 LBL7).
    { unfold e2. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny LZ).
      - eapply (LR_TSYS m7 m7 d5 _ (pws c5) LA7 LBL7 (DslZlibS.zt_sys (d_t d5)) DslZlibS.ENOMEM LR7);
          lazymatch goal with
          | |- (_ <= _ < _)%Z => unfold DslZlibS.ENOMEM; lia
          | _ => try reflexivity; rewrite zt_set_sys_sameU2; reflexivity
          end.
      - assert (EZ : forall t : DslZlibS.zt, DslZlibS.zt_set_errno t (DslZlibS.zt_errno t) = t) by (intros []; reflexivity).
        assert (ED : forall D : DS, sd_t D (d_t D) = D) by (intros []; reflexivity).
        rewrite EZ, ED. exact LR7. }
    exact (su2_branchesU F d st s2 s3 s5 s6 s7 s8 s9 s10 s11 sv loc FR fc m AOK ROOM LSV LOC0 FC A16 ALO ALS AAB AB47 RM2 CSV A1 A2 Y1 Y4 Y5 Z1 Z4 Z5 inb d3 y5 y6 y7 z16 z17 z28 z29 z30 z31 c4 IBY NINR w14 w15 OCV CAPR wb d5 DI5 y71 y711 y712 y713 m7 MI7 SIN7 SOUT7 LA7 LBL7 V7m REL7m WF7m CH7 HP7 C6B7 MC7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 SYS7 SB7 MEMI7 AUX7 GZB7 TIN7 TOUT7 T37 T47 LA07 q1 q2 q3 q4 B3 B4 k1 k2 k3 K1 ELA7 SCC7 K3 IN1L7 IN2L7 IN3L7 X31 X34 X35 D12 D23 INB7 PAD7 nr NRZ DSTlo DSThi D128_7 D80_7 FL0_7 FL1_7 FL2_7 SV7 PRA7 MF05 ALN5 PC5 SI2 STlo7c STh7 ZF1 ZF2 ZF3 ZF4 ZF5 ZF6 LR7').
  Qed.

   
  Theorem SU_A02_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A02.SU_A02_stmt
                           zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A02.SU_A02_stmt.
    apply arm_stmtSUxB_of0; [exact uncompress_SU| exact BK2S| exact BKK2S].
  Qed.
End Arm2SU.
