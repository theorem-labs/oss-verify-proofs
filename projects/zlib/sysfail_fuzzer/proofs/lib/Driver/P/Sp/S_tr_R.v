(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_memset AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RMallocE TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition S_ZB1 : Z := (addr! (AddrPS.f_target_run + 0x204)).
Definition S_ZB2 : Z := (addr! (AddrPS.f_target_run + 0x268)).
Definition S_ZB3 : Z := (addr! (AddrPS.f_target_run + 0x2c4)).
Definition S_ZB4 : Z := (addr! (AddrPS.f_target_run + 0x324)).
Definition S_ZRT : Z := (addr! (AddrPS.f_target_run + 0x37c)).

 
 
 

 
Definition fresh_vmcS (k : sconst) (an : Z) : vmc :=
  VMC (pk_pay k) (pk_pay_len k) 0 0 0 (pk_cfg k) (pk_cfg_len k) (cfg_repeats (pk_c0 k)) (cfg_terse (pk_c0 k)) (cfg_step_max (pk_c0 k))
      0 0 0 0 0 0 3 0 0 0 an 0 0 S_FNV_BASIS (pk_seed k) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

 
Definition pconst_okS (k : sconst) : Prop :=
  0 <= pk_c0 k < 256 /\ 0 < pk_cfg k /\ pk_cfg k + pk_cfg_len k < 2^64 /\ 0 <= pk_cfg_len k /\ 0 <= pk_pay k < 2^64 /\ 0 <= pk_pay_len k < 2^64
  /\ 0 <= pk_seed k < 2^64.

Lemma fresh_vmcS_wf : forall k an, pconst_okS k -> 0 <= an < 2^31 -> vmc_wf (fresh_vmcS k an).
Proof.
  intros k an (C0 & CF & CL & CL0 & PY & PL & SD) AN.
  pose proof (cfg_repeats_range (pk_c0 k) C0). pose proof (cfg_terse_range (pk_c0 k) C0). pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ SM].
  unfold fresh_vmcS. split; cbn; unfold zu64, zu32, zi31; try lia.
  all: try (unfold S_FNV_BASIS; lia).
  all: try reflexivity.
  all: try apply repeat_length.
  all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
Qed.

 
Lemma v_region_splitS : forall m A cs, rw_cells psegsS m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegsS m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

 
 
 
Lemma tr_RpreS : forall (Q : machine_state -> Prop) (SPF rep an af rp0 : Z) (k : sconst) (vold : list cell) (armed far scin scout scdict scwin : Z)
    (pad1 pad2 ihdr : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> SPF mod 16 = 0 -> 0 <= rep < 2^64 -> 0 <= an < 2^31 -> pconst_okS k ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
  0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
  rw_cells psegsS m (SPF + 72) (const_cellsS k af rp0) -> rw_cells psegsS m (SPF + 480) vold -> cells_size vold = 648%nat ->
  rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  rw_cells psegsS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> mem_inv psegsS m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     VAT psegsS m' (SPF + 480) (fresh_vmcS k an) ->
     rw_cells psegsS m' (SPF + 72) (const_cellsS k af rep) ->
     rw_cells psegsS m' PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
     rw_cells psegsS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
     munch [(SPF + 216, SPF + 224); (SPF + 480, SPF + 1128); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_ZB1) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 0x4010) y10 y11 y12 y13 y14 y15 y16 y17
                          (Z_to_bv 64 (pk_cfg_len k)) (Z_to_bv 64 (pk_cfg k)) x26 y28 y29 y30 y31)
           F (Z_to_bv 64 S_ZB1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 0x4010) (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 (pk_cfg_len k)) (Z_to_bv 64 (pk_cfg k)) x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_REPEAT_HEAD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP16 RR AN KOK L1 L2 L3 AR FR SC1 SC2 SC3 SC4 BD V VS STC AEF MI K.
  pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
  pose proof (cfg_repeats_range (pk_c0 k) C0) as RG1. pose proof (cfg_terse_range (pk_c0 k) C0) as RG2. pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ RG3].
  unfold slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB1, S_REPEAT_HEAD in *. unfold PDSL_STATICS, PAEF_BLOCK in *.
  pose proof (munch_refl [(SPF + 216, SPF + 224); (SPF + 480, SPF + 1128); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  destruct (v_region_splitS m _ vold V VS) as (j0 & j1 & VR). clear V VS.
  apply (proj1 (rw_cells_app psegsS m (SPF + 480) [CB 16 j0] [CB 632 j1])) in VR. destruct VR as [V0 V1]. cbn [cells_size csize Nat.add] in V1.
  replace (SPF + 480 + Z.of_nat 16) with (SPF + 496) in V1 by lia.
  unfold const_cellsS in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD. unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS in BD.
  unfold statics_cells in STC.
   
  zstep. zstep. zstep. zstep. zstep.
  call (memset_specZ (SPF + 496) 0 632); [lia| lia| lia| lia| exact V1| exact MI|].
  change (Z.to_nat 632) with 632%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m1.
  assert (V : VAT psegsS m1 (SPF + 480) (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
  { apply (vzero_recast _ _ j0). apply (proj2 (rw_cells_app psegsS m1 (SPF + 480) [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
    split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (SPF + 480 + Z.of_nat 16) with (SPF + 496) by lia. exact POST. }
  clear V0 POST. vat_open V. unfold vzero_tail in V. vmcbn_in V.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bits an); [unfold PAEF_BLOCK; exact AEF| exact AN]|].
  cbv beta. intros ms' ->.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x1f0)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x1f0)))
    by (symmetry; apply ret_pc_even; [lia| reflexivity]).
   
  zstep. zstep. zstep. zstep. zstep.
  name_mem m2.
  apply (proj1 (rw_cells_app psegsS m2 PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 scin); C8 (Z_to_bv 64 scout); C8 (Z_to_bv 64 scdict); C8 (Z_to_bv 64 scwin)] [CB 48 ihdr])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  assert (HPS : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity.
  call (memset_specZ (PDSL_STATICS + 40) 0 48); [unfold PDSL_STATICS; lia| lia| unfold PDSL_STATICS; lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m3.
  assert (STC : rw_cells psegsS m3 PDSL_STATICS ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 scin); C8 (Z_to_bv 64 scout); C8 (Z_to_bv 64 scdict); C8 (Z_to_bv 64 scwin)] ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegsS m3 PDSL_STATICS _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
  clear ST1 POST. cbn [app] in STC.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x204)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x204)))
         by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  eapply K; [| unfold const_cellsS; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]; unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS; exact BD
            | exact STC| exact AEF| exact MU| exact WM| exact MI].
  unfold fresh_vmcS, S_FNV_BASIS. vat_close. exact V.
Qed.

 
 
 

 
Definition zgrantS {T H : Type} (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

Lemma set_arena_wfS : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

Section ZHelpS.
  Context {rc : runConstT}.

Lemma rheap_pres_reflS : forall LB SP m, rheap_pres LB SP m m.
Proof using. intros LB SP m a _ _. split; [reflexivity| intros W; exact W]. Qed.

 
Definition vwin_alS (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.
Definition r3_winS (SPF : Z) (a : Z) : Prop := vwin_alS (SPF + 480) a \/ PDSL_STATICS + 8 <= a < PDSL_STATICS + 40.
 
Definition sys_winS (a : Z) : Prop := TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent.

 
Lemma zinl_pres_grantS : forall s0 s1 LB SPF lo0 A n p (W : list (Z * Z)) m m0 m2 m',
  RHEAP s0 LB m -> rpres LB SPF (r3_winS SPF) m m0 -> rheap_pres LB SPF m0 m2 ->
  munch ((A, A + n) :: W) m2 m' -> wmono psegsS m2 m' ->
  Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> r3_winS SPF a) W ->
  RHEAP s1 ((p, A, n) :: LB) m' -> ATOP <= lo0 -> AddrPS.img_hi <= lo0 -> lo0 <= SPF ->
  rpres LB SPF (r3_winS SPF) m m'.
Proof using.
  intros s0 s1 LB SPF lo0 A n p W m m0 m2 m' HP P0 PR MU WM FW HP' CE GT LO. intros a Ha HC NV.
  destruct (P0 a Ha HC NV) as [E0 W0]. destruct (PR a Ha HC) as [E1 W1].
  assert (OUTW : outside W a).
  { clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. intros In1. apply NV. apply F1. exact In1. }
  assert (OUT : outside ((A, A + n) :: W) a).
  { cbn. split; [| exact OUTW]. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP' (or_introl eq_refl)) as BR. cbn in BR.
    destruct BR as (B1 & B2 & B3 & B4 & B5).
    destruct HC as [HC|[HC|HC]].
    - lia.
    - destruct HC as [HC _]. lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as ND. cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
      assert (NE : blk_id (p, A, n) <> blk_id b).
      { intros E. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP' (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn in DJ. lia. }
  split.
  - rewrite <- E0, <- E1. apply MU. rewrite wa_unsigned by lia. exact OUT.
  - intros Wv. apply WM. apply W1. apply W0. exact Wv.
Qed.

 
Lemma sys_cells_rpres_trS : forall LB SP (X : Z -> Prop) m m' (z : SysState.sysS),
  rpres LB SP X m m' -> (forall a, sys_winS a -> ~ X a) ->
  TrampSysStmtS.sys_cells m z -> TrampSysStmtS.sys_cells m' z.
Proof using.
  intros LB SP X m m' z PR NX SC. unfold TrampSysStmtS.sys_cells in *.
  eapply (SysCellsP.sys_cells_magree psegsS AddrPS.d_fabsent sys_winS m m' z); [| intros a Ha; exact Ha| exact SC].
  intros a Ha Hs. apply PR; [exact Ha| | apply NX; exact Hs].
  right; left. unfold sys_winS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Hs.
  unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
Qed.

End ZHelpS.

Lemma blk_cells_sizeS : forall a b n bs, 0 <= n -> Z.of_nat (cells_size [C8 a; C8 b; CB (Z.to_nat n) bs]) = 16 + n.
Proof. intros a b n bs N0. unfold cells_size. cbn [csize fold_right]. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. cbn. lia. Qed.

Lemma LzS_BUF : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.
Lemma LzS_LIVE : DSL_LIVE_MAX DslZlib.Lz = 4194304%N. Proof. reflexivity. Qed.
Lemma LzS_HDR : DSL_ARENA_HDR DslZlib.Lz = 16%N. Proof. reflexivity. Qed.

Section R3S.
  Context {rc : runConstT}.
  Hypothesis MALLOCE : RMallocE.rmalloc_stmt_e.
  Hypothesis TSR : TrampSysStmtS.tramp_sysm_reset_stmtS.

   
  Definition BCS (arena total : Z) : list cell :=
    [C8 (Z_to_bv 64 arena); C8 (Z_to_bv 64 total); CB (Z.to_nat (total - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (total - 16)))].

  

  Definition zinl_postS (SPF lo B total pc : Z) (x8v : Z) (x25 x3 x26 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (k : sconst) (af rep : Z) (stc' : list cell) (errv : word)
      (m : word -> option byte) (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte),
      r = (true, zgrantS d p total)
      /\ ms' = MS (slregs SPF y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 x8v) (Z_to_bv 64 (mv_live v + total))
                          y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (A + 16)) x25 x26 y28 y29 y30 y31)
                  F (Z_to_bv 64 pc) fc None m' (seg_rom psegsS)
      /\ VAT psegsS m' (SPF + 480) (set_arena v A (mv_live v + total)) /\ rblock_range A total
      /\ RHEAP st' ((p, A, total) :: LB) m'
      /\ rw_cells psegsS m' A (BCS (mv_arena v) total)
      /\ rw_cells psegsS m' (SPF + 72) (const_cellsS k af rep)
      /\ rw_cells psegsS m' PDSL_STATICS stc'
      /\ mem_inv psegsS m' /\ stk psegsS m' lo SPF /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ ~ RMallocE.rbrk_untried st'
      /\ rpres LB SPF (r3_winS SPF) m m'.

   
  Lemma tr_Z1S : forall (SPF lo B af rep : Z) (k : sconst) (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsS m (SPF + 480) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 8208 <= 4194304 ->
    rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) -> rw_cells psegsS m PDSL_STATICS stc -> cells_size stc = 88%nat ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1232 <= B -> B <= 2^47 -> stk psegsS m lo SPF -> ATOP <= lo -> AddrPS.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsS m RERRNO [C4 errv] -> ~ RMallocE.rbrk_untried st -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 8192) d) st
          (zinl_postS SPF lo B 8208 S_ZB2 0x4010 (Z_to_bv 64 0x2010) x3 x26 F fc v d st LB k af rep stc errv m)
          (MS (slregs SPF x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 0x4010) x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 S_ZB1) fc None m (seg_rom psegsS)).
  Proof using MALLOCE.
    intros until x31. intros V WF LIVE L0 LCAP BD STC STS HP AUX BB B47 ST CEIL GT LO SP16 ERR NU MI FRM.
    unfold slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB1, S_ZB2, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *.
    assert (HPE : PAEF_EXT = AddrPS.d_aef_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrPS.d_aef_armed) by reflexivity.
    assert (HPS : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity.
    assert (HRE : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold DslPrimD.dsl_zalloc. rewrite LzS_BUF, LzS_LIVE, LzS_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 8192)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cellsS in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP in BD.
     
    apply implM_prefix.
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 8192))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
     
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 8192)) with 8208 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        RMallocE.rmalloc_post_e (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x228))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP)
                     (Z_to_bv 64 0x4010) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 0) (Z_to_bv 64 16)
                     (Z_to_bv 64 1099511628211) (Z_to_bv 64 255) (Z_to_bv 64 1469598103934665603) (Z_to_bv 64 0x2010) x26 (Z_to_bv 64 (SPF + 672))
                     F fc st LB 8208 lo B _ errv (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold RMallocE.rmalloc_stmt_e in MALLOCE.
        eapply (MALLOCE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 8208 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + exact HP.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) by reflexivity. exact ERR.
        + exact MI.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR & EE & TRI).
    cbn [RMallocE.rmalloc_errno_e] in EE. destruct EE as [EE|[UT _]]; [subst errv2| contradiction].
    pose proof (TRI NU) as NU2. clear TRI.
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x228)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x228)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
     
    assert (V2 : rw_cells psegsS m2 (SPF + 480) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; exact V| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegsS m2 (SPF + 72) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    assert (STC2 : rw_cells psegsS m2 PDSL_STATICS stc).
    { eapply rheap_pres_rw_cells; [exact HPR| exact STC|]. right; left. rewrite STS. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia. }
    clear V BD STC ST MI ERR.
    pose proof (munch_refl [(A, A + 8208); (SPF + 480 + 176, SPF + 480 + 192)] m2) as MU2. pose proof (wmono_refl psegsS m2) as WM2.
    apply implM_modify_ret.
     
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity.
    assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.
    call (memset_specZ A 0 8208); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 8208) with (Z.to_nat (16 + 8192)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    apply evt_done. unfold zinl_postS, slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB2, PDSL_STATICS, RERRNO. do 18 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 8208); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BCS. change (8208 - 16) with 8192.
             apply (proj2 (rw_cells_app psegsS _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cellsS. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].
             unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|]. split; [exact NU2|].
    eapply (zinl_pres_grantS st s' LB SPF lo A 8208 p [(SPF + 480 + 176, SPF + 480 + 192)] m m m2);
      [exact HP| apply rpres_refl| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_trans; [apply rheap_pres_reflS| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_alS. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 8208); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  

  Lemma tr_Z2S : forall (SPF lo B af rep : Z) (k : sconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p1v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsS m (SPF + 480) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 16400 <= 4194304 -> 0 <= p1v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) ->
    rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1232 <= B -> B <= 2^47 -> stk psegsS m lo SPF -> ATOP <= lo -> AddrPS.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsS m RERRNO [C4 errv] -> ~ RMallocE.rbrk_untried st -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 16384) d) st
          (zinl_postS SPF lo B 16400 S_ZB3 0x4010 x25 x3 x26 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 p1v scout scdict scwin ihdr) errv m)
          (MS (slregs SPF x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_live v)) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 p1v) x25 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 S_ZB2) fc None m (seg_rom psegsS)).
  Proof using MALLOCE.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR NU MI FRM.
    assert (HPS : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity. assert (HPE : PAEF_EXT = AddrPS.d_aef_ext) by reflexivity.
    assert (HPB : PAEF_BLOCK = AddrPS.d_aef_armed) by reflexivity.
    unfold slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB2, S_ZB3, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 16)] m) as MU. pose proof (wmono_refl psegsS m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite LzS_BUF, LzS_LIVE, LzS_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 16384)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cellsS in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP in BD.
     
    apply implM_prefix.
    zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 16384))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
     
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 16384)) with 16400 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        RMallocE.rmalloc_post_e (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x284))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP)
                     (Z_to_bv 64 0x4010) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 p1v) (Z_to_bv 64 16)
                     (Z_to_bv 64 1099511628211) (Z_to_bv 64 255) (Z_to_bv 64 1469598103934665603) x25 x26 (Z_to_bv 64 (SPF + 672))
                     F fc st LB 16400 lo B _ errv (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold RMallocE.rmalloc_stmt_e in MALLOCE.
        eapply (MALLOCE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 16400 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR & EE & TRI).
    cbn [RMallocE.rmalloc_errno_e] in EE. destruct EE as [EE|[UT _]]; [subst errv2| contradiction].
    pose proof (TRI NU) as NU2. clear TRI.
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_winS SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x284)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x284)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegsS m2 (SPF + 480) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegsS m2 (SPF + 72) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegsS m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 16400); (SPF + 480 + 176, SPF + 480 + 192)] m2) as MU2. pose proof (wmono_refl psegsS m2) as WM2.
    apply implM_modify_ret.
     
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity.
    assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.
    call (memset_specZ A 0 16400); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 16400) with (Z.to_nat (16 + 16384)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_postS, slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB3, PDSL_STATICS, RERRNO. do 18 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 16400); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BCS. change (16400 - 16) with 16384.
             apply (proj2 (rw_cells_app psegsS _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cellsS. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].
             unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|]. split; [exact NU2|].
    eapply (zinl_pres_grantS st s' LB SPF lo A 16400 p [(SPF + 480 + 176, SPF + 480 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_alS. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 16400); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  

  Lemma tr_Z3S : forall (SPF lo B af rep : Z) (k : sconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p2v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsS m (SPF + 480) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 -> 0 <= p2v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) ->
    rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1232 <= B -> B <= 2^47 -> stk psegsS m lo SPF -> ATOP <= lo -> AddrPS.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsS m RERRNO [C4 errv] -> ~ RMallocE.rbrk_untried st -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_postS SPF lo B 32784 S_ZB4 0x8010 x25 x3 x26 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 scin p2v scdict scwin ihdr) errv m)
          (MS (slregs SPF x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 (mv_live v)) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 p2v) x25 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 S_ZB3) fc None m (seg_rom psegsS)).
  Proof using MALLOCE.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR NU MI FRM.
    unfold slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB3, S_ZB4, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 16, PDSL_STATICS + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite LzS_BUF, LzS_LIVE, LzS_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 32768)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cellsS in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP in BD.
     
    apply implM_prefix.
    zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 32768))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
     
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 32768)) with 32784 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        RMallocE.rmalloc_post_e (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x2e4))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP)
                     (Z_to_bv 64 0x8010) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 p2v) (Z_to_bv 64 16)
                     (Z_to_bv 64 1099511628211) (Z_to_bv 64 255) (Z_to_bv 64 1469598103934665603) x25 x26 (Z_to_bv 64 (SPF + 672))
                     F fc st LB 32784 lo B _ errv (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold RMallocE.rmalloc_stmt_e in MALLOCE.
        eapply (MALLOCE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 32784 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR & EE & TRI).
    cbn [RMallocE.rmalloc_errno_e] in EE. destruct EE as [EE|[UT _]]; [subst errv2| contradiction].
    pose proof (TRI NU) as NU2. clear TRI.
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_winS SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x2e4)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x2e4)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegsS m2 (SPF + 480) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegsS m2 (SPF + 72) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegsS m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 32784); (SPF + 480 + 176, SPF + 480 + 192)] m2) as MU2. pose proof (wmono_refl psegsS m2) as WM2.
    apply implM_modify_ret.
     
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity.
    assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.
    call (memset_specZ A 0 32784); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 32784) with (Z.to_nat (16 + 32768)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_postS, slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB4, PDSL_STATICS, RERRNO. do 18 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BCS. change (32784 - 16) with 32768.
             apply (proj2 (rw_cells_app psegsS _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cellsS. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].
             unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|]. split; [exact NU2|].
    eapply (zinl_pres_grantS st s' LB SPF lo A 32784 p [(SPF + 480 + 176, SPF + 480 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_alS. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  

  Lemma tr_Z4S : forall (SPF lo B af rep : Z) (k : sconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p3v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsS m (SPF + 480) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 -> 0 <= p3v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) ->
    rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1232 <= B -> B <= 2^47 -> stk psegsS m lo SPF -> ATOP <= lo -> AddrPS.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsS m RERRNO [C4 errv] -> ~ RMallocE.rbrk_untried st -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_postS SPF lo B 32784 S_ZRT 0x8010 x25 x3 x26 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 scin scout p3v scwin ihdr) errv m)
          (MS (slregs SPF x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 0x8010) (Z_to_bv 64 (mv_live v)) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 p3v) x25 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 S_ZB4) fc None m (seg_rom psegsS)).
  Proof using MALLOCE.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR NU MI FRM.
    unfold slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZB4, S_ZRT, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 24, PDSL_STATICS + 32)] m) as MU. pose proof (wmono_refl psegsS m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite LzS_BUF, LzS_LIVE, LzS_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 32768)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cellsS in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP in BD.
     
    apply implM_prefix.
    zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 32768))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
     
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 32768)) with 32784 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        RMallocE.rmalloc_post_e (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x340))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP)
                     (Z_to_bv 64 0x8010) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 p3v) (Z_to_bv 64 16)
                     (Z_to_bv 64 1099511628211) (Z_to_bv 64 255) (Z_to_bv 64 1469598103934665603) x25 x26 (Z_to_bv 64 (SPF + 672))
                     F fc st LB 32784 lo B _ errv (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold RMallocE.rmalloc_stmt_e in MALLOCE.
        eapply (MALLOCE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 32784 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR & EE & TRI).
    cbn [RMallocE.rmalloc_errno_e] in EE. destruct EE as [EE|[UT _]]; [subst errv2| contradiction].
    pose proof (TRI NU) as NU2. clear TRI.
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace ((addr! (AddrPS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrPS.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_winS SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x340)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x340)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegsS m2 (SPF + 480) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegsS m2 (SPF + 72) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegsS m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 32784); (SPF + 480 + 176, SPF + 480 + 192)] m2) as MU2. pose proof (wmono_refl psegsS m2) as WM2.
    apply implM_modify_ret.
     
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrPS.d_dsl_alloc_armed) by reflexivity.
    assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.
    call (memset_specZ A 0 32784); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 32784) with (Z.to_nat (16 + 32768)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_postS, slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_ZRT, PDSL_STATICS, RERRNO. do 18 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BCS. change (32784 - 16) with 32768.
             apply (proj2 (rw_cells_app psegsS _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cellsS. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].
             unfold S_IHDR, S_RSTDOUT, S_FMT_SHORT, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|]. split; [exact NU2|].
    eapply (zinl_pres_grantS st s' LB SPF lo A 32784 p [(SPF + 480 + 176, SPF + 480 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_alS. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

   
   
   
  Lemma tsr_atS : forall (SPF lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (sy : SysState.sysS),
    0 <= SPF < 2^64 -> TrampSysStmtS.sys_cells m sy -> stk psegsS m lo SPF -> lo <= SPF - 16 -> mem_inv psegsS m ->
    AddrPS.d_fabsent + 1624 <= SPF - 16 -> 164 <= bv_unsigned tp ->
    evt psegsS (fun ms' => exists (r : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
                   ms' = MS (mkR ra (Z_to_bv 64 SPF) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3' t4' t5' t6')
                              F (ret_pc ra) fc None m' (seg_rom psegsS)
                   /\ munch [(SPF - 16, SPF); (AddrPS.d_fabsent - 1054208, AddrPS.d_fabsent + 1624)] m m'
                   /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo SPF /\ TrampSysStmtS.sys_cells m' (SysState.sysm_reset sy))
        (MS (mkR ra (Z_to_bv 64 SPF) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_tramp_sysm_reset) fc None m (seg_rom psegsS)).
  Proof using TSR.
    intros until sy. intros SPR SC ST LO MI SE TP.
    eapply evt_mono; [eapply (TSR ra (Z_to_bv 64 SPF) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sy lo)|].
    - unfold TrampSysStmt.sys_pre, TrampSysStmt.SYS_END, TrampSysStmt.PLAN_TAB. rewrite (unsigned_lit SPF) by lia.
      split; [exact SC|]. split; [exact ST|]. split; [lia|]. split; [exact MI|]. split; [left; lia| exact TP].
    - cbv beta. intros ms' (r & PO). unfold TrampSysStmt.sys_post in PO. cbv beta in PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & SC').
      rewrite (unsigned_lit SPF) in MU, ST' by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in MU. cbn [app] in MU.
      exists r, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'| exact SC'].
  Qed.

   
   
   
  

  Definition zt_begunS (t : DslZlibS.zt) : DslZlibS.zt :=
    {| DslZlibS.zt_in_ok := true; DslZlibS.zt_out_ok := true; DslZlibS.zt_dict_ok := true; DslZlibS.zt_win_ok := true;
       DslZlibS.zt_win := DslZlibS.zt_win DslZlibS.zt_init; DslZlibS.zt_ihdr := 0; DslZlibS.zt_next_hid := 1;
       DslZlibS.zt_heads := []; DslZlibS.zt_ibufs := [];
       DslZlibS.zt_sys := SysState.sysm_reset (DslZlibS.zt_sys t); DslZlibS.zt_errno := DslZlibS.zt_errno t |}.

  Definition begun_dS (d : DS) (p1 p2 p3 p4 : bptr) : DS :=
    sd_t (zgrantS (zgrantS (zgrantS (zgrantS d p1 8208) p2 16400) p3 32784) p4 32784) (zt_begunS (d_t d)).

  Definition tr_R3_postS (SPF lo B : Z) (x3 x26 : word) (F : bvmap 5 word) (fc : bv 32) (k : sconst) (an af rep : Z) (d : DS)
      (st : PState) (LB : list block) (armed far : Z) (pad1 pad2 : list byte) (bits : word) (sy : SysState.sysS) (errv : word)
      (m : word -> option byte) (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte),
      snd r = begun_dS d p1 p2 p3 p4
      /\ ms' = MS (slregs SPF y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 0x8010)
                          (Z_to_bv 64 (Z.b2z (0 <? pk_pay_len k))) (Z_to_bv 64 (pk_pay_len k)) (Z_to_bv 64 0) y13 y14 y15 y16 y17
                          (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 0x2010) x26 y28 y29 y30 y31)
                  F (Z_to_bv 64 (if 0 <? pk_pay_len k then S_LOOP_HEAD else S_UNREACHED)) fc None m' (seg_rom psegsS)
      /\ VAT psegsS m' (SPF + 480) (set_arena (fresh_vmcS k an) A4 (8208 + 16400 + 32784 + 32784))
      /\ rblock_range A1 8208 /\ rblock_range A2 16400 /\ rblock_range A3 32784 /\ rblock_range A4 32784
      /\ RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m'
      /\ rw_cells psegsS m' A1 (BCS 0 8208) /\ rw_cells psegsS m' A2 (BCS A1 16400) /\ rw_cells psegsS m' A3 (BCS A2 32784)
      /\ rw_cells psegsS m' A4 (BCS A3 32784)
      /\ rw_cells psegsS m' (SPF + 72) (const_cellsS k af rep)
      /\ rw_cells psegsS m' PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ rw_cells psegsS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]
      /\ TrampSysStmtS.sys_cells m' (SysState.sysm_reset sy)
      /\ mem_inv psegsS m' /\ stk psegsS m' lo SPF /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ ~ RMallocE.rbrk_untried st'
      /\ rpres LB SPF (fun a => r3_winS SPF a \/ sys_winS a) m m'.

  Local Ltac ridebS ZP H blk := eapply rpres_rw_cells; [exact ZP| exact H| right; right; exists blk; split; [cbn [In]; repeat (first [left; reflexivity| right])| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]
                                                      | unfold BCS; rewrite blk_cells_sizeS by lia; unfold r3_winS, vwin_alS, PDSL_STATICS; intros; lia].
  Local Ltac rideaS ZP H := eapply rpres_rw_cells; [exact ZP| exact H| right; left; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                                  | unfold r3_winS, vwin_alS, PAEF_BLOCK, PDSL_STATICS; cbn; intros; lia].

  Lemma tr_R3S : forall (SPF lo B an af rep : Z) (k : sconst) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (bits : word) (sy : SysState.sysS) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
    let v := fresh_vmcS k an in
    AddrPS.img_hi + RMALLOC_STACK <= SPF -> SPF + 1232 <= B -> B <= 2^47 -> SPF mod 16 = 0 -> pconst_okS k -> 0 <= an < 2^31 ->
    d_live d = 0 -> d_arena d = [] ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
    0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
    VAT psegsS m (SPF + 480) v -> rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) ->
    rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    rw_cells psegsS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> TrampSysStmtS.sys_cells m sy ->
    RHEAP st LB m -> rauxv_ok m B -> stk psegsS m lo SPF -> ATOP <= lo -> AddrPS.img_hi <= lo -> lo <= SPF - RMALLOC_STACK ->
    rw_cells psegsS m RERRNO [C4 errv] -> ~ RMallocE.rbrk_untried st -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (z_beginS raw_malloc d) st
          (tr_R3_postS SPF lo B x3 x26 F fc k an af rep d st LB armed far pad1 pad2 bits sy errv m)
          (MS (slregs SPF x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 0x4010) x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 S_ZB1) fc None m (seg_rom psegsS)).
  Proof using MALLOCE TSR.
    intros until x31. cbv zeta. intros SP0 BB B47 SP16 KOK AN DL DA L1 L2 AR FR SC1 SC2 SC3 SC4 V BD STC AEF SYC HP AUX ST CEIL GT LO ERR NU MI FRM.
    pose proof LO as LO'. unfold RMALLOC_STACK in LO', SP0.
    pose proof (fresh_vmcS_wf k an KOK AN) as WF.
    unfold z_beginS.
     
    eapply implMD_bind.
    { eapply (tr_Z1S SPF lo B af rep k (fresh_vmcS k an) d st LB _ m F fc errv);
        [exact V| exact WF| cbn; lia| cbn; lia| cbn; lia| exact BD| exact STC| reflexivity| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO
        | exact SP16| exact ERR| exact NU| exact MI| exact FRM]. }
    cbv beta. intros a1 d1 st1 ms1 PO.
    destruct PO as (p1 & A1 & u11 & u15 & u16 & u17 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v18 & v19 & v1a & v1b & m1 & E & -> & V1 & BR1 & HP1 & BLK1 & BD1 & STC1 & MI1 & ST1 & ERR1 & AUX1 & SOE1 & NU1 & ZP1).
    injection E as Ed Ea. subst a1 d1.
    change (rw_cells psegsS m1 A1 (BCS 0 8208)) in BLK1. change (VAT psegsS m1 (SPF + 480) (set_arena (fresh_vmcS k an) A1 8208)) in V1.
    assert (AEF1 : rw_cells psegsS m1 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (rideaS ZP1 AEF).
    pose proof BR1 as (B1a & B1b & B1c & B1d & B1e).
    assert (WF1 : vmc_wf (set_arena (fresh_vmcS k an) A1 8208)) by (apply set_arena_wfS; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V BD STC AEF HP AUX ST ERR MI.
     
    eapply implMD_bind.
    { eapply (tr_Z2S SPF lo B af rep k (set_arena (fresh_vmcS k an) A1 8208) _ st1 ((p1, A1, 8208) :: LB) armed far (A1 + 16) scin scout scdict scwin pad1 pad2 _ m1 F fc errv);
        [exact V1| exact WF1| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD1| exact STC1| exact HP1| exact AUX1| exact BB| exact B47
        | exact ST1| exact CEIL| exact GT| exact LO| exact SP16| exact ERR1| exact NU1| exact MI1| exact FRM]. }
    cbv beta. intros a2 d2 st2 ms2 PO.
    destruct PO as (p2 & A2 & u21 & u25 & u26 & u27 & v21 & v22 & v23 & v24 & v25 & v26 & v27 & v28 & v29 & v2a & v2b & m2 & E & -> & V2 & BR2 & HP2 & BLK2 & BD2 & STC2 & MI2 & ST2 & ERR2 & AUX2 & SOE2 & NU2 & ZP2).
    injection E as Ed Ea. subst a2 d2.
    change (rw_cells psegsS m2 A2 (BCS A1 16400)) in BLK2. change (VAT psegsS m2 (SPF + 480) (set_arena (fresh_vmcS k an) A2 24608)) in V2.
    assert (AEF2 : rw_cells psegsS m2 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (rideaS ZP2 AEF1).
    assert (BLK1' : rw_cells psegsS m2 A1 (BCS 0 8208)) by (ridebS ZP2 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    pose proof BR2 as (B2a & B2b & B2c & B2d & B2e).
    assert (WF2 : vmc_wf (set_arena (fresh_vmcS k an) A2 24608)) by (apply set_arena_wfS; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V1 WF1 BD1 STC1 AEF1 HP1 AUX1 ST1 ERR1 MI1 NU1.
     
    eapply implMD_bind.
    { eapply (tr_Z3S SPF lo B af rep k (set_arena (fresh_vmcS k an) A2 24608) _ st2 ((p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A2 + 16) (A1 + 16) scout scdict scwin pad1 pad2 _ m2 F fc errv);
        [exact V2| exact WF2| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD2| exact STC2| exact HP2| exact AUX2| exact BB| exact B47
        | exact ST2| exact CEIL| exact GT| exact LO| exact SP16| exact ERR2| exact NU2| exact MI2| exact FRM]. }
    cbv beta. intros a3 d3 st3 ms3 PO.
    destruct PO as (p3 & A3 & u31 & u35 & u36 & u37 & v31 & v32 & v33 & v34 & v35 & v36 & v37 & v38 & v39 & v3a & v3b & m3 & E & -> & V3 & BR3 & HP3 & BLK3 & BD3 & STC3 & MI3 & ST3 & ERR3 & AUX3 & SOE3 & NU3 & ZP3).
    injection E as Ed Ea. subst a3 d3.
    change (rw_cells psegsS m3 A3 (BCS A2 32784)) in BLK3. change (VAT psegsS m3 (SPF + 480) (set_arena (fresh_vmcS k an) A3 57392)) in V3.
    assert (AEF3 : rw_cells psegsS m3 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (rideaS ZP3 AEF2).
    assert (BLK1' : rw_cells psegsS m3 A1 (BCS 0 8208)) by (ridebS ZP3 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsS m3 A2 (BCS A1 16400)) by (ridebS ZP3 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    pose proof BR3 as (B3a & B3b & B3c & B3d & B3e).
    assert (WF3 : vmc_wf (set_arena (fresh_vmcS k an) A3 57392)) by (apply set_arena_wfS; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V2 WF2 BD2 STC2 AEF2 HP2 AUX2 ST2 ERR2 MI2 NU2.
     
    eapply implMD_bind.
    { eapply (tr_Z4S SPF lo B af rep k (set_arena (fresh_vmcS k an) A3 57392) _ st3 ((p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A3 + 16) (A1 + 16) (A2 + 16) scdict scwin pad1 pad2 _ m3 F fc errv);
        [exact V3| exact WF3| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD3| exact STC3| exact HP3| exact AUX3| exact BB| exact B47
        | exact ST3| exact CEIL| exact GT| exact LO| exact SP16| exact ERR3| exact NU3| exact MI3| exact FRM]. }
    cbv beta. intros a4 d4 st4 ms4 PO.
    destruct PO as (p4 & A4 & u41 & u45 & u46 & u47 & v41 & v42 & v43 & v44 & v45 & v46 & v47 & v48 & v49 & v4a & v4b & m4 & E & -> & V4 & BR4 & HP4 & BLK4 & BD4 & STC4 & MI4 & ST4 & ERR4 & AUX4 & SOE4 & NU4 & ZP4).
    injection E as Ed Ea. subst a4 d4.
    change (rw_cells psegsS m4 A4 (BCS A3 32784)) in BLK4. change (VAT psegsS m4 (SPF + 480) (set_arena (fresh_vmcS k an) A4 (8208 + 16400 + 32784 + 32784))) in V4.
    assert (AEF4 : rw_cells psegsS m4 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (rideaS ZP4 AEF3).
    assert (BLK1' : rw_cells psegsS m4 A1 (BCS 0 8208)) by (ridebS ZP4 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsS m4 A2 (BCS A1 16400)) by (ridebS ZP4 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegsS m4 A3 (BCS A2 32784)) by (ridebS ZP4 BLK3 (p3, A3, 32784)). clear BLK3. rename BLK3' into BLK3.
    pose proof BR4 as (B4a & B4b & B4c & B4d & B4e).
    clear V3 WF3 BD3 STC3 AEF3 HP3 AUX3 ST3 ERR3 MI3 NU3.
     
    cbv beta. unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput, DslPrimD.modify. apply implMD_modify.
    unfold fresh_vmcS in V4. vat_open V4.
    unfold slregs, S_VH_OFF, S_VH_END, statics_cells in *. unfold PDSL_STATICS, PAEF_BLOCK, RERRNO, S_LOOP_HEAD, S_UNREACHED, S_ZRT in *.
     
    assert (KEEP : True -> rw_cells psegsS m4 A1 (BCS 0 8208) /\ rw_cells psegsS m4 A2 (BCS A1 16400) /\ rw_cells psegsS m4 A3 (BCS A2 32784) /\ rw_cells psegsS m4 A4 (BCS A3 32784))
      by (intros _; exact (conj BLK1 (conj BLK2 (conj BLK3 BLK4)))).
    clear BLK1 BLK2 BLK3 BLK4. pose proof (munch_refl [(PDSL_STATICS + 32, PDSL_STATICS + 40)] m4) as MU. pose proof (wmono_refl psegsS m4) as WM. unfold PDSL_STATICS in MU.
    zstep.
    name_mem m4'.
    destruct (KEEP I) as (BLK1 & BLK2 & BLK3 & BLK4). clear KEEP.
    assert (BLK1' : rw_cells psegsS m4' A1 (BCS 0 8208)) by (eapply rw_cells_transport; [exact BLK1| exact MU| exact WM| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsS m4' A2 (BCS A1 16400)) by (eapply rw_cells_transport; [exact BLK2| exact MU| exact WM| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegsS m4' A3 (BCS A2 32784)) by (eapply rw_cells_transport; [exact BLK3| exact MU| exact WM| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK3. rename BLK3' into BLK3.
    assert (BLK4' : rw_cells psegsS m4' A4 (BCS A3 32784)) by (eapply rw_cells_transport; [exact BLK4| exact MU| exact WM| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK4. rename BLK4' into BLK4.
    assert (HP4' : RHEAP st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m4').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MU| exact WM|]. constructor; [| constructor].
      right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    assert (AUX4' : rauxv_ok m4' B) by (eapply rauxv_ok_frame; [exact AUX4| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]).
    assert (ST4' : stk psegsS m4' lo SPF) by (first [exact ST4| eapply stk_transport_disjoint; [exact ST4| exact MU| exact WM| cbn; lia]]). clear ST4.
    assert (ZP4' : rpres LB SPF (r3_winS SPF) m m4').
    { eapply rpres_trans; [exact ZP1|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP2| apply Z.le_refl| intros b Hb; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP3| apply Z.le_refl| intros b Hb; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP4| apply Z.le_refl| intros b Hb; right; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_weaken; [eapply (rpres_of_munch st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) SPF lo); [exact HP4| exact MU| exact WM| | exact CEIL| exact GT]
                           | apply Z.le_refl| intros b Hb; right; right; right; right; exact Hb| intros a Xa; exact Xa].
      constructor; [left; unfold r3_winS, vwin_alS, PDSL_STATICS; cbn; intros a Ha; right; lia| constructor]. }
    assert (SY4 : TrampSysStmtS.sys_cells m4' sy).
    { eapply (sys_cells_rpres_trS LB SPF (r3_winS SPF) m m4'); [exact ZP4'| | exact SYC].
      unfold sys_winS, r3_winS, vwin_alS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, PDSL_STATICS. intros a Ha [Xa|Xa]; lia. }
    clear HP4 AUX4 ZP4 MU WM SYC.
    pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
     
    zstep.
    eapply evt_cut; [eapply (tsr_atS SPF lo); [lia| exact SY4| exact ST4'| lia| exact MI4| lia| rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; lia]|].
    cbv beta. intros ms' (r0 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m5 & -> & MU5 & WM5 & MI5 & ST5 & SY5).
    try (replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x384)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x384)))
           by (symmetry; apply ret_pc_even; [lia| reflexivity])).
    assert (BLK1' : rw_cells psegsS m5 A1 (BCS 0 8208)) by (eapply rw_cells_transport; [exact BLK1| exact MU5| exact WM5| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsS m5 A2 (BCS A1 16400)) by (eapply rw_cells_transport; [exact BLK2| exact MU5| exact WM5| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegsS m5 A3 (BCS A2 32784)) by (eapply rw_cells_transport; [exact BLK3| exact MU5| exact WM5| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK3. rename BLK3' into BLK3.
    assert (BLK4' : rw_cells psegsS m5 A4 (BCS A3 32784)) by (eapply rw_cells_transport; [exact BLK4| exact MU5| exact WM5| unfold BCS; rewrite blk_cells_sizeS by lia; cbn; lia]).
    clear BLK4. rename BLK4' into BLK4.
    assert (AEF5 : rw_cells psegsS m5 (AddrPS.d_aef_armed + 4) [C4 bits; C4 (Z_to_bv 64 an)])
      by (eapply rw_cells_transport; [exact AEF4| exact MU5| exact WM5| cbn; lia]).
    assert (ERR5 : rw_cells psegsS m5 (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv])
      by (eapply rw_cells_transport; [exact ERR4| exact MU5| exact WM5| cbn; lia]).
    lazymatch type of BD4 with rw_cells _ _ _ ?cs =>
      assert (BD5 : rw_cells psegsS m5 (SPF + 72) cs) by (eapply rw_cells_transport; [exact BD4| exact MU5| exact WM5| cbn; lia]) end.
    lazymatch type of STC4 with rw_cells _ _ _ ?cs =>
      assert (STC5 : rw_cells psegsS m5 AddrPS.d_dsl_alloc_armed cs) by (eapply rw_cells_transport; [exact STC4| exact MU5| exact WM5| cbn; lia]) end.
    lazymatch type of V4 with rw_cells _ _ _ ?cs =>
      assert (V5 : rw_cells psegsS m5 (SPF + 480) cs) by (eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| cbn; lia]) end.
    assert (HP5 : RHEAP st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m5).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4'| exact MU5| exact WM5|]. constructor; [left; cbn; lia| constructor; [| constructor]].
      right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    assert (AUX5 : rauxv_ok m5 B)
      by (eapply rauxv_ok_frame; [exact AUX4'| exact MU5| exact WM5|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]).
    assert (ZP5 : rpres LB SPF (fun a => r3_winS SPF a \/ sys_winS a) m m5).
    { eapply rpres_trans; [eapply rpres_weaken; [exact ZP4'| apply Z.le_refl| intros b Hb; exact Hb| intros a Xa; left; exact Xa]|].
      eapply rpres_weaken; [eapply (rpres_of_munch st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) SPF lo); [exact HP4'| exact MU5| exact WM5| | exact CEIL| exact GT]
                           | apply Z.le_refl| intros b Hb; right; right; right; right; exact Hb| intros a Xa; exact Xa].
      constructor; [right; cbn; lia| constructor; [left; cbn; intros a Ha; right; unfold sys_winS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia| constructor]]. }
    clear V4 BD4 STC4 AEF4 ERR4 HP4' AUX4' ZP4' MI4 ST4' SY4 MU5 WM5.
     
    zstep. zstep. zstep.
    assert (POSTTAC : forall (pcv : Z) (a0w : word) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) mst (r : unit * DS),
      snd r = begun_dS d p1 p2 p3 p4 ->
      pcv = (if 0 <? pk_pay_len k then (addr! (AddrPS.f_target_run + 0x394)) else (addr! (AddrPS.f_target_run + 0xcc4))) ->
      a0w = Z_to_bv 64 (Z.b2z (0 <? pk_pay_len k)) ->
      mst = MS (mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 0x8010) (Z_to_bv 64 AddrPS.d_dsl_alloc_armed)
                    a0w (Z_to_bv 64 (pk_pay_len k)) (Z_to_bv 64 0) y13 y14 y15 y16 y17
                    (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 16) (Z_to_bv 64 1099511628211) (Z_to_bv 64 255)
                    (Z_to_bv 64 1469598103934665603) (Z_to_bv 64 0x2010) x26 (Z_to_bv 64 (SPF + 672)) y28 y29 y30 y31)
                F (Z_to_bv 64 pcv) fc None m5 (seg_rom psegsS) ->
      tr_R3_postS SPF lo B x3 x26 F fc k an af rep d st LB armed far pad1 pad2 bits sy errv m r st4 mst).
    { intros pcv a0w y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 mst r Er Epc Ea0 ->.
      unfold tr_R3_postS, slregs, S_VH_OFF, S_VH_END, S_LOOP_HEAD, S_UNREACHED, S_FNV_PRIME, S_FNV_BASIS, PDSL_STATICS, PAEF_BLOCK, RERRNO.
      exists p1, p2, p3, p4, A1, A2, A3, A4. do 14 eexists.
      split; [exact Er|]. split; [subst pcv a0w; reflexivity|]. split; [unfold fresh_vmcS; vat_close; exact V5|].
      split; [exact BR1|]. split; [exact BR2|]. split; [exact BR3|]. split; [exact BR4|]. split; [exact HP5|].
      split; [exact BLK1|]. split; [exact BLK2|]. split; [exact BLK3|]. split; [exact BLK4|].
      split; [exact BD5|]. split; [unfold statics_cells; exact STC5|]. split; [exact AEF5|]. split; [exact SY5|].
      split; [exact MI5|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|].
      split; [rewrite SOE4, SOE3, SOE2, SOE1; reflexivity|]. split; [exact NU4|]. exact ZP5. }
    destruct (Z.ltb_spec 0 (pk_pay_len k)) as [PLp|PL0].
    -  
      try (replace (0 <? pk_pay_len k) with true by (symmetry; apply Z.ltb_lt; exact PLp)). cbn [Z.b2z].
      zstep. try (br_f Br; clear Br). apply evt_done.
      eapply (POSTTAC (addr! (AddrPS.f_target_run + 0x394)) (Z_to_bv 64 1));
        first [reflexivity| rewrite (proj2 (Z.ltb_lt _ _) PLp); reflexivity| (match goal with |- ?g => idtac "UNSOLVED-PLp" g end; fail)].
    -  
      try (replace (0 <? pk_pay_len k) with false by (symmetry; apply Z.ltb_ge; exact PL0)). cbn [Z.b2z].
      zstep. try (br_t Br; clear Br). apply evt_done.
      eapply (POSTTAC (addr! (AddrPS.f_target_run + 0xcc4)) (Z_to_bv 64 0));
        first [reflexivity| rewrite (proj2 (Z.ltb_ge _ _) PL0); reflexivity| (match goal with |- ?g => idtac "UNSOLVED-PL0" g end; fail)].
  Qed.

End R3S.
