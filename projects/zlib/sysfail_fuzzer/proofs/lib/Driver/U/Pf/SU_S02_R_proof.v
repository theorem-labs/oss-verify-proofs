(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc EquivShared.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzTsysLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 dsl_zalloc_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_zalloc_walkE_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S02_R.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 

 
Definition fresh_vmcSU (k : suconst) (an : Z) : vmc :=
  VMC (pk_pay k) (pk_pay_len k) 0 0 0 (pk_cfg k) (pk_cfg_len k) (cfg_repeats (pk_c0 k)) (cfg_terse (pk_c0 k)) (cfg_step_max (pk_c0 k))
      0 0 0 0 0 0 3 0 0 0 an 0 0 SU_FNV_BASIS (pk_seed k) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

 
Definition pconst_okSU (k : suconst) : Prop :=
  0 <= pk_c0 k < 256 /\ 0 < pk_cfg k /\ pk_cfg k + pk_cfg_len k < 2^64 /\ 0 <= pk_cfg_len k /\ 0 <= pk_pay k < 2^64 /\ 0 <= pk_pay_len k < 2^64
  /\ 0 <= pk_seed k < 2^64.

Lemma fresh_vmcSU_wf : forall k an, pconst_okSU k -> 0 <= an < 2^31 -> vmc_wf (fresh_vmcSU k an).
Proof.
  intros k an (C0 & CF & CL & CL0 & PY & PL & SD) AN.
  pose proof (cfg_repeats_range (pk_c0 k) C0). pose proof (cfg_terse_range (pk_c0 k) C0). pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ SM].
  unfold fresh_vmcSU. split; cbn; unfold zu64, zu32, zi31; try lia.
  all: try (unfold SU_FNV_BASIS; lia).
  all: try reflexivity.
  all: try apply repeat_length.
  all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
Qed.

 
Lemma v_region_splitSU : forall m A cs, rw_cells psegsUS m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegsUS m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

 
Lemma blk_cells_sizeSU : forall a b n bs, 0 <= n -> Z.of_nat (cells_size [C8 a; C8 b; CB (Z.to_nat n) bs]) = 16 + n.
Proof. intros a b n bs N0. unfold cells_size. cbn [csize fold_right]. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. cbn. lia. Qed.

Lemma LzSU_BUF : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.
Lemma LzSU_LIVE : DSL_LIVE_MAX DslZlib.Lz = 4194304%N. Proof. reflexivity. Qed.
Lemma LzSU_HDR : DSL_ARENA_HDR DslZlib.Lz = 16%N. Proof. reflexivity. Qed.

Lemma set_arena_wfSU : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

 
Lemma vat_transportSU : forall W m m' A v, VATU m A v -> munch W m m' -> wmono psegsUS m m' -> disjoint_from W A 648 -> VATU m' A v.
Proof. intros W m m' A v H MU WM D. unfold VAT in *. eapply rw_cells_transport; [exact H| exact MU| exact WM| rewrite vcells_size; exact D]. Qed.

 


 
Lemma tr_RpreSU : forall (Q : machine_state -> Prop) (SPF rep an af s10v : Z) (k : suconst) (vold : list cell) (armed far : Z)
    (pad1 pad2 ihdr : list byte) (bits : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> SPF mod 16 = 0 -> 0 <= rep < 2^64 -> 0 <= an < 2^31 -> pconst_okSU k ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
  SUCONSTS m SPF k af -> rw_cells psegsUS m (SPF + 432) vold -> cells_size vold = 648%nat ->
  rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 ihdr) ->
  rw_cells psegsUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> mem_inv psegsUS m ->
  (forall (m' : mem) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     VATU m' (SPF + 432) (fresh_vmcSU k an) ->
     SUCONSTS m' SPF k af ->
     rw_cells psegsUS m' PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
     rw_cells psegsUS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
     munch [(SPF + 432, SPF + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1f8))) x3 (Z_to_bv 64 RATP) y5 y6 y7
                             (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 8192) y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (pk_cfg k)) x25 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_DSL_ZALLOC) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF s10v x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16 x17
                              (Z_to_bv 64 (pk_cfg k)) x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_REPEAT_HEAD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP16 RR AN KOK L1 L2 L3 AR FR BD V VS STC AEF MI K.
  pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
  pose proof (cfg_repeats_range (pk_c0 k) C0) as RG1. pose proof (cfg_terse_range (pk_c0 k) C0) as RG2. pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ RG3].
  unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_VH_END, SU_VH_OFF, SU_REPEAT_HEAD in *. unfold PDSL_STATICS, PAEF_BLOCK in *.
  pose proof (munch_refl [(SPF + 432, SPF + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  destruct (v_region_splitSU m _ vold V VS) as (j0 & j1 & VR). clear V VS.
  apply (proj1 (rw_cells_app psegsUS m (SPF + 432) [CB 16 j0] [CB 632 j1])) in VR. destruct VR as [V0 V1]. cbn [cells_size csize Nat.add] in V1.
  replace (SPF + 432 + Z.of_nat 16) with (SPF + 448) in V1 by lia.
  unfold SUCONSTS, const_cellsSU, SU_BAND_OFF in BD. unfold SU_IHDR, SU_FMT_SHORT, SU_FMT_SNAP, SU_FMT_ALLOCS, SU_RSTDOUT, SU_VH_OFF in BD.
  unfold statics_cells in STC.
   
  zstep. zstep. zstep. zstep. zstep.
  call (memset_specZ (SPF + 448) 0 632); [lia| lia| lia| lia| exact V1| exact MI|].
  change (Z.to_nat 632) with 632%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m1.
  assert (V : VATU m1 (SPF + 432) (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
  { apply (vzero_recast _ _ j0). apply (proj2 (rw_cells_app psegsUS m1 (SPF + 432) [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
    split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (SPF + 432 + Z.of_nat 16) with (SPF + 448) by lia. exact POST. }
  clear V0 POST. vat_open V. unfold vzero_tail in V. vmcbn_in V.
  

  do 6 zstep.
  do 6 zstep.
  do 6 zstep.
   
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bits an); [exact AEF| exact AN]|].
  cbv beta. intros ms' ->. replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1d8)))) with (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1d8))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
   
  zstep. zstep. zstep. zstep. zstep.
  name_mem m2.
  apply (proj1 (rw_cells_app psegsUS m2 PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 48 ihdr])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  assert (HPS : PDSL_STATICS = AddrUS.d_dsl_alloc_armed) by reflexivity.
  call (memset_specZ (PDSL_STATICS + 40) 0 48); [unfold PDSL_STATICS; lia| lia| unfold PDSL_STATICS; lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m3.
  assert (STC : rw_cells psegsUS m3 PDSL_STATICS ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegsUS m3 PDSL_STATICS _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
  clear ST1 POST. cbn [app] in STC.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1ec)))) with (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1ec))) by (symmetry; apply ret_pc_even; [lia| reflexivity])).
   
  zstep. zstep. zstep.
  unfold U_DSL_ZALLOC in K.
  eapply K; [| unfold SUCONSTS, const_cellsSU, SU_BAND_OFF, SU_IHDR, SU_FMT_SHORT, SU_FMT_SNAP, SU_FMT_ALLOCS, SU_RSTDOUT, SU_VH_OFF; exact BD
            | exact STC| exact AEF| exact MU| exact WM| exact MI].
  unfold fresh_vmcSU, SU_FNV_BASIS. vat_close. exact V.
Qed.

 
Definition BCSU (arena total : Z) : list cell :=
  [C8 (Z_to_bv 64 arena); C8 (Z_to_bv 64 total); CB (Z.to_nat (total - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (total - 16)))].

 
Definition LIVE4SU : Z := 8208 + 16400 + 32784 + 32784.

 
Definition r3_winSU (SPF : Z) (a : Z) : Prop := vwin_al (SPF + 432) a \/ PDSL_STATICS + 8 <= a < PDSL_STATICS + 40.

 
Lemma implMD_tget_bindSU : forall (A : Type) (f : DslZlibS.zt -> MD PState bptr DslZlibS.zt DslZlibS.zobj A) (d : DS) (s : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  implM psegsUS (f (d_t d) d) s Q ms -> implM psegsUS ((t <- tget;; f t) d) s Q ms.
Proof.
  intros A f d s Q ms H.
  apply (implMD_bind psegsUS tget f d s (fun p s' ms' => p = (d_t d, d) /\ s' = s /\ ms' = ms) Q ms).
  - unfold tget. apply implMD_pure. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

 
Definition zt_begunSU (t : DslZlibS.zt) : DslZlibS.zt :=
  DslZlibS.Build_zt true true true true (arr_make (Z.of_N DslZlib.SC_WIN) 0) 0 1 [] [] (SysState.sysm_reset (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t).

Definition begun_dSU (d : DS) (p1 p2 p3 p4 : bptr) : DS :=
  sd_t (zgrant (zgrant (zgrant (zgrant d p1 8208) p2 16400) p3 32784) p4 32784) (zt_begunSU (d_t d)).

 


 
Section FrRepSU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis MALLOCE : RMallocE.rmalloc_stmt_e.
  Hypothesis SYSM_RESET : TrampSysStmtSU.tramp_sysm_resetSU_stmt.

   
  

   
  Definition zcall_postSU (SPF ra lo B n rep : Z) (x3 x20 x25 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell) (errv : word) (m : mem)
      (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m' : mem),
      r = (true, zgrant d p (16 + n))
      /\ ms' = MS (slregsSU SPF rep (Z_to_bv 64 ra) x3 (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (A + 16)) a1 a2 a3 a4 a5 a6 a7 x20 x25 x27 t3 t4 t5 t6)
                  F (Z_to_bv 64 ra) fc None m' (seg_rom psegsUS)
      /\ VATU m' (SPF + 432) (set_arena v A (mv_live v + (16 + n))) /\ rblock_range A (16 + n)
      /\ RHEAP st' ((p, A, 16 + n) :: LB) m'
      /\ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
      /\ rw_cells psegsUS m' PDSL_STATICS stc
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo SPF /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ ~ RMallocE.rbrk_untried st'
      /\ zalloc_pres LB SPF (SPF + 432) m m'.

  Lemma tr_zcallSU : forall (SPF ra lo B n rep : Z) (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell)
      (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    VATU m (SPF + 432) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= n <= 65536 -> 0 <= mv_live v -> mv_live v + (16 + n) <= 4194304 ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1184 <= B -> B <= 2^47 -> stk psegsUS m lo SPF -> ATOP <= lo -> AddrUS.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 -> ra mod 4 = 0 -> 0 <= ra < 2^64 ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc -> ~ RMallocE.rbrk_untried st ->
    rw_cells psegsUS m PDSL_STATICS stc -> cells_size stc = 88%nat ->
    implM psegsUS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zcall_postSU SPF ra lo B n rep x3 x20 x25 x27 F fc v d st LB stc errv m)
          (MS (slregsSU SPF rep (Z_to_bv 64 ra) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 n)
                      x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros V WF LIVE NR L0 LCAP HP AUX BB B47 ST CEIL GT LO SP16 RA4 RAR ERR MI FRM NU STC STS.
    pose proof ATOP_lo as AL.
    assert (VA8 : (SPF + 432) mod 8 = 0) by (clear -SP16; Z.div_mod_to_equations; lia).
    assert (RA2 : ra mod 2 = 0) by (clear -RA4; Z.div_mod_to_equations; lia).
    unfold slregsSU.
    eapply PSpMD.implM_post_evt.
    { eapply (dsl_zalloc_walkE_r2.dsl_zalloc_walk_e DslZlibS.zt DslZlibS.zobj MALLOCE DslZlib.Lz LzSU_BUF LzSU_LIVE LzSU_HDR SPF (SPF + 432) n lo B v d st LB m F fc errv);
        [exact V| exact WF| exact VA8| lia| unfold VSIZE; lia| exact LIVE| lia| lia| exact HP| exact AUX| lia| exact B47| exact ST| exact CEIL| exact GT
        | exact LO| exact SP16| exact ERR| exact MI| exact FRM| exact NU]. }
    cbv beta. intros r s' ms' [PO [ERR' NU']]. unfold dsl_zalloc_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & _ & AUX' & SOE & ZP & RB).
    cbn [ms_mem] in ERR'.
    destruct r as [[|] d']; cbv beta iota in RB.
    - destruct RB as (p & A & m2 & -> & -> & BR & LOK & HPR & MU2 & WM2 & HP' & BLK & V').
      apply evt_done. unfold zcall_postSU, slregsSU.
      exists p, A, a1, a2, a3, a4, a5, a6, a7, t0, t1, t2, t3, t4, t5, t6, m'.
      rewrite (ret_pc_even ra RAR RA2).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact V'|]. split; [exact BR|]. split; [exact HP'|]. split; [exact BLK|].
      split.
      { unfold zalloc_pres in ZP. eapply rpres_rw_cells; [exact ZP| exact STC| |].
        - right; left. rewrite STS. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS. cbn. lia.
        - rewrite STS. unfold vwin_al, PDSL_STATICS, ZALLOC_STACK, RMALLOC_STACK in *. cbn. intros a Ha. lia. }
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact SOE|]. split; [exact NU'|]. exact ZP.
    - destruct RB as ([NB|NB] & _); exfalso; lia.
  Qed.

   
  

   
  Definition zinl_postSU (SPF lo B n ra' n' rep : Z) (x3 x20 x25 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (stc' : Z -> list cell) (errv : word) (m : mem)
      (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
      r = (true, zgrant d p (16 + n))
      /\ ms' = MS (slregsSU SPF rep (Z_to_bv 64 ra') x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 n')
                          y12 y13 y14 y15 y16 y17 x20 x25 x27 y28 y29 y30 y31)
                  F (Z_to_bv 64 U_DSL_ZALLOC) fc None m' (seg_rom psegsUS)
      /\ VATU m' (SPF + 432) (set_arena v A (mv_live v + (16 + n))) /\ rblock_range A (16 + n)
      /\ RHEAP st' ((p, A, 16 + n) :: LB) m'
      /\ rw_cells psegsUS m' A (BCSU (mv_arena v) (16 + n))
      /\ rw_cells psegsUS m' PDSL_STATICS (stc' (A + 16))
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo SPF /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ ~ RMallocE.rbrk_untried st'
      /\ rpres LB SPF (r3_winSU SPF) m m'.

   
  Lemma tr_Z1SU : forall (SPF lo B rep : Z) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    VATU m (SPF + 432) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 8208 <= 4194304 ->
    rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1184 <= B -> B <= 2^47 -> stk psegsUS m lo SPF -> ATOP <= lo -> AddrUS.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc -> ~ RMallocE.rbrk_untried st ->
    implM psegsUS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 8192) d) st
          (zinl_postSU SPF lo B 8192 (addr! (AddrUS.f_target_run + 0x208)) 16384 rep x3 x20 x25 x27 F fc v d st LB
                     (fun a => statics_cells armed far pad1 pad2 a scout scdict scwin (repeat (Z_to_bv 8 0) 48)) errv m)
          (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1f8))) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (SPF + 432))
                      (Z_to_bv 64 8192) x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM NU.
    pose proof ATOP_lo as AL.
    eapply PSpMD.implM_post_evt.
    { eapply (tr_zcallSU SPF (addr! (AddrUS.f_target_run + 0x1f8)) lo B 8192 rep v d st LB _ m F fc errv);
        [exact V| exact WF| exact LIVE| lia| exact L0| lia| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR| exact MI| exact FRM| exact NU| exact STC| reflexivity]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (p & A & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m' & -> & -> & V' & BR & HP' & BLK & STC' & MI' & ST' & ERR' & AUX' & SOE & NU' & ZP).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold slregsSU, statics_cells, zalloc_pres in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    vat_open V'.
    assert (KEEP : True -> rw_cells psegsUS m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 8192)); CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])
      by (intros _; exact BLK).
    clear BLK.
    pose proof (munch_refl [(AddrUS.d_dsl_alloc_armed + 8, AddrUS.d_dsl_alloc_armed + 16)] m') as MU. pose proof (wmono_refl psegsUS m') as WM.
     
    zstep. zstep. zstep. zstep.
    name_mem m3.
    pose proof (KEEP I) as BLK. clear KEEP.
    eapply rw_cells_transport in BLK; [| exact MU| exact WM| rewrite blk_cells_sizeSU by lia; cbn; lia].
    apply evt_done. unfold zinl_postSU, slregsSU. exists p, A. do 13 eexists. exists m3.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU| exact WM|].
             constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [unfold BCSU; exact BLK|].
    split; [cbv beta; unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split. { eapply rauxv_ok_frame; [exact AUX'| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor]. }
    split; [exact SOE|]. split; [exact NU'|].
    eapply rpres_trans; [eapply rpres_weaken; [exact ZP| lia| intros b Hb; exact Hb| intros a Xa; unfold r3_winSU; left; exact Xa]|].
    eapply rpres_weaken; [eapply (rpres_of_munch s' ((p, A, 16 + 8192) :: LB) SPF lo (r3_winSU SPF)); [exact HP'| exact MU| exact WM| | exact CEIL| exact GT]
                         | lia| intros b Hb; right; exact Hb| intros a Xa; exact Xa].
    constructor; [left; cbn; intros a Ha; unfold r3_winSU, PDSL_STATICS; right; lia| constructor].
  Qed.

   
  Lemma tr_Z2SU : forall (SPF lo B rep : Z) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    VATU m (SPF + 432) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 16400 <= 4194304 ->
    rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1184 <= B -> B <= 2^47 -> stk psegsUS m lo SPF -> ATOP <= lo -> AddrUS.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc -> ~ RMallocE.rbrk_untried st ->
    implM psegsUS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 16384) d) st
          (zinl_postSU SPF lo B 16384 (addr! (AddrUS.f_target_run + 0x218)) 32768 rep x3 x20 x25 x27 F fc v d st LB
                     (fun a => statics_cells armed far pad1 pad2 scin a scdict scwin (repeat (Z_to_bv 8 0) 48)) errv m)
          (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x208))) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (SPF + 432))
                      (Z_to_bv 64 16384) x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM NU.
    pose proof ATOP_lo as AL.
    eapply PSpMD.implM_post_evt.
    { eapply (tr_zcallSU SPF (addr! (AddrUS.f_target_run + 0x208)) lo B 16384 rep v d st LB _ m F fc errv);
        [exact V| exact WF| exact LIVE| lia| exact L0| lia| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR| exact MI| exact FRM| exact NU| exact STC| reflexivity]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (p & A & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m' & -> & -> & V' & BR & HP' & BLK & STC' & MI' & ST' & ERR' & AUX' & SOE & NU' & ZP).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold slregsSU, statics_cells, zalloc_pres in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    vat_open V'.
    assert (KEEP : True -> rw_cells psegsUS m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 16384)); CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])
      by (intros _; exact BLK).
    clear BLK.
    pose proof (munch_refl [(AddrUS.d_dsl_alloc_armed + 16, AddrUS.d_dsl_alloc_armed + 24)] m') as MU. pose proof (wmono_refl psegsUS m') as WM.
     
    zstep. zstep. zstep. zstep.
    name_mem m3.
    pose proof (KEEP I) as BLK. clear KEEP.
    eapply rw_cells_transport in BLK; [| exact MU| exact WM| rewrite blk_cells_sizeSU by lia; cbn; lia].
    apply evt_done. unfold zinl_postSU, slregsSU. exists p, A. do 13 eexists. exists m3.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU| exact WM|].
             constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [unfold BCSU; exact BLK|].
    split; [cbv beta; unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split. { eapply rauxv_ok_frame; [exact AUX'| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor]. }
    split; [exact SOE|]. split; [exact NU'|].
    eapply rpres_trans; [eapply rpres_weaken; [exact ZP| lia| intros b Hb; exact Hb| intros a Xa; unfold r3_winSU; left; exact Xa]|].
    eapply rpres_weaken; [eapply (rpres_of_munch s' ((p, A, 16 + 16384) :: LB) SPF lo (r3_winSU SPF)); [exact HP'| exact MU| exact WM| | exact CEIL| exact GT]
                         | lia| intros b Hb; right; exact Hb| intros a Xa; exact Xa].
    constructor; [left; cbn; intros a Ha; unfold r3_winSU, PDSL_STATICS; right; lia| constructor].
  Qed.

   
  Lemma tr_Z3SU : forall (SPF lo B rep : Z) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    VATU m (SPF + 432) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 ->
    rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1184 <= B -> B <= 2^47 -> stk psegsUS m lo SPF -> ATOP <= lo -> AddrUS.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc -> ~ RMallocE.rbrk_untried st ->
    implM psegsUS (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_postSU SPF lo B 32768 (addr! (AddrUS.f_target_run + 0x228)) 32768 rep x3 x20 x25 x27 F fc v d st LB
                     (fun a => statics_cells armed far pad1 pad2 scin scout a scwin (repeat (Z_to_bv 8 0) 48)) errv m)
          (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x218))) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (SPF + 432))
                      (Z_to_bv 64 32768) x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM NU.
    pose proof ATOP_lo as AL.
    eapply PSpMD.implM_post_evt.
    { eapply (tr_zcallSU SPF (addr! (AddrUS.f_target_run + 0x218)) lo B 32768 rep v d st LB _ m F fc errv);
        [exact V| exact WF| exact LIVE| lia| exact L0| lia| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR| exact MI| exact FRM| exact NU| exact STC| reflexivity]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (p & A & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m' & -> & -> & V' & BR & HP' & BLK & STC' & MI' & ST' & ERR' & AUX' & SOE & NU' & ZP).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold slregsSU, statics_cells, zalloc_pres in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    vat_open V'.
    assert (KEEP : True -> rw_cells psegsUS m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 32768)); CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])
      by (intros _; exact BLK).
    clear BLK.
    pose proof (munch_refl [(AddrUS.d_dsl_alloc_armed + 24, AddrUS.d_dsl_alloc_armed + 32)] m') as MU. pose proof (wmono_refl psegsUS m') as WM.
     
    zstep. zstep. zstep. zstep.
    name_mem m3.
    pose proof (KEEP I) as BLK. clear KEEP.
    eapply rw_cells_transport in BLK; [| exact MU| exact WM| rewrite blk_cells_sizeSU by lia; cbn; lia].
    apply evt_done. unfold zinl_postSU, slregsSU. exists p, A. do 13 eexists. exists m3.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU| exact WM|].
             constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [unfold BCSU; exact BLK|].
    split; [cbv beta; unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split. { eapply rauxv_ok_frame; [exact AUX'| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor]. }
    split; [exact SOE|]. split; [exact NU'|].
    eapply rpres_trans; [eapply rpres_weaken; [exact ZP| lia| intros b Hb; exact Hb| intros a Xa; unfold r3_winSU; left; exact Xa]|].
    eapply rpres_weaken; [eapply (rpres_of_munch s' ((p, A, 16 + 32768) :: LB) SPF lo (r3_winSU SPF)); [exact HP'| exact MU| exact WM| | exact CEIL| exact GT]
                         | lia| intros b Hb; right; exact Hb| intros a Xa; exact Xa].
    constructor; [left; cbn; intros a Ha; unfold r3_winSU, PDSL_STATICS; right; lia| constructor].
  Qed.

   
  

   
  Definition tr_R3_postSU (SPF lo B rep : Z) (x3 x20 x25 x27 : word) (F : bvmap 5 word) (fc : bv 32) (k : suconst) (an : Z) (d : DS)
      (st : PState) (LB : list block) (armed far : Z) (pad1 pad2 : list byte) (errv : word) (m : mem)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
      snd r = begun_dSU d p1 p2 p3 p4
      /\ ms' = MS (slregsSU SPF rep y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x20 x25 x27 y28 y29 y30 y31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x22c))) fc None m' (seg_rom psegsUS)
      /\ VATU m' (SPF + 432) (set_arena (fresh_vmcSU k an) A4 LIVE4SU)
      /\ rblock_range A1 8208 /\ rblock_range A2 16400 /\ rblock_range A3 32784 /\ rblock_range A4 32784
      /\ RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m'
      /\ rw_cells psegsUS m' A1 (BCSU 0 8208) /\ rw_cells psegsUS m' A2 (BCSU A1 16400) /\ rw_cells psegsUS m' A3 (BCSU A2 32784)
      /\ rw_cells psegsUS m' A4 (BCSU A3 32784)
      /\ rw_cells psegsUS m' PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo SPF /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ ~ RMallocE.rbrk_untried st'
      /\ rpres LB SPF (r3_winSU SPF) m m'.

   
  Local Ltac inlist := cbn; repeat (first [left; reflexivity| right]).
  Local Ltac rideb ZP H blk :=
    eapply rpres_rw_cells; [exact ZP| exact H| |];
    [ unfold rclient_range; right; right; exists blk; split; [inlist| unfold BCSU; rewrite blk_cells_sizeSU by lia; cbn; lia]
    | unfold BCSU; rewrite blk_cells_sizeSU by lia; unfold r3_winSU, vwin_al, PDSL_STATICS; intros; lia ].

  Lemma tr_R3SU : forall (SPF lo B rep an : Z) (k : suconst) (d : DS) (st : PState) (LB : list block)
      (armed far : Z) (pad1 pad2 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    SPF + 1184 <= B -> B <= 2^47 -> SPF mod 16 = 0 -> pconst_okSU k -> 0 <= an < 2^31 -> d_live d = 0 ->
    VATU m (SPF + 432) (fresh_vmcSU k an) ->
    rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> stk psegsUS m lo SPF -> ATOP <= lo -> AddrUS.img_hi <= lo -> lo <= SPF - ZALLOC_STACK ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc -> ~ RMallocE.rbrk_untried st ->
    implM psegsUS (z_beginS raw_malloc d) st
          (tr_R3_postSU SPF lo B rep x3 x20 x25 x27 F fc k an d st LB armed far pad1 pad2 errv m)
          (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x1f8))) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (SPF + 432))
                      (Z_to_bv 64 8192) x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros BB B47 SP16 KOK AN DL V STC HP AUX ST CEIL GT LO ERR MI FRM NU.
    pose proof ATOP_lo as AL.
    assert (LO' : lo + 32 <= SPF) by (unfold ZALLOC_STACK, RMALLOC_STACK in LO; lia).
    pose proof (fresh_vmcSU_wf k an KOK AN) as WF.
    unfold z_beginS.
     
    eapply implMD_bind.
    { eapply (tr_Z1SU SPF lo B rep (fresh_vmcSU k an) d st LB armed far 0 0 0 0 pad1 pad2 m F fc errv);
        [exact V| exact WF| cbn; lia| cbn; lia| cbn; lia| exact STC| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO
        | exact SP16| exact ERR| exact MI| exact FRM| exact NU]. }
    cbv beta. intros a1 d1 st1 ms1 PO.
    destruct PO as (p1 & A1 & u5 & u6 & u7 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m1 & E & -> & V1 & BR1 & HP1 & BLK1 & STC1 & MI1 & ST1 & ERR1 & AUX1 & SOE1 & NU1 & ZP1).
    injection E as Ed Ea. subst a1 d1. cbv beta in STC1.
    change (rw_cells psegsUS m1 A1 (BCSU 0 8208)) in BLK1. change (VATU m1 (SPF + 432) (set_arena (fresh_vmcSU k an) A1 8208)) in V1.
    pose proof BR1 as (B1a & B1b & B1c & B1d & B1e).
    assert (WF1 : vmc_wf (set_arena (fresh_vmcSU k an) A1 8208)) by (apply set_arena_wfSU; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V STC HP AUX ST ERR MI NU.
     
    eapply implMD_bind.
    { eapply (tr_Z2SU SPF lo B rep (set_arena (fresh_vmcSU k an) A1 8208) _ st1 ((p1, A1, 8208) :: LB) armed far (A1 + 16) 0 0 0 pad1 pad2 m1 F fc errv);
        [exact V1| exact WF1| cbn; lia| cbn; lia| cbn; lia| exact STC1| exact HP1| exact AUX1| exact BB| exact B47| exact ST1| exact CEIL| exact GT| exact LO
        | exact SP16| exact ERR1| exact MI1| exact FRM| exact NU1]. }
    cbv beta. intros a2 d2 st2 ms2 PO.
    destruct PO as (p2 & A2 & v5 & v6 & v7 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & m2 & E & -> & V2 & BR2 & HP2 & BLK2 & STC2 & MI2 & ST2 & ERR2 & AUX2 & SOE2 & NU2 & ZP2).
    injection E as Ed Ea. subst a2 d2. cbv beta in STC2.
    change (rw_cells psegsUS m2 A2 (BCSU A1 16400)) in BLK2. change (VATU m2 (SPF + 432) (set_arena (fresh_vmcSU k an) A2 24608)) in V2.
    pose proof BR2 as (B2a & B2b & B2c & B2d & B2e).
    assert (BLK1' : rw_cells psegsUS m2 A1 (BCSU 0 8208)) by (rideb ZP2 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (WF2 : vmc_wf (set_arena (fresh_vmcSU k an) A2 24608)) by (apply set_arena_wfSU; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V1 WF1 STC1 HP1 AUX1 ST1 ERR1 MI1 NU1.
     
    eapply implMD_bind.
    { eapply (tr_Z3SU SPF lo B rep (set_arena (fresh_vmcSU k an) A2 24608) _ st2 ((p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A1 + 16) (A2 + 16) 0 0
                      pad1 pad2 m2 F fc errv);
        [exact V2| exact WF2| cbn; lia| cbn; lia| cbn; lia| exact STC2| exact HP2| exact AUX2| exact BB| exact B47| exact ST2| exact CEIL| exact GT| exact LO
        | exact SP16| exact ERR2| exact MI2| exact FRM| exact NU2]. }
    cbv beta. intros a3 d3 st3 ms3 PO.
    destruct PO as (p3 & A3 & w5 & w6 & w7 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & m3 & E & -> & V3 & BR3 & HP3 & BLK3 & STC3 & MI3 & ST3 & ERR3 & AUX3 & SOE3 & NU3 & ZP3).
    injection E as Ed Ea. subst a3 d3. cbv beta in STC3.
    change (rw_cells psegsUS m3 A3 (BCSU A2 32784)) in BLK3. change (VATU m3 (SPF + 432) (set_arena (fresh_vmcSU k an) A3 57392)) in V3.
    pose proof BR3 as (B3a & B3b & B3c & B3d & B3e).
    assert (BLK1' : rw_cells psegsUS m3 A1 (BCSU 0 8208)) by (rideb ZP3 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsUS m3 A2 (BCSU A1 16400)) by (rideb ZP3 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (WF3 : vmc_wf (set_arena (fresh_vmcSU k an) A3 57392)) by (apply set_arena_wfSU; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V2 WF2 STC2 HP2 AUX2 ST2 ERR2 MI2 NU2.
     
    eapply implMD_bind.
    { eapply (tr_zcallSU SPF (addr! (AddrUS.f_target_run + 0x228)) lo B 32768 rep (set_arena (fresh_vmcSU k an) A3 57392) _ st3
                         ((p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) _ m3 F fc errv);
        [exact V3| exact WF3| cbn; lia| lia| cbn; lia| cbn; lia| exact HP3| exact AUX3| exact BB| exact B47| exact ST3| exact CEIL| exact GT| exact LO
        | exact SP16| reflexivity| lia| exact ERR3| exact MI3| exact FRM| exact NU3| exact STC3| reflexivity]. }
    cbv beta. intros a4 d4 st4 ms4 PO.
    destruct PO as (p4 & A4 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m4 & E & -> & V4 & BR4 & HP4 & BLK4 & STC4 & MI4 & ST4 & ERR4 & AUX4 & SOE4 & NU4 & ZP4).
    injection E as Ed Ea. subst a4 d4.
    change (rw_cells psegsUS m4 A4 (BCSU A3 32784)) in BLK4. change (VATU m4 (SPF + 432) (set_arena (fresh_vmcSU k an) A4 LIVE4SU)) in V4.
    pose proof BR4 as (B4a & B4b & B4c & B4d & B4e).
    unfold zalloc_pres in ZP4.
    assert (BLK1' : rw_cells psegsUS m4 A1 (BCSU 0 8208)) by (rideb ZP4 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsUS m4 A2 (BCSU A1 16400)) by (rideb ZP4 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegsUS m4 A3 (BCSU A2 32784)) by (rideb ZP4 BLK3 (p3, A3, 32784)). clear BLK3. rename BLK3' into BLK3.
    clear V3 WF3 STC3 HP3 AUX3 ST3 ERR3 MI3 NU3.
     
    apply implMD_tget_bindSU. cbv beta. unfold tput, DslPrimD.modify. apply implMD_modify.
    unfold fresh_vmcSU in V4. vat_open V4. unfold slregsSU, statics_cells in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    assert (KEEP : True -> rw_cells psegsUS m4 A1 (BCSU 0 8208) /\ rw_cells psegsUS m4 A2 (BCSU A1 16400) /\ rw_cells psegsUS m4 A3 (BCSU A2 32784)
                           /\ rw_cells psegsUS m4 A4 (BCSU A3 32784))
      by (intros _; exact (conj BLK1 (conj BLK2 (conj BLK3 BLK4)))).
    clear BLK1 BLK2 BLK3 BLK4.
    pose proof (munch_refl [(AddrUS.d_dsl_alloc_armed + 32, AddrUS.d_dsl_alloc_armed + 40)] m4) as MU. pose proof (wmono_refl psegsUS m4) as WM.
     
    zstep.
    name_mem m4'.
    destruct (KEEP I) as (BLK1 & BLK2 & BLK3 & BLK4). clear KEEP.
    assert (BLK1' : rw_cells psegsUS m4' A1 (BCSU 0 8208)) by (eapply rw_cells_transport; [exact BLK1| exact MU| exact WM| unfold BCSU; rewrite blk_cells_sizeSU by lia; cbn; lia]).
    clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegsUS m4' A2 (BCSU A1 16400)) by (eapply rw_cells_transport; [exact BLK2| exact MU| exact WM| unfold BCSU; rewrite blk_cells_sizeSU by lia; cbn; lia]).
    clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegsUS m4' A3 (BCSU A2 32784)) by (eapply rw_cells_transport; [exact BLK3| exact MU| exact WM| unfold BCSU; rewrite blk_cells_sizeSU by lia; cbn; lia]).
    clear BLK3. rename BLK3' into BLK3.
    assert (BLK4' : rw_cells psegsUS m4' A4 (BCSU A3 32784)) by (eapply rw_cells_transport; [exact BLK4| exact MU| exact WM| unfold BCSU; rewrite blk_cells_sizeSU by lia; cbn; lia]).
    clear BLK4. rename BLK4' into BLK4.
    assert (HP4' : RHEAP st4 ((p4, A4, 16 + 32768) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m4').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MU| exact WM|]. constructor; [| constructor].
      right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    assert (AUX4' : rauxv_ok m4' B) by (eapply rauxv_ok_frame; [exact AUX4| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]).
    assert (ZP4' : rpres LB SPF (r3_winSU SPF) m m4').
    { eapply rpres_trans; [exact ZP1|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP2| apply Z.le_refl| intros b Hb; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP3| apply Z.le_refl| intros b Hb; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP4| apply Z.le_refl| intros b Hb; right; right; right; exact Hb| intros a Xa; unfold r3_winSU; left; exact Xa]|].
      eapply rpres_weaken; [eapply (rpres_of_munch st4 ((p4, A4, 16 + 32768) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) SPF lo (r3_winSU SPF));
                              [exact HP4| exact MU| exact WM| | exact CEIL| exact GT]
                           | apply Z.le_refl| intros b Hb; right; right; right; right; exact Hb| intros a Xa; exact Xa].
      constructor; [left; cbn; intros a Ha; unfold r3_winSU, PDSL_STATICS; right; clear -Ha; lia| constructor]. }
    clear HP4 AUX4 ZP4 MU WM.
    apply evt_done.
    unfold tr_R3_postSU, slregsSU. exists p1, p2, p3, p4, A1, A2, A3, A4. do 16 eexists. exists m4'.
    split; [reflexivity|]. split; [reflexivity|].
    split; [unfold fresh_vmcSU; vat_close; eassumption|].
    split; [exact BR1|]. split; [exact BR2|]. split; [exact BR3|]. split; [exact BR4|]. split; [exact HP4'|].
    split; [exact BLK1|]. split; [exact BLK2|]. split; [exact BLK3|]. split; [exact BLK4|].
    split; [unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact AUX4'|].
    split; [rewrite SOE4, SOE3, SOE2, SOE1; reflexivity|]. split; [exact NU4|]. exact ZP4'.
  Qed.

   
   
   
   
  Lemma seed_of_SU : forall c1, 0 <= c1 < 256 -> seed_of c1 = seed_ofSU c1.
  Proof.
    intros c1 R. unfold seed_of. cbv zeta. unfold seed_ofSU, SU_RNG_XOR.
    match goal with |- context [Z.eqb ?r 0] => destruct (Z.eqb_spec r 0) as [E|E] end; [| reflexivity].
    apply (proj1 (Z.lxor_eq_0_iff _ _)) in E. lia.
  Qed.

   
  Lemma pconst_ok_ofSU : forall F K s,
    spctx_okSU F K -> slots_invSU F K s -> 0 < blk_addr (ac_buf F) -> blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP -> pconst_okSU (ac_k F).
  Proof.
    intros F K s (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS) (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9) BA BE.
    pose proof ATOP_hi as AH.
    assert (SR : 0 <= seed_ofSU (nth 1 (k_cfg K) 0) < 2^64).
    { assert (Bt : 0 <= nth 1 (k_cfg K) 0 < 256).
      { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
        exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
      unfold seed_ofSU, SU_RNG_XOR. apply PropExec.Z_lxor_range; lia. }
    unfold pconst_okSU. rewrite N2, N3, N4, N5, N9. unfold zlength in *. repeat split; lia.
  Qed.

   
  Lemma hs_rel_empty16SU : hs_rel hp (repeatN 16 h_empty) (repeat hzero 16).
  Proof.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    cbn. unfold hzero. repeat split; cbn; try reflexivity; try lia; exact H0.
  Qed.

  Lemma presSU_transSU : forall F W m1 m2 m3, presSU F W m1 m2 -> presSU F W m2 m3 -> presSU F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

   
  Ltac dvcbnSU :=
    cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
         d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
         d_nbits d_sched32 d_alloc_n d_t
         sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
         sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
         sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
         app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
         mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
         set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
  Ltac dvcbnSU_in H :=
    cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
         d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
         d_nbits d_sched32 d_alloc_n d_t
         sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
         sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
         sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
         app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
         mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
         set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

   
  Lemma begun_wfSU : forall (d : DS) p1 p2 p3 p4, vm_wf d -> d_live d = 0 -> vm_wf (begun_dSU d p1 p2 p3 p4).
  Proof. intros d p1 p2 p3 p4 W DL. destruct W; constructor; unfold begun_dSU, zgrant; dvcbnSU; try assumption; lia. Qed.

   
  Lemma rpres_img_apartSU : forall LB sp X m m' A0 cs,
    rpres LB sp X m m' -> rw_cells psegsUS m A0 cs ->
    AddrUS.seg2_lo <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrUS.img_hi ->
    (A0 + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A0) ->
    (A0 + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A0) ->
    (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ X a) ->
    rw_cells psegsUS m' A0 cs.
  Proof.
    intros LB sp X m m' A0 cs PR H I1 I2 I3 I4 I5 I6 NX.
    eapply rpres_rw_cells; [exact PR| exact H| right; left; repeat split; assumption| exact NX].
  Qed.

   
  Lemma sys_cells_rpresSU : forall LB sp X m m' (z : SysState.sysS),
    rpres LB sp X m m' -> (forall a, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrUS.d_fabsent -> ~ X a) ->
    TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
  Proof.
    intros LB sp X m m' z PR NX SC.
    pose proof (fun A0 cs => rpres_img_apartSU LB sp X m m' A0 cs PR) as TI.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WFs).
    pose proof WFs as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK, TrampSysStmt.SYS_END in *.
    assert (Z3 : Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))]) = 1536) by (vm_compute; reflexivity).
    assert (Z4 : Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))]) = 1048576) by (vm_compute; reflexivity).
    assert (Z5 : Z.of_nat (cells_size [CB 4096 junk]) = 4096) by (vm_compute; reflexivity).
    split; [| split; [| split; [| split; [| split]]]].
    - apply (TI _ _ S1); cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn;
        try (intros a Ha; apply NX); lia.
    - apply (TI _ _ S2); rewrite ?cells_size_app, ?C4L, ?CDL, ?LF, ?LL, ?LP, ?LC; unfold SysState.NFD;
        unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - apply (TI _ _ S3); rewrite ?Z3; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - apply (TI _ _ S4); rewrite ?Z4; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - exists junk. apply (TI _ _ S5); rewrite ?Z5; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - exact WFs.
  Qed.

   
  Lemma sbufs_rpresSU : forall LB sp X m m',
    rpres LB sp X m m' -> (forall a, AddrUS.seg2_lo <= a < PDSL_STATICS -> ~ X a) ->
    sbufs_cellsSU m -> sbufs_cellsSU m'.
  Proof.
    intros LB sp X m m' PR NX SB.
    pose proof (fun A0 cs => rpres_img_apartSU LB sp X m m' A0 cs PR) as TI.
    unfold sbufs_cellsSU in *. destruct SB as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
    assert (Z1 : Z.of_nat (cells_size [CB 32769 io]) = 32769) by (vm_compute; reflexivity).
    assert (Z2 : Z.of_nat (cells_size [CB 65536 fb]) = 65536) by (vm_compute; reflexivity).
    assert (Z3 : Z.of_nat (cells_size [CB 40001 sa]) = 40001) by (vm_compute; reflexivity).
    assert (Z4 : Z.of_nat (cells_size [CB 32768 sw]) = 32768) by (vm_compute; reflexivity).
    unfold PDSL_STATICS in NX.
    split; [| split; [| split]].
    - exists io. apply (TI _ _ B1); rewrite ?Z1; unfold SU_SC_IO, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - exists fb. apply (TI _ _ B2); rewrite ?Z2; unfold SU_SC_FILE, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - exists sa. apply (TI _ _ B3); rewrite ?Z3; unfold SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
    - exists sw. apply (TI _ _ B4); rewrite ?Z4; unfold SU_SER_WIN, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; try (intros a Ha; apply NX); lia.
  Qed.

   
  Lemma sbufs_munchSU : forall W m m', sbufs_cellsSU m -> munch W m m' -> wmono psegsUS m m' ->
    disjoint_from W AddrUS.seg2_lo (PDSL_STATICS - AddrUS.seg2_lo) -> sbufs_cellsSU m'.
  Proof.
    intros W m m' SB MU WM D. unfold sbufs_cellsSU in *. destruct SB as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
    assert (DS : forall A n, AddrUS.seg2_lo <= A -> A + n <= PDSL_STATICS -> disjoint_from W A n).
    { intros A n L H. clear -D L H. induction W as [|[lo hi] W IH]; cbn in *; [exact I|]. destruct D as [D1 D2]. split; [lia| apply IH; exact D2]. }
    unfold PDSL_STATICS, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM| apply DS; vm_compute; congruence].
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM| apply DS; vm_compute; congruence].
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM| apply DS; vm_compute; congruence].
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM| apply DS; vm_compute; congruence].
  Qed.

   
  Lemma sys_cells_munchSU : forall W m m' (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> munch W m m' -> wmono psegsUS m m' ->
    disjoint_from W (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) (TrampSysStmt.SYS_END AddrUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) ->
    TrampSysStmtSU.sys_cells m' z.
  Proof.
    intros W m m' z SC MU WM D.
    assert (DS : forall A n, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= A -> A + n <= TrampSysStmt.SYS_END AddrUS.d_fabsent -> disjoint_from W A n).
    { intros A n L H. clear -D L H. induction W as [|[lo hi] W IH]; cbn in *; [exact I|]. destruct D as [D1 D2]. split; [lia| apply IH; exact D2]. }
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WFs).
    pose proof WFs as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK, TrampSysStmt.SYS_END in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| apply DS; cbn; lia].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM| apply DS; rewrite ?cells_size_app, ?C4L, ?CDL, ?LF, ?LL, ?LP, ?LC; unfold SysState.NFD; cbn; lia].
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM| apply DS; vm_compute; congruence].
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM| apply DS; vm_compute; congruence].
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM| apply DS; vm_compute; congruence].
    - exact WFs.
  Qed.

  Lemma outside2SU : forall lo1 hi1 lo2 hi2 x, (x < lo1 \/ hi1 <= x) -> (x < lo2 \/ hi2 <= x) -> outside [(lo1, hi1); (lo2, hi2)] x.
  Proof. intros lo1 hi1 lo2 hi2 x H1 H2. cbn. repeat split; lia. Qed.

   
   
   
  Ltac sbF := lazymatch goal with H : AddrUS.img_hi + 65536 <= _ |- _ => clear - H end.
  Ltac dsjF := cbn [disjoint_from]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, PDSL_STATICS; cbn; sbF; lia.
  Ltac crngF := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST;
                right; left; cbn; sbF; lia.
  Ltac nwinF := unfold r3_winSU, vwin_al, PDSL_STATICS; cbn; sbF; intros; lia.
  Ltac stkF := left; sbF; lia.

   
  Lemma presSU_frR : forall F st st' (LA : list block) (m m1 m' m5 : mem),
    RHEAP st (ac_lb F) m -> RHEAP st (ac_lb F) m1 -> RHEAP st' (LA ++ ac_lb F) m' ->
    ATOP <= ac_lo F -> ac_lo F + 65536 <= ac_sp F - 352 ->
    munch [(ac_sp F + 432, ac_sp F + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m m1 -> wmono psegsUS m m1 ->
    rpres (ac_lb F) (ac_sp F) (r3_winSU (ac_sp F)) m1 m' ->
    munch [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] m' m5 ->
    wmono psegsUS m' m5 ->
    presSU F (winSpSU F) m m5.
  Proof.
    intros F st st' LA m m1 m' m5 HP HP1 HP' CE ALO MU1 WM1 ZP MU5 WM5. pose proof ATOP_lo as AL.
    eapply presSU_transSU; [eapply presSU_transSU|].
    - eapply (presSU_of_munch2 F st []); [rewrite app_nil_r; exact HP| exact CE| lia| exact MU1| exact WM1|].
      constructor; [left; unfold SU_TR_FRAME; cbn; lia|]. constructor; [right; unfold PDSL_STATICS, PLIB_W_LO, PLIB_W_HI; cbn; lia| constructor].
    - eapply (presSU_of_rpres F st []); [rewrite app_nil_r; exact HP1| exact ZP| unfold SU_DS_FRAME; lia|].
      unfold r3_winSU, vwin_al, winFSU, SU_TR_FRAME, plib_wSU, PLIB_W_LO, PLIB_W_HI, PDSL_STATICS. intros a [Xa|Xa]; [left; lia| right; left; lia].
    - eapply (presSU_of_munch2 F st' LA); [| exact CE| lia| exact MU5| exact WM5|].
      + eapply RHEAP_perm; [exact HP'|]. apply Permutation_app_comm.
      + constructor; [left; unfold SU_TR_FRAME; cbn; lia|].
        constructor; [right; unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; lia| constructor].
  Qed.

  

  Lemma basePSU_frR : forall (F : actxSU) (d d' : DS) (st st' : PState) (m m5 : mem),
    AddrUS.img_hi + 65536 <= ac_sp F ->
    (forall A cs, rw_cells psegsUS m A cs ->
       disjoint_from [(ac_sp F + 432, ac_sp F + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
       rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
       (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_winSU (ac_sp F) a) ->
       disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A (Z.of_nat (cells_size cs)) ->
       rw_cells psegsUS m5 A cs) ->
    (forall A bs, bytes_at psegsUS m A bs -> blk_addr (ac_buf F) <= A -> A + zlength bs <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
       bytes_at psegsUS m5 A bs) ->
    BasePSU F d st m ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d -> d_prog d' = d_prog d ->
    DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) -> DslZlibS.zt_sys (d_t d') = SysState.sysm_reset (DslZlibS.zt_sys (d_t d)) ->
    ps_so st' = ps_so st ->
    rw_cells psegsUS m5 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] ->
    prelro_cells0 m5 -> TrampSysStmtSU.sys_cells m5 (SysState.sysm_reset (DslZlibS.zt_sys (d_t d))) -> sbufs_cellsSU m5 ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    mem_inv psegsUS m5 -> stk psegsUS m5 (ac_lo F) (ac_sp F) -> rauxv_ok m5 (ac_ab F) ->
    BasePSU F d' st' m5.
  Proof.
    intros F d d' st st' m m5 SPBIG TT TB BASE D1 D2 D3 D4 D5 D6 SOE ERR5 PRL5 SYS5 SB5 BRK5 MI5 ST5 AUX5.
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof AEF as (AEF1 & AEF2 & AEF3 & rest & LR & AEF4).
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    unfold BasePSU, aef_cells. rewrite D1, D2, D3, D4, D5, D6.
    split. { split; [| split; [| split]].
      - apply (TT _ _ AEF1); [dsjF| crngF| nwinF| dsjF].
      - apply (TT _ _ AEF2); [dsjF| crngF| nwinF| dsjF].
      - apply (TT _ _ AEF3); [dsjF| crngF| nwinF| dsjF].
      - exists rest; split; [exact LR|].
        pose proof (TT _ _ AEF4) as TA.
        replace (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096 in TA by reflexivity.
        apply TA; [cbn [disjoint_from]; sbF; lia| unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; sbF; lia
                  | unfold r3_winSU, vwin_al, PDSL_STATICS; sbF; intros; lia| cbn [disjoint_from]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    split. { rewrite SOE; destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6);
             exists flags, mode, tail, bufbytes; (split; [| split; [exact F2| split; [| auto]]]).
             - apply (TT _ _ F1); [dsjF| crngF| nwinF| dsjF].
             - pose proof (TT _ _ F3) as TF.
               replace (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024 in TF by reflexivity.
               apply TF; [cbn [disjoint_from]; sbF; lia| unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; sbF; lia
                         | unfold r3_winSU, vwin_al, PDSL_STATICS; sbF; intros; lia| cbn [disjoint_from]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia]. }
    split. { apply (TB _ _ PAY); [clear - IB1 IB2; unfold zlength in *; lia| unfold zlength; rewrite EquivShared.to_bytes_length; clear - IB3; unfold zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [clear - IB1; lia| unfold zlength; rewrite EquivShared.to_bytes_length; clear - IB2 IB3; unfold zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR5|].
    split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
             - apply (TT _ _ U1); [dsjF| crngF| nwinF| dsjF].
             - apply (TT _ _ U2); [dsjF| crngF| nwinF| dsjF]. }
    split; [exact PRL5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact BRK5|].
    split; [exact MI5|]. split; [exact ST5|]. exact AUX5.
  Qed.

  Lemma frag_R_proofSU : frag_R_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof.
    unfold frag_R_stmtSU. intros F K d st m s sv rep s10v x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc
      SP RH SPR SL DP DCF DA VMWF RR FRM.
    pose proof RH as RHc.
    destruct RH as ((vjunk & VJ & VJS) & (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC) & HP
                    & (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX)).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    pose proof AEF as (AEF1 & AEF2 & AEF3 & rest & LR & AEF4).
    pose proof (vw_alloc_n _ VMWF) as AN. cbv delta [fresh_dstate] in AN. dvcbnSU_in AN.
    pose proof (pconst_ok_ofSU F K s SP SL R1 R4) as KOK.
    pose proof KOK as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    assert (SPBIG : AddrUS.img_hi + 65536 <= ac_sp F) by lia.
    unfold hregsSU, lregsSU, wz in *.
     
    unfold rinitD. apply PSpMD.implM_getD. apply PSpMD.implMD_put_bind.
    set (dF := fresh_dstate _ _ _ _ _ _ _ _ _ _ _ _) in VMWF |- *.
    cbn [dtD_begin zlib_targetSP zlib_targetS zlib_targetS_e].
     
    apply PSpMD.implM_prefix.
    replace (Z_to_bv 64 (ac_cfg F)) with (Z_to_bv 64 (pk_cfg (ac_k F))) by (rewrite KCF; reflexivity).
    eapply (tr_RpreSU _ (ac_sp F) rep (d_alloc_n d) (ps_af s) s10v (ac_k F) vjunk armed far pad1 pad2 (repeat (Z_to_bv 8 0) 48)
                      (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [lia| lia| exact A16| exact RR| lia| exact KOK| exact L1| exact L2| apply repeat_length| exact AR| rewrite FAR; lia
      | exact BD| exact VJ| exact VJS| exact STC| exact AEF2| exact MEMI|].
    intros m1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V1 BD1 STC1 AEF1' MU1 WM1 MI1. apply evt_done.
    assert (HP1 : RHEAP st (ac_lb F) m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia|].
      constructor; [right; left; unfold PDSL_STATICS, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    assert (AUX1 : rauxv_ok m1 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold PDSL_STATICS, RAUXV_CELL.
      constructor; [cbn; lia| constructor; [cbn; lia| constructor]]. }
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]).
    assert (ERR1 : rw_cells psegsUS m1 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]. }
     
    eapply PSpMD.implM_post_evt.
    { eapply (tr_R3SU (ac_sp F) (ac_lo F) (ac_ab F) rep (d_alloc_n d) (ac_k F) dF st (ac_lb F) armed far pad1 pad2 m1 FR fc
                      (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
        [lia| lia| exact A16| exact KOK| lia| reflexivity| exact V1| exact STC1| exact HP1| exact AUX1| exact ST1| exact CE| lia
        | unfold ZALLOC_STACK, RMALLOC_STACK; lia| exact ERR1| exact MI1| exact FRM| unfold RMallocE.rbrk_untried; exact BRK]. }
    cbv beta. intros [[] d''] st' ms' PO. unfold tr_R3_postSU in PO. cbn [snd] in PO.
    destruct PO as (p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31
                    & m' & ED & -> & V' & BR1 & BR2 & BR3 & BR4 & HP' & BLK1 & BLK2 & BLK3 & BLK4 & STC' & MI' & ST' & ERR' & AUX' & SOE & NU' & ZP).
    pose proof BR1 as (B1a & _ & _ & B1d & B1e). pose proof BR2 as (B2a & _ & _ & B2d & B2e).
    pose proof BR3 as (B3a & _ & _ & B3d & B3e). pose proof BR4 as (B4a & _ & _ & B4d & B4e).
     
    assert (T : forall A cs, rw_cells psegsUS m A cs ->
              disjoint_from [(ac_sp F + 432, ac_sp F + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_winSU (ac_sp F) a) ->
              rw_cells psegsUS m' A cs).
    { intros A cs H D R NX. eapply rpres_rw_cells; [exact ZP| | exact R| exact NX]. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| exact D]. }
     
    assert (SYS' : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d))).
    { eapply sys_cells_rpresSU; [exact ZP| unfold r3_winSU, vwin_al, PDSL_STATICS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; sbF; intros; lia|].
      eapply sys_cells_munchSU; [exact SYS| exact MU1| exact WM1| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, PDSL_STATICS; cbn; sbF; lia]. }
    assert (SPRE : TrampSysStmt.sys_pre psegsUS AddrUS.d_fabsent 16 m' (DslZlibS.zt_sys (d_t d)) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 RATP) (ac_lo F)).
    { unfold TrampSysStmt.sys_pre. rewrite !unsigned_lit by (unfold RATP; lia).
      split; [exact SYS'|]. split; [exact ST'|]. split; [lia|]. split; [exact MI'|].
      split; [left; unfold TrampSysStmt.SYS_END; sbF; lia| unfold RATP; lia]. }
    pose proof SYSM_RESET as SR. unfold TrampSysStmtSU.tramp_sysm_resetSU_stmt, TrampSysStmt.tramp_sysm_reset_stmt, TrampSysStmt.entry_ms in SR.
    unfold slregsSU. zstep.
    eapply evt_cut; [eapply SR; exact SPRE|]. clear SR.
    cbv beta. intros ms5 (r5 & PO5). unfold TrampSysStmt.sys_post in PO5.
    destruct PO5 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & m5 & -> & MU5 & WM5 & MI5 & ST5 & SYS5).
    rewrite app_nil_r, !unsigned_lit in MU5 by lia. rewrite unsigned_lit in ST5 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x230)))) with (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x230)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
     
    assert (TT : forall A cs, rw_cells psegsUS m A cs ->
              disjoint_from [(ac_sp F + 432, ac_sp F + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_winSU (ac_sp F) a) ->
              disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m5 A cs).
    { intros A cs H D R NX D5. eapply rw_cells_transport; [apply T; assumption| exact MU5| exact WM5| exact D5]. }
    assert (T5 : forall A cs, rw_cells psegsUS m' A cs ->
              disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m5 A cs).
    { intros A cs H D5. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| exact D5]. }
    assert (V5 : VATU m5 (ac_sp F + 432) (set_arena (fresh_vmcSU (ac_k F) (d_alloc_n d)) A4 LIVE4SU)).
    { eapply vat_transportSU; [exact V'| exact MU5| exact WM5| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; sbF; lia]. }
    assert (HP5 : RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: ac_lb F) m5).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU5| exact WM5|].
      constructor; [left; cbn; lia| constructor; [apply GzTsysLawsU.tsys_sys_write_ok| constructor]]. }
    assert (AUX5 : rauxv_ok m5 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX'| exact MU5| exact WM5|]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RAUXV_CELL.
      constructor; [cbn; lia| constructor; [cbn; lia| constructor]]. }
    assert (D5B : forall A n, rblock_range A n -> disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A n).
    { intros A n (BA & _ & BN & BT & BL). cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. clear - BA BN BT BL CE ALO AL. lia. }
    assert (BLK1' : rw_cells psegsUS m5 A1 (BCSU 0 8208)) by (apply T5; [exact BLK1| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR1]).
    assert (BLK2' : rw_cells psegsUS m5 A2 (BCSU A1 16400)) by (apply T5; [exact BLK2| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR2]).
    assert (BLK3' : rw_cells psegsUS m5 A3 (BCSU A2 32784)) by (apply T5; [exact BLK3| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR3]).
    assert (BLK4' : rw_cells psegsUS m5 A4 (BCSU A3 32784)) by (apply T5; [exact BLK4| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR4]).
    clear BLK1 BLK2 BLK3 BLK4. rename BLK1' into BLK1. rename BLK2' into BLK2. rename BLK3' into BLK3. rename BLK4' into BLK4.
    assert (STC5 : rw_cells psegsUS m5 PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))).
    { apply T5; [exact STC'| unfold statics_cells; dsjF]. }
    assert (ERR5 : rw_cells psegsUS m5 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { apply T5; [exact ERR'| unfold RERRNO; dsjF]. }
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
     
    assert (TB : forall A bs, bytes_at psegsUS m A bs -> blk_addr (ac_buf F) <= A -> A + zlength bs <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegsUS m5 A bs).
    { intros A bs H LO HI. unfold zlength in HI. clear - H LO HI MU1 MU5 ZP INB R1 R4 R5 CE ALO AL.
      eapply bytes_at_transport; [| exact MU5| cbn [disjoint_from]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      eapply rpres_bytes_at; [exact ZP| | |].
      - eapply bytes_at_transport; [exact H| exact MU1| cbn; lia].
      - right; right. exists (ac_buf F). split; [exact INB| lia].
      - unfold r3_winSU, vwin_al, PDSL_STATICS; cbn; intros; lia. }
     
    assert (PRL5 : prelro_cells0 m5).
    { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. clear - Ha UR MU1 ZP MU5 SPBIG CE ALO AL.
      rewrite MU5; [| unfold wz; rewrite unsigned_lit by lia; apply outside2SU; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| unfold r3_winSU, vwin_al, PDSL_STATICS; cbn; lia|].
      rewrite <- (UR a Ha). apply MU1. unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
    assert (SB5 : sbufs_cellsSU m5).
    { eapply sbufs_munchSU; [| exact MU5| exact WM5| unfold PDSL_STATICS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; sbF; lia].
      eapply sbufs_rpresSU; [exact ZP| unfold r3_winSU, vwin_al, PDSL_STATICS; sbF; intros; lia|].
      eapply sbufs_munchSU; [exact SB| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; sbF; lia]. }
     
    assert (PRS : presSU F (winSpSU F) m m5)
      by exact (presSU_frR F st st' [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] m m1 m' m5 HP HP1 HP' CE ALO MU1 WM1 ZP MU5 WM5).
     
    assert (SPV : sprivSU F s sv m5).
    { unfold sprivSU, SUCONSTS in *. unfold SU_S_OFF, SU_SAVES_OFF, SU_BAND_OFF in *.
      split; [| split; [| split]].
      - exists scr; apply (TT _ _ SCR); [dsjF| stkF| nwinF| dsjF].
      - apply (TT _ _ BD); [unfold const_cellsSU; dsjF| stkF| unfold const_cellsSU; nwinF| unfold const_cellsSU; dsjF].
      - exists line; apply (TT _ _ LINE); [dsjF| stkF| nwinF| dsjF].
      - apply (TT _ _ SAV); [unfold sv_cellsSU, saves_cells; dsjF| stkF| unfold sv_cellsSU, saves_cells; nwinF| unfold sv_cellsSU, saves_cells; dsjF]. }
     
    assert (BG : BegunPSU hp F (begun_dSU dF p1 p2 p3 p4) st' m5).
    { exists (set_arena (fresh_vmcSU (ac_k F) (d_alloc_n d)) A4 LIVE4SU), [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)],
             armed, far, pad1, pad2, p1, p2, p3, p4, A1, A2, A3, A4.
      split; [exact V5|].
      split. { unfold begun_dSU, zgrant; subst dF; cbv delta [fresh_dstate]; dvcbnSU.
               unfold vm_rel, fresh_vmcSU; dvcbnSU. rewrite ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8.
               assert (SEED : seed_of (nth 1 (k_cfg K) 0) = pk_seed (ac_k F)).
               { rewrite N9. apply seed_of_SU. destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
                 exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
               rewrite SEED.
               repeat (split; [first [reflexivity| unfold DSL_NONE; reflexivity| unfold SU_FNV_BASIS, fnv_basis; reflexivity| exact hs_rel_empty16SU]|]).
               reflexivity. }
      split; [exact (begun_wfSU dF p1 p2 p3 p4 VMWF eq_refl)|].
      unfold begun_dSU, zgrant. subst dF. cbv delta [fresh_dstate]. dvcbnSU.
      split. {  
        unfold BCSU in BLK1, BLK2, BLK3, BLK4; change (8208 - 16) with 8192 in BLK1; change (16400 - 16) with 16384 in BLK2; change (32784 - 16) with 32768 in BLK3, BLK4.
        apply (proj1 (rw_cells_app psegsUS m5 A4 [C8 (Z_to_bv 64 A3); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK4.
        apply (proj1 (rw_cells_app psegsUS m5 A3 [C8 (Z_to_bv 64 A2); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK3.
        apply (proj1 (rw_cells_app psegsUS m5 A2 [C8 (Z_to_bv 64 A1); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])) in BLK2.
        apply (proj1 (rw_cells_app psegsUS m5 A1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])) in BLK1.
        destruct BLK1 as [H1 _]; destruct BLK2 as [H2 _]; destruct BLK3 as [H3 _]; destruct BLK4 as [H4 _].
        cbn; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A3; split; [exact H4|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A2; split; [exact H3|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A1; split; [exact H2|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists 0; split; [exact H1|]; reflexivity. }
      split; [reflexivity|]. split; [reflexivity|].
      split. { eapply RHEAP_perm; [exact HP5|].
               apply (Permutation_app_comm [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (ac_lb F)). }
      assert (SPLIT : forall A x y n, 0 <= n -> rw_cells psegsUS m5 A [C8 x; C8 y; CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
                      rw_cells psegsUS m5 (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
      { intros A x y n N0 H. apply (proj1 (rw_cells_app psegsUS m5 A [C8 x; C8 y] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in H.
        destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (A + Z.of_nat 16) with (A + 16) in H by lia. exact H. }
      unfold BCSU in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2.
      change (32784 - 16) with 32768 in BLK3, BLK4.
      split; [apply (SPLIT _ _ _ 8192 ltac:(lia) BLK1)|]. split; [apply (SPLIT _ _ _ 16384 ltac:(lia) BLK2)|].
      split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK3)|]. split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK4)|].
      split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|]. split; [unfold PDSL_STATICS; exact STC5|].
       
      eapply (basePSU_frR F d _ st st' m m5 SPBIG TT TB (proj2 (proj2 (proj2 RHc))));
        [reflexivity| reflexivity| symmetry; exact DCF| symmetry; exact DP| reflexivity| reflexivity| exact SOE| exact ERR5| exact PRL5
        | exact SYS5| exact SB5| unfold RMallocE.rbrk_untried in NU'; exact NU'| exact MI5| exact ST5| exact AUX5]. }
     
    unfold fresh_vmcSU in V5. vat_open V5.
    zstep. zstep. zstep.
    rewrite <- N4. rewrite ED.
    destruct (Z.ltb_spec 0 (pk_pay_len (ac_k F))) as [PLp|PL0].
    - br_f Br. clear Br. apply evt_done.
      do 17 eexists. exists FR, fc, m5.
      split; [try rewrite (proj2 (Z.ltb_lt _ _) PLp); unfold SU_LOOP_HEAD, KLink.wz; reflexivity|].
      split; [exact FRM|]. split; [exact BG|]. split; [exact SPV|]. exact PRS.
    - br_t Br. clear Br. apply evt_done.
      do 17 eexists. exists FR, fc, m5.
      split; [try rewrite (proj2 (Z.ltb_ge _ _) PL0); unfold SU_TD_HEAD, KLink.wz; reflexivity|].
      split; [exact FRM|]. split; [exact BG|]. split; [exact SPV|]. exact PRS.
  Qed.
End FrRepSU.
