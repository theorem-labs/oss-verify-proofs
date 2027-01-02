(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS stage_siteS_stmt stage_consts_S ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A24.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_sites PA_model PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zib_libDPS LibRepWin_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_hnO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_shrinkP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A24_lbl S_A24_pts S_A24_walk S_A24_aux S_A24_cl S_A24_fail S_A24_tail.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Lemma bytes_le_to_Z_of_le24 : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (Z.shiftr z 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Bytes.lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.

Lemma rw_cells_C8_lit_eq24 : forall m A x y, rw_cells psegsS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le24 in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

Lemma minvsc_gz24 {rc : runConstT} : forall librep hp F (d : dstate bptr DslZlibS.zt DslZlibS.zobj) st m c,
  MemInvSc librep hp F d st m c ->
  forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g.
Proof.
  intros librep hp F d st m c (LA & LBL & H).
  repeat match type of H with _ /\ _ => first [ exact (proj1 H) | let H0 := fresh in destruct H as [H0 H]; clear H0 ] end.
  all: exact H.
Qed.

Lemma gz_keep24 : forall (d d' : dstate bptr DslZlibS.zt DslZlibS.zobj),
  (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) ->
  d_h d' = d_h d -> d_steps d' = d_steps d ->
  forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g.
Proof. intros d d' G EH ES i g Hi Hg. rewrite ES. rewrite EH in Hg. exact (G i g Hi Hg). Qed.

Lemma mf_hook24S : forall k (d : dstate bptr DslZlibS.zt DslZlibS.zobj) bl n, 0 <= k -> d_pc d <= d_fe d ->
  d_alloc_n d <= n <= d_alloc_n d + k -> mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.    



Lemma lib_frame24S {rc : runConstT} : forall F st LA LBL (m3 m4 m5 : word -> option byte),
  RMalloc_iface.RHEAP st (ac_lb F ++ LA ++ LBL) m3 -> sactx_ok F ->
  munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 224)] m3 m4 ->
  PSpPres.rpres ((ac_lb F ++ LA) ++ LBL) (ac_sp F - S_DS_FRAME) (ZiStmtDP.ziiX (ac_sp F - S_DS_FRAME + 112)) m4 m5 ->
  forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m5 (wa a) = m3 (wa a).
Proof.
  intros F st LA LBL m3 m4 m5 HP AOK MU PR a Ha.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  assert (SIMG : AddrPS.img_hi <= ATOP) by (assert (IH : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity); unfold ATOP in *; lia).
  destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]].
  1,2: assert (HbL : In b ((ac_lb F ++ LA) ++ LBL))
         by (rewrite <- app_assoc; apply in_or_app; right; apply in_or_app; first [right; exact Hb| left; apply PA_fr_lib.In_lib_arena; exact Hb]);
       pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(rewrite app_assoc; exact HbL)) as (R1 & R2 & R3 & R4 & R5);
       destruct (PR a ltac:(lia) ltac:(right; right; exists b; split; [exact HbL| exact Hr])) as [E2 _];
       [ intros [X|X]; [unfold ZiStmtDP.ZSTRM_SIZE' in X; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; unfold ATOP in *; lia
                       | pose proof (A_closeXP.hook_X_img a X) as (I1 & I2); lia] | ];
       rewrite E2; apply MU; cbn [outside]; rewrite wa_unsigned by (unfold ATOP in *; lia);
       split; [unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; unfold ATOP in *; lia| exact I].
  assert (S0 : 0 <= AddrPS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S1 : AddrPS.seg2_lo <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S2 : PDSL_STATICS + 88 <= AddrPS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S3 : PDSL_STATICS + 88 <= RLIBC) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S4 : PDSL_STATICS + 88 <= RERRNO) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S5 : PDSL_STATICS + 88 <= RSSP_GUARD) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S6 : RGOT_SSP + 8 <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S7 : AddrPS.d_fa_n + AddrPS.dz_fa_n <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S8 : PDSL_STATICS + 88 <= PAEF_BLOCK + 8) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (IH : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity).
  destruct (PR a ltac:(lia)) as [E2 _].
  - right; left. split; [lia|]. unfold RMalloc_iface.ralloc_static. lia.
  - intros [X|X]; [unfold ZiStmtDP.ZSTRM_SIZE' in X; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; unfold ATOP in *; lia|].
    unfold ZdStmtDP.hook_XP in X. lia.
  - rewrite E2. apply MU. cbn [outside]. rewrite wa_unsigned by lia.
    split; [unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; unfold ATOP in *; lia| exact I].
Qed.



Lemma lib_frame_XW24S {rc : runConstT} : forall F st LA LBL (m3 m8 : word -> option byte) (XW : Z -> Prop),
  RMalloc_iface.RHEAP st (ac_lb F ++ LA ++ LBL) m3 -> sactx_ok F ->
  PSpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m3 m8 ->
  forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> ~ XW a -> m8 (wa a) = m3 (wa a).
Proof.
  intros F st LA LBL m3 m8 XW HP AOK PR a Ha NX.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  assert (SIMG : AddrPS.img_hi <= ATOP) by (assert (IH : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity); unfold ATOP in *; lia).
  destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]].
  1,2: assert (HbL : In b (ac_lb F ++ LA ++ LBL))
         by (apply in_or_app; right; apply in_or_app; first [right; exact Hb| left; apply PA_fr_lib.In_lib_arena; exact Hb]);
       pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5);
       destruct (PR a ltac:(lia) ltac:(right; right; exists b; split; [exact HbL| exact Hr])) as [E2 _];
       [ intros [[[X|X]|X]|X];
         [ unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_DS_SAVES_OFF in *; unfold ATOP in *; lia
         | unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; unfold ATOP in *; lia
         | exact (NX X)
         | pose proof (A_closeXP.hook_X_img a X) as (I1 & I2); lia ]
       | exact E2 ].
  assert (S0 : 0 <= AddrPS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S1 : AddrPS.seg2_lo <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S2 : PDSL_STATICS + 88 <= AddrPS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S3 : PDSL_STATICS + 88 <= RLIBC) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S4 : PDSL_STATICS + 88 <= RERRNO) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S5 : PDSL_STATICS + 88 <= RSSP_GUARD) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S6 : RGOT_SSP + 8 <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S7 : AddrPS.d_fa_n + AddrPS.dz_fa_n <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S8 : PDSL_STATICS + 88 <= PAEF_BLOCK + 8) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (IH : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity).
  destruct (PR a ltac:(lia)) as [E2 _].
  - right; left. split; [lia|]. unfold RMalloc_iface.ralloc_static. lia.
  - intros [[[X|X]|X]|X].
    + unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_DS_SAVES_OFF in *; unfold ATOP in *; lia.
    + unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; unfold ATOP in *; lia.
    + exact (NX X).
    + unfold A_closeXP.hook_XP in X. lia.
  - exact E2.
Qed.

 
Lemma mf_hookt24S : forall k (d : dstate bptr DslZlibS.zt DslZlibS.zobj) t bl bl' n, 0 <= k -> d_pc d <= d_fe d ->
  d_alloc_n d <= n <= d_alloc_n d + k -> mf k d (sd_blocks (sd_t (sd_alloc_n (sd_blocks d bl) n) t) bl').
Proof. intros k d t bl bl' n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

 
Local Ltac bnd24 h1 h2 h3 h4 h5 h6 := clear - h1 h2 h3 h4 h5 h6; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; unfold ATOP in *; lia.
Local Ltac mod24 h := clear - h; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; Z.div_mod_to_equations; lia.
 
Local Ltac flia_end := repeat match goal with H : _ /\ _ |- _ => destruct H end;
  unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF, S_DS_SAVES_OFF, stage_consts_S.STAGE_DEPTHP in *; unfold ATOP in *; lia.
Local Ltac flia h := clear - h; flia_end.
Local Ltac flia2 h h' := clear - h h'; flia_end.
Local Ltac flia3 h h' h'' := clear - h h' h''; flia_end.
 
Local Ltac cfact24 := first [apply Z.leb_le; vm_compute; reflexivity| left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity].



Lemma aef_cells_back24S {rc : runConstT} : forall (d : dstate bptr DslZlibS.zt DslZlibS.zobj) (m5 m6 m7 : word -> option byte) (SP : Z)
    (LB : list block) (SP' : Z) (X : Z -> Prop),
  aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 d ->
  munch [(SP + 112, SP + 224); (SP + 64, SP + 112)] m5 m6 -> wmono psegsS m5 m6 -> AddrPS.img_hi <= SP ->
  PSpPres.rpres LB SP' X m6 m7 -> (forall a, AddrPS.img_lo <= a < AddrPS.img_hi -> ~ X a) ->
  aef_cells psegsS PAEF_BLOCK PAEF_EXT m7 d.
Proof.
  intros d m5 m6 m7 SP LB SP' X AEF5 MU56 WM56 SPH PR67 NZIMG.
  assert (SGL : AddrPS.img_lo <= AddrPS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
  destruct AEF5 as (AR & NC & EL & (rest & RL & EXT)). unfold aef_cells.
  assert (T : forall A cs, rw_cells psegsS m5 A cs -> AddrPS.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrPS.img_hi ->
                (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
                (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
                rw_cells psegsS m7 A cs).
  { intros A cs RW H1 H2 H3 H4 H5 H6.
    assert (RW6 : rw_cells psegsS m6 A cs) by (eapply rw_cells_transport; [exact RW| exact MU56| exact WM56| cbn; clear - H1 H2 SPH; lia]).
    eapply PSpPres.rpres_rw_cells; [exact PR67| exact RW6| right; left; repeat split; assumption|].
    intros a Ha. apply NZIMG. clear - Ha H1 H2 SGL; lia. }
  split; [apply T; [exact AR| cfact24 ..]|].
  split; [apply T; [exact NC| cfact24 ..]|].
  split; [apply T; [exact EL| cfact24 ..]|].
  exists rest. split; [exact RL|]. apply T; [exact EXT| cfact24 ..].
Qed.

Section Arm24S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.

   
  Hypothesis STAGE : stage_siteS_stmt.stage_siteS_stmt librep hp.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.    
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt.
   
  Hypothesis LR_LBL_REL : LibRepWin_r2.LR_LBL_REL_stmt librep.
  Hypothesis LR_WIN_GET : LibRepWin_r2.LR_WIN_GET_stmt librep.
  Hypothesis LR_WIN_SET : LibRepWin_r2.LR_WIN_SET_stmt librep.
  Hypothesis ZIB : zib_libDPS.zib_libDPS_stmt.    

   
  Hypothesis Z24S : zstepS 24%N = Spec.DslSpec.ZArmsGen.op_inf_back raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK24S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 24%N.
  Hypothesis BKK24S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 24%N.


   
  Lemma S_A24_of_core :
    arm_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 24%N ->
    S_A24.S_A24_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    intros CORE. unfold S_A24.S_A24_stmt.
    apply (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 24%N).
    - apply arm_stmtSx_of. exact CORE.
    - exact BK24S.
    - exact BKK24S.
  Qed.

   
   
   
  

  Lemma a24_headS : forall (Q : machine_state -> Prop) (SP V Din Dwin : Z) (v : vmc) (P : list byte) (m : word -> option byte)
      (y1 y2 : word) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrPS.img_hi <= V -> V + 648 <= 2^64 ->
    VAT psegsS m V v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre V v P -> mv_prog v + mv_prog_len v <= V ->
    flag_ok (nx1 v) ->
    0 < Din < 2^64 -> 0 < Dwin < 2^64 ->
    rw_cells psegsS m AddrPS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
    (forall (m2 : word -> option byte) (z14 : word),
       VAT psegsS m2 V (flag_vmc (nx1 v) P) -> u8ro psegsS m2 (mv_prog v) P -> mem_inv psegsS m2 ->
       munch [(V + 16, V + 24); (V + 576, V + 584)] m m2 -> wmono psegsS m m2 ->
       rw_cells psegsS m2 AddrPS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
       evt psegsS Q (MS (mkR (Z_to_bv 64 S_IB_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 V)
                             (Z_to_bv 64 Din) (Z_to_bv 64 8192) (Z_to_bv 64 2) z14 x15 x16 x17
                             (Z_to_bv 64 (Z.land (u8_val v P) 7 + 8)) (Z_to_bv 64 (flag_val (nx1 v) P)) (Z_to_bv 64 PDSL_STATICS)
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m2 (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 S_IB_ENTRY) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros VH VB VA PB MI PRE PLO FOK DIN DWIN SC K.
    assert (SCB : AddrPS.d_sc_in + 32 <= AddrPS.img_hi) by (vm_compute; congruence).
    eapply sw_head; [exact VH| exact VB| exact VA| exact PB| exact MI| exact PRE| exact PLO|].
    intros m1 z11 z12 VA1 PB1 MI1 MU1 WM1.
    pose proof (FLAG SP V (nx1 v) P m1 F fc (Z_to_bv 64 S_IB_RET_FLAG) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 z11 z12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (Z.land (u8_val v P) 7 + 8)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                 VA1 PB1 MI1 (u8_pre_next V v P PRE) FOK) as FL.
    unfold flag_siteS.S_DSL_FLAG in FL.
    eapply evt_cut; [exact FL|].
    cbv beta. intros ms2 PO. unfold flag_siteS.P_dsl_flag_S_post in PO.
    destruct PO as (w1 & w11 & w12 & w13 & w14 & m2 & -> & MU2 & WM2 & MI2 & VA2 & PB2).
    rewrite (ret_pc_even S_IB_RET_FLAG) by (unfold S_IB_RET_FLAG; vm_compute; first [split; congruence| reflexivity]).
    assert (SC1 : rw_cells psegsS m1 AddrPS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)]).
    { eapply rw_cells_transport; [exact SC| exact MU1| exact WM1|]. cbn. lia. }
    assert (SC2 : rw_cells psegsS m2 AddrPS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)]).
    { eapply rw_cells_transport; [exact SC1| exact MU2| exact WM2|]. cbn. lia. }
    eapply sw_flag_ret; [exact DIN| exact DWIN| exact MI2| exact SC2|].
    apply (K m2 w14); [exact VA2| exact PB2| exact MI2| | eapply wmono_trans; [exact WM1| exact WM2]| exact SC2].
    eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2].
    unfold sub_fp. cbn [outside]. intros x Hx. tauto.
  Qed.
   
  Lemma ib_after_back24S :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (MI : MemInvSc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : eq (d_nbits d) 0),
    forall (LSV : eq (length sv) 13%nat),
    forall (SAV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) S_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsS m (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 232 loc) nil)),
    forall (FRM : frm0 fc),
    forall (FCAP : forall _ : N.le 28 24, Z.le (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX),
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegsS m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RMalloc_iface.RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (C6B : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR : librep m d (pws c) LA LBL),
    forall (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : StdioFiles.stdout_file m (ps_so st)),
    forall (P : list (bv 8)),
    forall (PAY : bytes_at psegsS m (ac_pay F) P),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsS m RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d)))) nil)),
    forall (UP : RDriver_iface.stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (d_t d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : RMallocTree.rauxv_ok m (ac_ab F)),
    forall (lb0 lb1 lb2 lb3 : list (bv 8)),
    forall (L0 : rw_cells psegsS m (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 64 lb0) nil)),
    forall (L1 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (cons (CB 48 lb1) nil)),
    forall (L2 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (cons (CB 112 lb2) nil)),
    forall (L3 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) (cons (CB 8 lb3) nil)),
    forall (RM1 : Z.le (d_pc d) (d_fe d)),
    forall (RM2 : Z.lt (Z.add (d_alloc_n d) ARM_TICKS_MAX) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (b : Z),
    forall (d1 : dstate bptr zt zobj),
    forall (EU1 : eq (u8D d) (pair b d1)),
    forall (UB1 : eq b (u8_val c P)),
    forall (c1 : vmc),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeep d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (BR : and (Z.le 0 b) (Z.lt b 256)),
    forall (K1P : eq (d_prog d1) (d_prog d)),
    forall (PC1 : Z.le (d_pc d1) (d_fe d1)),
    forall (kf : bool),
    forall (d2 : dstate bptr zt zobj),
    forall (EFL : eq (flagD d1) (pair kf d2)),
    forall (KFV : eq (Z.b2z kf) (flag_val c1 P)),
    forall (c2 : vmc),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (K2 : dkeep d1 d2),
    forall (MF2 : mf 0 d1 d2),
    forall (DI2 : dinv d2),
    forall (K02 : dkeep d d2),
    forall (E2P : eq (d_prog d2) (d_prog d)),
    forall (E2C : eq (d_cfg d2) (d_cfg d)),
    forall (E2F : eq (d_fe d2) (d_fe d)),
    forall (E2H : eq (d_h d2) (d_h d)),
    forall (E2T : eq (d_t d2) (d_t d)),
    forall (E2A : eq (d_arena d2) (d_arena d)),
    forall (E2B : eq (d_blocks d2) (d_blocks d)),
    forall (E2S : eq (d_sched32 d2) (d_sched32 d)),
    forall (E2N : eq (d_alloc_n d2) (d_alloc_n d)),
    forall (E2OB : eq (d_out_bytes d2) (d_out_bytes d)),
    forall (E2OW : eq (d_out_written d2) (d_out_written d)),
    forall (E2DG : eq (d_digest d2) (d_digest d)),
    forall (E2TE : eq (d_terse d2) (d_terse d)),
    forall (ZIO : eq (zt_in_ok (d_t d)) true),
    forall (ZOO : eq (zt_out_ok (d_t d)) true),
    forall (ZDO : eq (zt_dict_ok (d_t d)) true),
    forall (ZWO : eq (zt_win_ok (d_t d)) true),
    forall (LA0 : list block),
    forall (p1 p2 p3 p4 : bptr),
    forall (A1 A2 A3 A4 : Z),
    forall (jj1 jj2 jj3 : list (bv 8)),
    forall (ELA : eq LA (app LA0 (cons (pair (pair p4 A4) 32784) (cons (pair (pair p3 A3) 32784) (cons (pair (pair p2 A2) 16400) (cons (pair (pair p1 A1) 8208) nil)))))),
    forall (SPC : rw_cells psegsS m AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (J1 : rw_cells psegsS m (Z.add A1 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) jj1) nil)),
    forall (J2 : rw_cells psegsS m (Z.add A2 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) jj2) nil)),
    forall (J3 : rw_cells psegsS m (Z.add A3 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) jj3) nil)),
    forall (wb : Z),
    forall (WBR0 : and (Z.le 8 wb) (Z.le wb 15)),
    forall (EWB : eq (Z.add (Z.land (u8_val c P) 7) 8) wb),
    forall (WFC : vmc_wf c),
    forall (PRE : u8_pre (Z.add (ac_sp F) S_V_OFF) c (to_bytes (d_prog d))),
    forall (PPOS : Z.lt 0 (ac_pay F)),
    forall (PTOP : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) ATOP),
    forall (E1 : eq (mv_prog c) (ac_pay F)),
    forall (E2 : eq (mv_prog_len c) (zlength (d_prog d))),
    forall (E3 : eq (mv_pc c) (d_pc d)),
    forall (E4 : eq (mv_op_off c) (d_op_off d)),
    forall (E5 : eq (mv_frame_end c) (d_fe d)),
    forall (Erest : and (eq (mv_cfg c) (ac_cfg F)) (and (eq (mv_cfg_len c) (zlength (d_cfg d))) (and (eq (mv_repeats c) (d_repeats d)) (and (eq (mv_terse c) (zb (d_terse d))) (and (eq (mv_step_max c) (d_step_max d)) (and (eq (mv_budget c) (d_budget d)) (and (eq (mv_steps c) (d_steps d)) (and (eq (mv_n_ok c) (d_n_ok d)) (and (eq (mv_n_liberr c) (d_n_liberr d)) (and (eq (mv_n_skip c) (d_n_skip d)) (and (eq (mv_saw_liberr c) (zb (d_saw_liberr d))) (and (eq (mv_last_rc c) (d_last_rc d)) (and (eq (mv_n_chk c) (d_n_chk d)) (and (eq (mv_n_fail c) (d_n_fail d)) (and (eq (mv_failed c) (zb (d_failed d))) (and (eq (mv_alloc_base c) (d_alloc_base d)) (and (eq (mv_out_bytes c) (d_out_bytes d)) (and (eq (mv_out_written c) (d_out_written d)) (and (eq (mv_digest c) (d_digest d)) (and (eq (mv_rng c) (d_rng d)) (and (eq (mv_live c) (d_live d)) (and (hs_rel hp (d_h d) (mv_h c)) (and (eq (mv_bits c) (d_bits d)) (eq (mv_nbits c) (d_nbits d))))))))))))))))))))))))),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (CE : Z.le ATOP (ac_lo F)),
    forall (ALO : Z.le (Z.add (ac_lo F) ARM_STACK_S) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : eq (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (PB : u8ro psegsS m (mv_prog c) P),
    forall (PLOc : Z.le (Z.add (mv_prog c) (mv_prog_len c)) (Z.add (ac_sp F) S_V_OFF)),
    forall (FOK : flag_ok (nx1 c)),
    forall (IN1 : In (pair (pair p1 A1) 8208) (app (ac_lb F) (app LA LBL))),
    forall (IN4 : In (pair (pair p4 A4) 32784) (app (ac_lb F) (app LA LBL))),
    forall (B11 : Z.lt 0 A1),
    forall (B12 : eq (Z.modulo A1 16) 0),
    forall (B13 : Z.le 0 8208),
    forall (B14 : Z.le (Z.add A1 8208) ATOP),
    forall (B15 : or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)),
    forall (B41 : Z.lt 0 A4),
    forall (B42 : eq (Z.modulo A4 16) 0),
    forall (B43 : Z.le 0 32784),
    forall (B44 : Z.le (Z.add A4 32784) ATOP),
    forall (B45 : or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4)),
    forall (FB : and (Z.le 140735332483072 ATOP) (and (Z.le ATOP 140737479966720) (and (Z.le ATOP (ac_lo F)) (and (Z.le (Z.add (ac_lo F) ARM_STACK_S) (Z.sub (ac_sp F) S_DS_FRAME)) (and (Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)) (and (Z.le (ac_ab F) (Z.pow 2 47)) (and (Z.lt 0 A1) (and (eq (Z.modulo A1 16) 0) (and (Z.le 0 8208) (and (Z.le (Z.add A1 8208) ATOP) (and (or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)) (and (Z.lt 0 A4) (and (eq (Z.modulo A4 16) 0) (and (Z.le 0 32784) (and (Z.le (Z.add A4 32784) ATOP) (or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4))))))))))))))))),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (z14 : bv 64),
    forall (VA2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) (flag_vmc (nx1 c) P)),
    forall (PB2 : u8ro psegsS m2 (mv_prog c) P),
    forall (MI2 : mem_inv psegsS m2),
    forall (MU02 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) nil)) m m2),
    forall (WM02 : wmono psegsS m m2),
    forall (SC2 : rw_cells psegsS m2 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (EHV2 : eq (mv_h c2) (mv_h c)),
    forall (EAR2 : eq (mv_arena c2) (mv_arena c)),
    forall (PWS2 : eq (pws c2) (pws c)),
    forall (MC2 : MemInvSc librep hp F d2 st m2 c2),
    forall (SP21 : rw_cells psegsS m2 (Z.add (Z.add PDSL_STATICS 8) (Z.mul 8 (Z.of_nat 0))) (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (SP24 : rw_cells psegsS m2 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : bv 64),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (c3 : vmc),
    forall (MC3 : MemInvSc librep hp F d3 st m3 c3),
    forall (EH3 : eq (mv_h c3) (mv_h c2)),
    forall (EA3 : eq (mv_arena c3) (mv_arena c2)),
    forall (K23 : dkeep d2 d3),
    forall (MF23 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (INL : Z.le (zlength inb) 8192),
    forall (INB3 : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) inb),
    forall (BYT3 : bytes_at psegsS m3 (Z.add A1 16) (to_bytes inb)),
    forall (MU23 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 168) (Z.add (Z.add (ac_sp F) S_V_OFF) 176)) (cons (pair (Z.add A1 16) (Z.add (Z.add A1 16) (Z.of_N (stage_consts_S.scr_cap 0)))) (cons (pair (Z.sub (Z.sub (ac_sp F) S_DS_FRAME) stage_consts_S.STAGE_DEPTHP) (Z.sub (ac_sp F) S_DS_FRAME)) nil)))) m2 m3),
    forall (WM23 : wmono psegsS m2 m3),
    forall (PR23 : presS F (winVS F) m2 m3),
    forall (LA3 LBL3 : list block),
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (CH3 : arena_chain psegsS m3 (mv_arena c3) (d_arena d3) LA3),
    forall (SCR3 : scratch_ok m3 d3 LA3),
    forall (HP3 : RMalloc_iface.RHEAP st (app (ac_lb F) (app LA3 LBL3)) m3),
    forall (C6B3 : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 d3),
    forall (SO3 : StdioFiles.stdout_file m3 (ps_so st)),
    forall (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (d_prog d3))),
    forall (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (d_cfg d3))),
    forall (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB23 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d3))) (ac_pay F)),
    forall (IB33 : Z.le (Z.add (ac_pay F) (zlength (d_prog d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR3 : rw_cells psegsS m3 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (UP3 : RDriver_iface.stdout_ptr_cells m3),
    forall (UR3 : prelro_cells0 m3),
    forall (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (d_t d3))),
    forall (SB3 : sbufs_cellsS m3),
    forall (MEMI3 : mem_inv psegsS m3),
    forall (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)),
    forall (AUX3 : RMallocTree.rauxv_ok m3 (ac_ab F)),
    forall (FAR3 : rw_cells psegsS m3 S_IB_FA_READY (cons (CB 1 (cons (Z_to_bv 8 1) nil)) nil)),
    forall (L23 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (cons (CB 112 lb2) nil)),
    forall (SC3 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : bv 64),
    forall (MI4 : mem_inv psegsS m4),
    forall (MU34 : munch (cons (pair (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224)) nil) m3 m4),
    forall (WM34 : wmono psegsS m3 m4),
    forall (ZF4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) ib_fresh_cells),
    forall (FA4 : rw_cells psegsS m4 S_IB_FA_READY (cons (CB 1 (cons (Z_to_bv 8 1) nil)) nil)),
    forall (SPC4 : rw_cells psegsS m4 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (HP4 : RMalloc_iface.RHEAP st (app (app (ac_lb F) LA3) LBL3) m4),
    forall (AUX4 : RMallocTree.rauxv_ok m4 (ac_ab F)),
    forall (ERR4 : rw_cells psegsS m4 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (AEF4 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 d3),
    forall (ST4L : stk psegsS m4 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (LBR3 : LibBlkMap.lbl_rel (d_blocks d3) LBL3),
    forall (SCH3 : and (Z.le 0 (d_sched32 d3)) (Z.lt (d_sched32 d3) (Z.pow 2 32))),
    forall (AN3 : and (Z.le 0 (d_alloc_n d3)) (Z.lt (d_alloc_n d3) (Z.pow 2 31))),
    forall (CF3 : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (d_cfg d3)),
    forall (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3)),
    forall (ist : inflate_state),
    forall (z1 : zstrm),
    forall (st4 : PState),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : bv 64),
    forall (FR4 : bvmap 5 (bv 64)),
    forall (fc4 : bv 32),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (i0 : N),
    forall (p0 : bptr),
    forall (n0 : Z),
    forall (blk0 : block),
    forall (FRM4 : frm0 fc4),
    forall (n4 : Z),
    let d4 : dstate bptr zt zobj := sd_alloc_n (sd_blocks d3 (cons (pair i0 (pair p0 n0)) (d_blocks d3))) n4 in
    forall (EN4 : eq n4 (d_alloc_n d4)),
    forall (AN4 : and (Z.le (d_alloc_n d3) n4) (Z.le n4 (Z.add (d_alloc_n d3) ZiStmtDP.ZI_TICKS))),
    forall (NBI : forall (b : N) (_ : In b (cons (fst (pair i0 (pair p0 n0))) nil)), and (Z.le (d_alloc_n d3) (Z.of_N b)) (Z.lt (Z.of_N b) n4)),
    forall (NBND : List.NoDup (cons (fst (pair i0 (pair p0 n0))) nil)),
    forall (EP0 : eq (blk_id blk0) p0),
    forall (EN0 : eq (blk_size blk0) n0),
    let LB5 : list block := app (app (ac_lb F) LA3) (cons blk0 LBL3) in
    forall (HP5 : RMalloc_iface.RHEAP st4 LB5 m5),
    forall (CB5 : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st4))) Malloc.BrkUntried)),
    forall (SO5 : eq (ps_so st4) (ps_so st)),
    forall (AEF5 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 d4),
    forall (MI5 : mem_inv psegsS m5),
    forall (ST5 : stk psegsS m5 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (ERR5 : rw_cells psegsS m5 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (AUX5 : RMallocTree.rauxv_ok m5 (ac_ab F)),
    forall (PR45 : PSpPres.rpres (app (app (ac_lb F) LA3) LBL3) (Z.sub (ac_sp F) S_DS_FRAME) (zib_libDPS.zbiX (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112)) m4 m5),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) Z_OK) (Z.lt Z_OK (Z.pow 2 31))),
    forall (EI0 : eq i0 (is_self_blk ist)),
    forall (WS4 : and (Z.lt 0 (is_wsize ist)) (Z.le (is_wsize ist) zib_libDPS.WIN_P)),
    forall (WN4 : eq (is_wnext ist) 0),
    forall (SN4 : eq (is_sane ist) 1),
    forall (S : Z),
    forall (j1 j2 : list (bv 8)),
    let L5 : forall _ : N, option block := LibBlkMap.bmap (cons (pair i0 (pair p0 n0)) (d_blocks d3)) (cons blk0 LBL3) in
    forall (GR4 : ZRepP.grant_at L5 (is_self_blk ist) S zib_libDPS.ISTATE_SIZE),
    forall (ZS5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (zib_libDPS.zstrm_back_cells j1 S j2)),
    forall (BR5 : zib_libDPS.brep_infP m5 L5 S (Z.add A4 16) ist),
    forall (IHI : Z.lt 1667072 (Z.pow 2 40)),
    forall (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (V5 : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (T5 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m A cs) (_ : Z.le (Z.sub (ac_sp F) S_DS_FRAME) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)) (_ : or (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112)) (Z.le (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) A)), rw_cells psegsS m5 A cs),
    forall (SVS : eq (Z.of_nat (cells_size (map C8 sv))) 104),
    forall (L05 : rw_cells psegsS m5 (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 64 lb0) nil)),
    forall (L15 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (cons (CB 48 lb1) nil)),
    forall (L35 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) (cons (CB 8 lb3) nil)),
    forall (SAV5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) S_DS_SAVES_OFF) (map C8 sv)),
    forall (SCI : and (Z.le AddrPS.seg2_lo AddrPS.d_sc_in) (and (Z.le (Z.add AddrPS.d_sc_in 32) 1667072) (and (or (Z.le (Z.add AddrPS.d_sc_in 32) RLIBC) (Z.le (Z.add RCTX 928) AddrPS.d_sc_in)) (and (or (Z.le (Z.add AddrPS.d_sc_in 32) RERRNO) (Z.le (Z.add RERRNO 4) AddrPS.d_sc_in)) (and (or (Z.le (Z.add AddrPS.d_sc_in 32) RSSP_GUARD) (Z.le (Z.add RSSP_GUARD 8) AddrPS.d_sc_in)) (or (Z.le (Z.add AddrPS.d_sc_in 32) RGOT_SSP) (Z.le (Z.add RGOT_SSP 8) AddrPS.d_sc_in))))))),
    forall (SCH : and (or (Z.le (Z.add PAEF_BLOCK 12) AddrPS.d_sc_in) (Z.le (Z.add AddrPS.d_sc_in 32) (Z.add PAEF_BLOCK 8))) (or (Z.le (Z.add AddrPS.d_fa_n 4) AddrPS.d_sc_in) (Z.le (Z.add AddrPS.d_sc_in 32) AddrPS.d_fa_n))),
    forall (SPC5 : rw_cells psegsS m5 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (E3P : eq (d_prog d3) (d_prog d2)),
    forall (E3C : eq (d_cfg d3) (d_cfg d2)),
    forall (E3F : eq (d_fe d3) (d_fe d2)),
    forall (E3H : eq (d_h d3) (d_h d2)),
    forall (E3T : eq (d_t d3) (d_t d2)),
    forall (E3A : eq (d_arena d3) (d_arena d2)),
    forall (E3B : eq (d_blocks d3) (d_blocks d2)),
    forall (E3S : eq (d_sched32 d3) (d_sched32 d2)),
    forall (E3N : eq (d_alloc_n d3) (d_alloc_n d2)),
    forall (E3OB : eq (d_out_bytes d3) (d_out_bytes d2)),
    forall (E3OW : eq (d_out_written d3) (d_out_written d2)),
    forall (E3DG : eq (d_digest d3) (d_digest d2)),
    forall (E3TE : eq (d_terse d3) (d_terse d2)),
    forall (PC3a : and (Z.le (d_pc d2) (d_pc d3)) (Z.le (d_pc d3) (d_fe d2))),
    forall (FE3a : eq (d_fe d3) (d_fe d2)),
    forall (WB5 : eq (is_window_blk ist) None),
    forall (I0F : and (Z.le (d_alloc_n d3) (Z.of_N i0)) (Z.lt (Z.of_N i0) n4)),
    forall (L5I : eq (L5 (is_self_blk ist)) (Some blk0)),
    forall (SZ0 : Z.le (Z.add S zib_libDPS.ISTATE_SIZE) (Z.add (blk_addr blk0) (blk_size blk0))),
    forall (ES0 : eq S (Z.add (blk_addr blk0) ZRepP.HOOK_HDR)),
    forall (IN0 : In blk0 LB5),
    forall (R01 : Z.lt 0 (blk_addr blk0)),
    forall (R02 : eq (Z.modulo (blk_addr blk0) 16) 0),
    forall (R03 : Z.le 0 (blk_size blk0)),
    forall (R04 : Z.le (Z.add (blk_addr blk0) (blk_size blk0)) ATOP),
    forall (R05 : or (Z.le (Z.add (blk_addr blk0) (blk_size blk0)) 65536) (Z.le 1667072 (blk_addr blk0))),
    forall (L3SUB : forall (b : block) (_ : In b (app (ac_lb F) (app LA3 LBL3))), In b LB5),
    forall (LA03 : list block),
    forall (q1 q2 q3 q4 : bptr),
    forall (B2' B3' : Z),
    forall (k1 k2 k3 : list (bv 8)),
    forall (INW3 : In (pair (pair q4 A4) 32784) (app (ac_lb F) (app LA3 LBL3))),
    forall (ELA3 : eq LA3 (app LA03 (cons (pair (pair q4 A4) 32784) (cons (pair (pair q3 B3') 32784) (cons (pair (pair q2 B2') 16400) (cons (pair (pair q1 A1) 8208) nil)))))),
    forall (SCS3 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add B2' 16))) (cons (C8 (Z_to_bv 64 (Z.add B3' 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (INI3 : In (pair (pair q1 A1) 8208) (app (ac_lb F) (app LA3 LBL3))),
    forall (W32 : eq (Z.modulo A4 16) 0),
    forall (W31 : Z.lt 0 A4),
    forall (W33 : Z.le 0 32784),
    forall (W35 : or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4)),
    forall (W34 : Z.le (Z.add A4 32784) ATOP),
    forall (I32 : eq (Z.modulo A1 16) 0),
    forall (I31 : Z.lt 0 A1),
    forall (I33 : Z.le 0 8208),
    forall (SC31 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (I35 : or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)),
    forall (I34 : Z.le (Z.add A1 8208) ATOP),
    forall (SC34 : rw_cells psegsS m3 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (SP31 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (SP34 : rw_cells psegsS m3 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (EB1 : eq (Z.add A1 16) (Z.add A1 16)),
    forall (EB4 : eq (Z.add A4 16) (Z.add A4 16)),
    forall (WCs : list cell),
    forall (WIN3 : rw_cells psegsS m3 (Z.add A4 16) WCs),
    forall (WINL4 : eq (arr_len (zt_win (d_t d3))) (Z.of_N SC_WIN)),
    forall (WINB4 : forall j : Z, and (Z.le 0 (arr_get (zt_win (d_t d3)) j)) (Z.lt (arr_get (zt_win (d_t d3)) j) 256)),
    forall (WSZ : eq (Z.of_nat (cells_size WCs)) 32768),
    forall (WIN4 : rw_cells psegsS m4 (Z.add A4 16) WCs),
    forall (WIN5 : rw_cells psegsS m5 (Z.add A4 16) WCs),
    forall (BYT4 : bytes_at psegsS m4 (Z.add A1 16) (to_bytes inb)),
    forall (BYT5 : bytes_at psegsS m5 (Z.add A1 16) (to_bytes inb)),
    forall (oc0 : ZArmsGen.ib_outst),
    forall (bytes : list Z),
    let res : InfBack.ib_result := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (pair kf inb) oc0 (zib_libDPS.ib_in_n bytes (pair kf inb)) in
    forall (ERES : eq (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) false inb (pair true inb) oc0 (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) true nil (pair false inb) oc0 (zlength inb)) res),
    let d5 : dstate bptr zt zobj := sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res)) in
    forall (LJ1 : eq (length j1) 56%nat),
    forall (WBR : and (Z.le 8 wb) (Z.le wb 15)),
    forall (INR : and (Z.le 0 (zlength inb)) (Z.lt (zlength inb) (Z.pow 2 32))),
    forall (PREV : or (eq (flag_val (nx1 c) P) 0) (eq (flag_val (nx1 c) P) 1)),
    forall (DIN : and (Z.le 0 (Z.add A1 16)) (Z.lt (Z.add A1 16) (Z.pow 2 64))),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MI6 : mem_inv psegsS m6),
    forall (MU56 : munch (cons (pair (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224)) (cons (pair (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112)) nil)) m5 m6),
    forall (WM56 : wmono psegsS m5 m6),
    forall (CTX6 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (ib_ctx0_cells (Z.add A1 16) (zlength inb) (if kf then 1 else 0))),
    forall (ZST6 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (ib_zst_cells (if Z.eqb (if kf then 1 else 0) 1 then Z.add A1 16 else 0) (if Z.eqb (if kf then 1 else 0) 1 then zlength inb else 0) (firstn 44 (skipn 4 (skipn 8 j1))) S j2)),
    forall (SPC6 : rw_cells psegsS m6 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (AP0 : forall (b : block) (_ : In b (app (ac_lb F) (app LA3 LBL3))), or (Z.le (Z.add (blk_addr b) (blk_size b)) (blk_addr blk0)) (Z.le (Z.add (blk_addr blk0) (blk_size blk0)) (blk_addr b))),
    forall (HP6 : RMalloc_iface.RHEAP st4 LB5 m6),
    forall (AUX6 : RMallocTree.rauxv_ok m6 (ac_ab F)),
    forall (ERR6 : rw_cells psegsS m6 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (ST6L : stk psegsS m6 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (WIN6 : rw_cells psegsS m6 (Z.add A4 16) WCs),
    forall (V6 : VAT psegsS m6 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (BYT6 : bytes_at psegsS m6 (Z.add A1 16) (to_bytes inb)),
    forall (BR6 : zib_libDPS.brep_infP m6 L5 S (Z.add A4 16) ist),
    forall (UR4 : prelro_cells0 m4),
    forall (URR : and (Z.le AddrPS.seg2_lo RDriver_iface.PRELRO_LO) (and (Z.le RDriver_iface.PRELRO_HI 1667072) (and (or (Z.le RDriver_iface.PRELRO_HI RLIBC) (Z.le (Z.add RCTX 928) RDriver_iface.PRELRO_LO)) (and (or (Z.le RDriver_iface.PRELRO_HI RERRNO) (Z.le (Z.add RERRNO 4) RDriver_iface.PRELRO_LO)) (and (or (Z.le RDriver_iface.PRELRO_HI RSSP_GUARD) (Z.le (Z.add RSSP_GUARD 8) RDriver_iface.PRELRO_LO)) (and (or (Z.le RDriver_iface.PRELRO_HI RGOT_SSP) (Z.le (Z.add RGOT_SSP 8) RDriver_iface.PRELRO_LO)) (and (or (Z.le RDriver_iface.PRELRO_HI (Z.add PAEF_BLOCK 8)) (Z.le (Z.add PAEF_BLOCK 12) RDriver_iface.PRELRO_LO)) (or (Z.le RDriver_iface.PRELRO_HI AddrPS.d_fa_n) (Z.le (Z.add AddrPS.d_fa_n 4) RDriver_iface.PRELRO_LO))))))))),
    forall (UR5 : prelro_cells0 m5),
    forall (UR6 : prelro_cells0 m6),
    forall (PRE6 : eq (flag_val (nx1 c) P) (if kf then 1 else 0)),
    forall (CTX6' : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (zib_libDPS.ibctx_cells (Z.add A1 16) (pair kf inb) oc0 (Z_to_bv 64 0))),
    forall (ZST6' : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (zib_libDPS.zstrm_back_in_cells (if kf then Z.add A1 16 else 0) (zlength bytes) (firstn 44 (skipn 4 (skipn 8 j1))) S j2)),
    forall (NZB : forall (a : Z) (_ : and (Z.le (Z.add A1 16) a) (Z.lt a (Z.add A1 8208))), not (zib_libDPS.zbX L5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (Z.add A4 16) ist a)),
    forall (NZIN : forall (a : Z) (_ : and (Z.le (Z.add A1 16) a) (Z.lt a (Z.add (Z.add A1 16) (zlength inb)))), not (zib_libDPS.zbX L5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (Z.add A4 16) ist a)),
    let errv6 : bv 64 := Z_to_bv 64 (zt_errno (d_t d3)) in
    forall (u0 u1 u2 u11 u12 u13 u14 u15 u16 u17 u3 u4 u5 u6 : bv 64),
    forall (fc7 : bv 32),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (j1' j2' : list (bv 8)),
    forall (FRM7 : frm0 fc7),
    forall (RCR7 : and (Z.le (Z.opp (Z.pow 2 31)) (InfBack.ibr_rc res)) (Z.lt (InfBack.ibr_rc res) (Z.pow 2 31))),
    forall (HP7 : RMalloc_iface.RHEAP st4 LB5 m7),
    forall (ERR7 : rw_cells psegsS m7 RERRNO (cons (C4 errv6) nil)),
    forall (AUX7 : RMallocTree.rauxv_ok m7 (ac_ab F)),
    forall (MI7 : mem_inv psegsS m7),
    forall (ST7 : stk psegsS m7 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (PR67 : PSpPres.rpres LB5 (Z.sub (ac_sp F) S_DS_FRAME) (zib_libDPS.zbX L5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (Z.add A4 16) ist) m6 m7),
    forall (ZS7 : rw_cells psegsS m7 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (zib_libDPS.zstrm_back_cells j1' S j2')),
    forall (WIN7 : rw_cells psegsS m7 (Z.add A4 16) (cons (CB (Z.to_nat zib_libDPS.WIN_P) (to_bytes (arr_slice (InfBack.ibr_win res) 0 zib_libDPS.WIN_P))) nil)),
    forall (CTX7 : rw_cells psegsS m7 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (zib_libDPS.ibctx_cells (Z.add A1 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))),
    forall (OUT7 : zib_libDPS.ibout_rng (InfBack.ibr_outs res)),
    forall (WL7 : eq (arr_len (InfBack.ibr_win res)) zib_libDPS.WIN_P),
    forall (WG7 : forall j : Z, and (Z.le 0 (arr_get (InfBack.ibr_win res) j)) (Z.lt (arr_get (InfBack.ibr_win res) j) 256)),
    implM psegsS (bindD (ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) z1)) (fun '(pair _ rce) => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) (app (sdecZ wb) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (udecZ (zlength inb)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (app (sdecZ (if kf then 1 else 0)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (sdecZ (InfBack.ibr_rc res)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (app (sdecZ rce) nl))))))))))) (fun _ : unit => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) (app (udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) (app (udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))) (app (sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) (app (hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res))) nl))))))))) (fun _ : unit => ret (if Z.eqb (InfBack.ibr_rc res) Z_STREAM_END then DSL_OK else DSL_LIBERR)))) d5) st4 (arm_postS librep hp F 24 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_IB_RET_BACK) (Z_to_bv 64 (Z.sub (ac_sp F) S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (InfBack.ibr_rc res)) u11 u12 u13 u14 u15 u16 u17 (Z_to_bv 64 wb) (Z_to_bv 64 (flag_val (nx1 c) P)) (Z_to_bv 64 PDSL_STATICS) s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) FR4 (Z_to_bv 64 S_IB_RET_BACK) fc7 None m7 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_WIN_SET NOTE TW ZIB.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC FRM FCAP LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC AL AH PB PLOc FOK IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 FB m2 z14 VA2 PB2 MI2 MU02 WM02 SC2 ST2 EHV2 EAR2 PWS2 MC2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3 ist z1 st4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m5 i0 p0 n0 blk0 FRM4 n4 d4 EN4 AN4 NBI NBND EP0 EN0 LB5 HP5 CB5 SO5 AEF5 MI5 ST5 ERR5 AUX5 PR45 RCR EI0 WS4 WN4 SN4 S j1 j2 L5 GR4 ZS5 BR5 IHI V4 V5 T5 SVS L05 L15 L35 SAV5 SCI SCH SPC5 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE PC3a FE3a WB5 I0F L5I SZ0 ES0 IN0 R01 R02 R03 R04 R05 L3SUB LA03 q1 q2 q3 q4 B2' B3' k1 k2 k3 INW3 ELA3 SCS3 INI3 W32 W31 W33 W35 W34 I32 I31 I33 SC31 I35 I34 SC34 SP31 SP34 EB1 EB4 WCs WIN3 WINL4 WINB4 WSZ WIN4 WIN5 BYT4 BYT5 oc0 bytes res ERES d5 LJ1 WBR INR PREV DIN m6 MI6 MU56 WM56 CTX6 ZST6 SPC6 AP0 HP6 AUX6 ERR6 ST6L WIN6 V6 BYT6 BR6 UR4 URR UR5 UR6 PRE6 CTX6' ZST6' NZB NZIN errv6 u0 u1 u2 u11 u12 u13 u14 u15 u16 u17 u3 u4 u5 u6 fc7 m7 j1' j2' FRM7 RCR7 HP7 ERR7 AUX7 MI7 ST7 PR67 ZS7 WIN7 CTX7 OUT7 WL7 WG7.
    try clearbody P. try clearbody c1. try clearbody wb. try clearbody c2. try clearbody WCs. try clearbody oc0. try clearbody bytes.
    apply implM_prefix'.
    eapply (sw_back_ret _ (ac_sp F - S_DS_FRAME) m7 FR4 fc7); [bnd24 AL AH CE ALO AAB AB47| bnd24 AL AH CE ALO AAB AB47|].
    apply evt_done.
     
    assert (NZIMG : forall a, AddrPS.img_lo <= a < AddrPS.img_hi -> ~ zib_libDPS.zbX L5 (ac_sp F - S_DS_FRAME + 112) (ac_sp F - S_DS_FRAME + 64) (A4 + 16) ist a).
    { intros a Ha [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa.
        clear - Ha Xb IHI CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. unfold ATOP in *. lia.
      - unfold zib_libDPS.IBC_SIZE in Xa. clear - Ha Xa IHI CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. unfold ATOP in *. lia.
      - replace zib_libDPS.WIN_P with 32768 in Xa by reflexivity. clear - Ha Xa W35. lia.
      - rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. clear - Ha Rq R05. lia. }
    assert (AEF7 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m7 d5)
      by (exact (aef_cells_back24S d5 m5 m6 m7 (ac_sp F - S_DS_FRAME) _ _ _ AEF5 MU56 WM56 ltac:(assert (IH2 := IHI); bnd24 AL AH CE ALO AAB IH2) PR67 NZIMG)).
    assert (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist) by reflexivity.
    assert (LBR0 : lb_remove (blk_id blk0) (blk0 :: LBL3) = LBL3).
    { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_shrinkP.lb_remove_hitS. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_shrinkP.lb_remove_notinS.
      intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5. clear - ND5 Hin.
      subst LB5. rewrite map_app in ND5. cbn [map] in ND5. apply NoDup_remove_2 in ND5. apply ND5. apply in_or_app. right. exact Hin. }
     
    eapply implMD_bind.
    { eapply (zib_libDPS.zib_end _ ZIB) with (LB := ac_lb F ++ LA3) (LBL := blk0 :: LBL3) (lo := ac_lo F) (ab := ac_ab F) (errv := errv6)
        (S := S) (j1 := j1') (j2 := j2') (blk := blk0).
      - exact HP7.
      - exact CB5.
      - change (LibBlkMap.lbl_rel ((i0, (p0, n0)) :: d_blocks d3) (blk0 :: LBL3)); cbn [LibBlkMap.lbl_rel]; split; [exact EP0| split; [exact EN0| exact LBR3]].
      - exact AEF7.
      - exact ERR7.
      - exact AUX7.
      - exact MI7.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; exact ST7.
      - exact CE.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; unfold ZiStmtDP.ZI_STACK_P; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - exact AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; mod24 A16.
      - reflexivity.
      - reflexivity.
      - exact FRM7.
      - rewrite ESB; exact L5I.
      - exact ES0.
      - exact ZS7.
      - mod24 A16.
      - bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDP.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDP.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47. }
    cbv beta. intros [z8 rce] d8 st8 ms8 PO8. cbv beta iota in PO8. cbv beta iota.
    destruct PO8 as (v0 & v1 & v2 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v3 & v4 & v5 & v6 & fc8 & m8 & -> & FRM8 & RCE & ED8 & LBR8
                     & HP8 & CB8 & SO8 & AEF8 & MI8 & ST8 & ERR8 & AUX8 & ZS8 & PR78).
    rewrite ESB in ED8, LBR8. change (d_blocks d5) with ((i0, (p0, n0)) :: d_blocks d3) in ED8, LBR8.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove] in ED8, LBR8. rewrite <- EI0, N.eqb_refl in ED8, LBR8. subst d8 rce.
    rewrite LBR0 in HP8, PR78. rewrite unsigned_lit in ST8, PR78 by (bnd24 AL AH CE ALO AAB AB47).
    set (d8 := sd_blocks d5 (d_blocks d3)) in *.
    rewrite (ret_pc_even S_IB_RET_END) by (unfold S_IB_RET_END; vm_compute; first [split; congruence| reflexivity]).
    assert (SGL : AddrPS.img_lo <= AddrPS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
     
    assert (T8 : forall A cs, rw_cells psegsS m5 A cs -> ac_sp F - S_DS_FRAME <= A ->
                   (A + Z.of_nat (cells_size cs) <= ac_sp F - S_DS_FRAME + 64 \/ ac_sp F - S_DS_FRAME + 224 <= A) ->
                   rw_cells psegsS m8 A cs).
    { intros A cs H HA HZ.
      assert (H6 : rw_cells psegsS m6 A cs) by (eapply rw_cells_transport; [exact H| exact MU56| exact WM56| cbn; clear - HZ; lia]).
      assert (H7 : rw_cells psegsS m7 A cs).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| exact H6| left; exact HA|].
        intros a Ha [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
        - assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa. clear - Ha Xb HZ. lia.
        - unfold zib_libDPS.IBC_SIZE in Xa. clear - Ha Xa HZ. lia.
        - replace zib_libDPS.WIN_P with 32768 in Xa by reflexivity. clear - Ha Xa HA W34 CE ALO AL AH.
          unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. unfold ATOP in *. lia.
        - rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-.
          clear - Ha Rq HA R04 CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. unfold ATOP in *. lia. }
      eapply PSpPres.rpres_rw_cells; [exact PR78| exact H7| left; exact HA|].
      intros a Ha Xa. assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa. clear - Ha Xb HZ. lia. }
    assert (L08 := T8 _ _ L05 ltac:(apply Z.le_refl) ltac:(left; cbn [cells_size csize]; clear - F; lia)).
    assert (L38 := T8 _ _ L35 ltac:(clear - F; lia) ltac:(right; clear - F; lia)).
    assert (SAV8 := T8 _ _ SAV5 ltac:(unfold S_DS_SAVES_OFF; clear - F; lia) ltac:(right; unfold S_DS_SAVES_OFF; clear - F; lia)).
    assert (V8 : VAT psegsS m8 (ac_sp F + S_V_OFF) c3)
      by (unfold VAT; apply T8; [exact V5| unfold S_V_OFF, S_DS_FRAME in *; clear - F; lia| right; unfold S_V_OFF, S_DS_FRAME in *; clear - F; lia]).
    assert (CTX8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + 64) (zib_libDPS.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))).
    { eapply PSpPres.rpres_rw_cells; [exact PR78| exact CTX7| left; clear - F; lia|].
      intros a Ha Xa. assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa.
      unfold zib_libDPS.ibctx_cells in Ha. cbn [cells_size csize] in Ha. clear - Ha Xb. lia. }
    assert (WSZ8 : Z.of_nat (cells_size [CB (Z.to_nat zib_libDPS.WIN_P) (to_bytes (arr_slice (InfBack.ibr_win res) 0 zib_libDPS.WIN_P))]) = 32768)
      by (cbn [cells_size csize]; rewrite Nat.add_0_r; reflexivity).
    assert (WIN8 : rw_cells psegsS m8 (A4 + 16) [CB (Z.to_nat zib_libDPS.WIN_P) (to_bytes (arr_slice (InfBack.ibr_win res) 0 zib_libDPS.WIN_P))]).
    { eapply PSpPres.rpres_rw_cells; [exact PR78| exact WIN7| right; right; exists (q4, A4, 32784); split; [rewrite <- app_assoc; exact INW3|]|].
      - rewrite WSZ8. cbn [blk_addr blk_size fst snd]. clear - W31. lia.
      - intros a Ha Xa. rewrite WSZ8 in Ha. assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa.
        clear - Ha Xb W34 CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. unfold ATOP in *. lia. }
     
    assert (STK8 : stk psegsS m8 (ac_lo F) (ac_sp F)).
    { assert (KS0 : stk psegsS m8 (ac_sp F - S_DS_FRAME) ((ac_sp F - S_DS_FRAME) + 64))
        by (pose proof (stk_of_rw_cells _ _ _ _ L08) as KK; cbn [cells_size csize] in KK; exact KK).
      assert (KS1 : stk psegsS m8 ((ac_sp F - S_DS_FRAME) + 64) ((ac_sp F - S_DS_FRAME) + 112)).
      { pose proof (stk_of_rw_cells _ _ _ _ CTX8) as KK.
        assert (E : Z.of_nat (cells_size (zib_libDPS.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))) = 48)
          by (unfold zib_libDPS.ibctx_cells; cbn [cells_size csize]; reflexivity).
        rewrite E in KK. replace (ac_sp F - S_DS_FRAME + 64 + 48) with (ac_sp F - S_DS_FRAME + 112) in KK by (clear - F; lia). exact KK. }
      assert (KS2 : stk psegsS m8 ((ac_sp F - S_DS_FRAME) + 112) ((ac_sp F - S_DS_FRAME) + 224)).
      { pose proof (stk_of_rw_cells _ _ _ _ ZS8) as KK.
        assert (E : Z.of_nat (cells_size (zib_libDPS.zstrm_back_cells j1' 0 j2')) = 112) by (unfold zib_libDPS.zstrm_back_cells; cbn [cells_size csize]; reflexivity).
        rewrite E in KK. replace (ac_sp F - S_DS_FRAME + 112 + 112) with (ac_sp F - S_DS_FRAME + 224) in KK by (clear - F; lia). exact KK. }
      assert (KS3 : stk psegsS m8 ((ac_sp F - S_DS_FRAME) + 224) ((ac_sp F - S_DS_FRAME) + 232))
        by (pose proof (stk_of_rw_cells _ _ _ _ L38) as KK; cbn [cells_size csize] in KK; replace (ac_sp F - S_DS_FRAME + 224 + Z.of_nat (8 + 0)) with (ac_sp F - S_DS_FRAME + 232) in KK by (clear - F; lia); exact KK).
      assert (KS4 : stk psegsS m8 ((ac_sp F - S_DS_FRAME) + 232) (ac_sp F)).
      { pose proof (stk_of_rw_cells _ _ _ _ SAV8) as KK. rewrite SVS in KK. unfold S_DS_SAVES_OFF in KK.
        replace (ac_sp F - S_DS_FRAME + 232 + 104) with (ac_sp F) in KK by (unfold S_DS_FRAME; clear - F; lia). exact KK. }
      eapply stk_merge; [exact ST8| | bnd24 AL AH CE ALO AAB AB47].
      eapply stk_merge; [exact KS0| | unfold S_DS_FRAME in *; clear - F; lia].
      eapply stk_merge; [exact KS1| | unfold S_DS_FRAME in *; clear - F; lia].
      eapply stk_merge; [exact KS2| | unfold S_DS_FRAME in *; clear - F; lia].
      eapply stk_merge; [exact KS3| exact KS4| unfold S_DS_FRAME in *; clear - F; lia]. }
     
    set (XW := fun a => A4 + 16 <= a < A4 + 16 + 32768).
    assert (XDOMW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_supd.libdom LA3 LBL3 XW).
    { intros a Xa. right. exists (q4, A4, 32784). split; [rewrite ELA3; apply lib_arena_win24S| cbn [blk_addr blk_size fst snd]; subst XW; cbv beta in Xa; clear - Xa; lia]. }
    assert (PR34 : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m3 m4).
    { eapply (PSpPres.rpres_of_munch st (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (ac_lo F) _ _ m3 m4);
        [exact HP3| exact MU34| exact WM34| | exact CE| clear - AL CE IHI; lia].
      constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *;
                    clear - ALO Ha; lia| constructor]. }
    assert (PR45w : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m4 m5).
    { eapply PSpPres.rpres_weaken; [exact PR45| apply Z.le_refl| intros bk Hbk; rewrite <- app_assoc; exact Hbk|].
      intros a Xa. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa.
      destruct Xa as [Xa|Xa]; [left; left; left; unfold ZiStmtDP.ZSTRM_SIZE', S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *;
                               clear - ALO Xa; lia| right; exact Xa]. }
    assert (PR56w : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m5 m6).
    { eapply PSpPres.rpres_weaken; [| apply Z.le_refl| exact L3SUB| intros a Xa; exact Xa].
      eapply (PSpPres.rpres_of_munch st4 LB5 (ac_sp F - S_DS_FRAME) (ac_lo F) _ _ m5 m6); [exact HP5| exact MU56| exact WM56| | exact CE| clear - AL CE IHI; lia].
      constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - ALO Ha; lia|].
      constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - ALO Ha; lia| constructor]. }
    assert (PR67w : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m6 m7).
    { intros a Ha HC NX. apply PR67; [exact Ha| |].
      - destruct HC as [HC|[HC|(b0 & Hb0 & Hr0)]]; [left; exact HC| right; left; exact HC| right; right; exists b0; split; [apply L3SUB; exact Hb0| exact Hr0]].
      - intros [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
        + apply NX. left; left; left. assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa.
          clear - Xb ALO. unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia.
        + apply NX. left; left; left. unfold zib_libDPS.IBC_SIZE in Xa. clear - Xa ALO. unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia.
        + apply NX. left; right. replace zib_libDPS.WIN_P with 32768 in Xa by reflexivity. exact Xa.
        + rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-.
          destruct HC as [HC|[[HC1 HC2]|(b0 & Hb0 & Hr0)]].
          * clear - HC Rq R04 CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. unfold ATOP in *. lia.
          * clear - HC1 Rq R05 SGL. lia.
          * pose proof (AP0 b0 Hb0) as APb. clear - Hr0 Rq APb. lia. }
    assert (PR78w : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m7 m8).
    { eapply PSpPres.rpres_weaken; [exact PR78| apply Z.le_refl| intros b0 Hb0; rewrite app_assoc in Hb0; exact Hb0|].
      intros a Xa. left; left; left. assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa.
      clear - Xb ALO. unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia. }
    assert (PR38 : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m3 m8).
    { eapply PSpPres.rpres_trans; [exact PR34|]. eapply PSpPres.rpres_trans; [exact PR45w|].
      eapply PSpPres.rpres_trans; [exact PR56w|]. eapply PSpPres.rpres_trans; [exact PR67w| exact PR78w]. }
     
    assert (LR8 : librep m8 d8 (pws c3) LA3 LBL3).
    { eapply (LR_VM m8 (sd_t d3 (zt_set_win (d_t d3) (InfBack.ibr_win res))) d8); [| reflexivity| reflexivity| reflexivity| reflexivity].
      eapply (LR_WIN_SET st (ac_lb F) m3 m8 d3 (pws c3) LA3 LBL3 LA03 q4 A4 _ _ _ (InfBack.ibr_win res));
        [ exact LR3 | exact HP3 | exact ELA3 | eapply arena_chain_blocks_of; exact CH3 | | exact WIN8 | exact WL7 | exact WG7 ].
      intros a Ha NW. apply (lib_frame_XW24S F st LA3 LBL3 m3 m8 XW HP3 AOK PR38 a Ha).
      subst XW. cbv beta. change (Z.of_N SC_WIN) with 32768 in NW. exact NW. }
    assert (DI8 : dinv d8).
    { apply dinv_hookw24S; [exact DI3| eapply ids_ok_mono; [exact IDS3| clear - AN4; lia]| clear - AN4 E3N E2N RM2; unfold ZiStmtDP.ZI_TICKS, ARM_TICKS_MAX in *; lia]. }
    assert (MF38 : mf 1 d3 d8)
      by (apply mf_hookt24S; [clear - F; lia| clear - PC3a FE3a; lia| clear - AN4; unfold ZiStmtDP.ZI_TICKS in *; lia]).
     
    assert (MC8 : MemInvSc librep hp F d8 st8 m8 c3).
    { eapply (minvc_close_ibXW24 librep hp F d3 d8 st st8 m3 m8 XW c3 c3 LA3 LBL3 LBL3 LBL3 (ac_sp F - S_DS_FRAME)).
      - exact V3.
      - exact REL3.
      - exact WF3.
      - exact CH3.
      - exact SCR3.
      - exact HP3.
      - exact PAY3.
      - exact CFG3.
      - exact IB13.
      - exact IB23.
      - exact IB33.
      - exact UP3.
      - exact UR3.
      - exact SO3.
      - exact SYS3.
      - exact SB3.
      - exact AOK.
      - exact PR38.
      - exact XDOMW.
      - exact MI8.
      - exact STK8.
      - rewrite SO8; exact SO5.
      - rewrite app_assoc; exact HP8.
      - exact CB8.
      - exact AEF8.
      - exact ERR8.
      - exact AUX8.
      - exact LR8.
      - exact V8.
      - exact REL3.
      - exact (di_wf _ DI8).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - first [ exact (gz_keep24 d3 d8 (minvsc_gz24 _ _ _ _ _ _ _ MC3) eq_refl (mf_steps _ _ _ MF38))
              | split; [ exact (gz_keep24 d3 d8 (minvsc_gz24 _ _ _ _ _ _ _ MC3) eq_refl (mf_steps _ _ _ MF38))
                       | pose proof MC3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G3R); exact (proj2 G3R) ] ]. }
     
    assert (PRA8 : presS F (winArmS F) m m8).
    { eapply presS_trans24.
      - eapply (PA_hnO.presS_storeO F st (LA ++ LBL) m m2 (winArmS F) (ac_sp F + S_V_OFF) (ac_sp F + S_V_OFF + 648));
          [exact HP| exact AOK| unfold S_V_OFF, S_DS_FRAME in *; clear - F; lia| | exact WM02| intros a Ha; left; exact Ha].
        eapply munch_weaken; [| exact MU02]. intros x [Hx _]. cbn [outside fst snd].
        split; [clear - Hx; unfold S_V_OFF, S_DS_FRAME in *; lia| split; [clear - Hx; unfold S_V_OFF, S_DS_FRAME in *; lia| exact I]].
      - eapply presS_trans24; [eapply presS_weaken24; [intros a W; left; exact W| exact PR23]|].
        exact (A_closeXP.presS_supdX F st LA3 LBL3 LBL3 XW m3 m8 HP3 AOK PR38 XDOMW). }
    pose proof (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ MF1 MF2 ltac:(clear - F; lia) ltac:(clear - F; lia)) MF23 ltac:(clear - F; lia) ltac:(clear - F; lia)) MF38 ltac:(clear - F; lia) ltac:(clear - F; lia)) as MF08.
    pose proof (mf_pc _ _ _ MF38) as PC8a. pose proof (mf_fe _ _ _ MF38) as FE8a.
    assert (PC8 : d_pc d8 <= d_fe d8) by (clear - PC8a FE8a; lia).
    assert (OB8 : d_out_bytes d8 + 478 < 2 ^ 63)
      by (unfold d8, d5, d4; cbn [d_out_bytes sd_alloc_n sd_blocks sd_t]; rewrite E3OB, E2OB; clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
    pose proof OUT7 as (O1 & O2 & O3 & O4).
     
    rewrite PRE6.
    match goal with |- context [znote _ _ ?l] => change l with (ib_wb_line wb (zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) end.
    match goal with |- context [znote _ _ ?l] =>
      lazymatch l with ib_wb_line _ _ _ _ _ => fail | _ =>
        change l with (ib_outn_line (ZArmsGen.ibo_total (InfBack.ibr_outs res)) (ZArmsGen.ibo_calls (InfBack.ibr_outs res))
                                    (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (ZArmsGen.ibo_h (InfBack.ibr_outs res))) end end.
    eapply (inf_back_tailS librep hp LR_FRAME LR_VM NOTE TW F d d8 st8 m m8 c3 sv lb0 lb3 (zib_libDPS.zstrm_back_cells j1' 0 j2') (0 + 0 + 0 + 1)).
    - exact AOK.
    - exact MC8.
    - exact MI8.
    - exact SAV8.
    - exact LSV.
    - exact L08.
    - exact CTX8.
    - exact ZS8.
    - unfold zib_libDPS.zstrm_back_cells; cbn [cells_size csize]; reflexivity.
    - exact L38.
    - exact WBR.
    - clear - INR; lia.
    - destruct kf; [right| left]; reflexivity.
    - exact RCR7.
    - split; [apply Z.leb_le| apply Z.ltb_lt]; vm_compute; reflexivity.
    - match type of O1 with _ <= _ <= ?M => assert (BM : M < 2 ^ 64) by (apply Z.ltb_lt; vm_compute; reflexivity) end. clear - O1 BM. lia.
    - clear - O2. lia.
    - clear - O3. lia.
    - exact O4.
    - exact MF08.
    - apply Z.leb_le; vm_compute; reflexivity.
    - apply Z.leb_le; vm_compute; reflexivity.
    - exact PC8.
    - exact OB8.
    - exact PRA8.
    - exact FRM8.
  Qed.

   
  Lemma ib_after_init24S :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (MI : MemInvSc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : eq (d_nbits d) 0),
    forall (LSV : eq (length sv) 13%nat),
    forall (SAV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) S_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsS m (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 232 loc) nil)),
    forall (EGP : eq gp (Z_to_bv 64 (ac_gp F))),
    forall (ETP : eq tp (Z_to_bv 64 RATP)),
    forall (FRM : frm0 fc),
    forall (FCAP : forall _ : N.le 28 24, Z.le (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX),
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegsS m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RMalloc_iface.RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (C6B : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR : librep m d (pws c) LA LBL),
    forall (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : StdioFiles.stdout_file m (ps_so st)),
    forall (P : list (bv 8)),
    forall (PAY : bytes_at psegsS m (ac_pay F) P),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsS m RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d)))) nil)),
    forall (UP : RDriver_iface.stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (d_t d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : RMallocTree.rauxv_ok m (ac_ab F)),
    forall (lb0 lb1 lb2 lb3 : list (bv 8)),
    forall (L0 : rw_cells psegsS m (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 64 lb0) nil)),
    forall (L1 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (cons (CB 48 lb1) nil)),
    forall (L2 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (cons (CB 112 lb2) nil)),
    forall (L3 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) (cons (CB 8 lb3) nil)),
    forall (RM1 : Z.le (d_pc d) (d_fe d)),
    forall (RM2 : Z.lt (Z.add (d_alloc_n d) ARM_TICKS_MAX) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (b : Z),
    forall (d1 : dstate bptr zt zobj),
    forall (EU1 : eq (u8D d) (pair b d1)),
    forall (UB1 : eq b (u8_val c P)),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeep d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (BR : and (Z.le 0 b) (Z.lt b 256)),
    forall (K1P : eq (d_prog d1) (d_prog d)),
    forall (PC1 : Z.le (d_pc d1) (d_fe d1)),
    forall (kf : bool),
    forall (d2 : dstate bptr zt zobj),
    forall (EFL : eq (flagD d1) (pair kf d2)),
    forall (KFV : eq (Z.b2z kf) (flag_val c1 P)),
    forall (c2 : vmc),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (K2 : dkeep d1 d2),
    forall (MF2 : mf 0 d1 d2),
    forall (DI2 : dinv d2),
    forall (K02 : dkeep d d2),
    forall (E2P : eq (d_prog d2) (d_prog d)),
    forall (E2C : eq (d_cfg d2) (d_cfg d)),
    forall (E2F : eq (d_fe d2) (d_fe d)),
    forall (E2H : eq (d_h d2) (d_h d)),
    forall (E2T : eq (d_t d2) (d_t d)),
    forall (E2A : eq (d_arena d2) (d_arena d)),
    forall (E2B : eq (d_blocks d2) (d_blocks d)),
    forall (E2S : eq (d_sched32 d2) (d_sched32 d)),
    forall (E2N : eq (d_alloc_n d2) (d_alloc_n d)),
    forall (E2OB : eq (d_out_bytes d2) (d_out_bytes d)),
    forall (E2OW : eq (d_out_written d2) (d_out_written d)),
    forall (E2DG : eq (d_digest d2) (d_digest d)),
    forall (E2TE : eq (d_terse d2) (d_terse d)),
    forall (ZIO : eq (zt_in_ok (d_t d)) true),
    forall (ZOO : eq (zt_out_ok (d_t d)) true),
    forall (ZDO : eq (zt_dict_ok (d_t d)) true),
    forall (ZWO : eq (zt_win_ok (d_t d)) true),
    forall (LA0 : list block),
    forall (p1 p2 p3 p4 : bptr),
    forall (A1 A2 A3 A4 : Z),
    forall (jj1 jj2 jj3 : list (bv 8)),
    forall (ELA : eq LA (app LA0 (cons (pair (pair p4 A4) 32784) (cons (pair (pair p3 A3) 32784) (cons (pair (pair p2 A2) 16400) (cons (pair (pair p1 A1) 8208) nil)))))),
    forall (SPC : rw_cells psegsS m AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (J1 : rw_cells psegsS m (Z.add A1 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) jj1) nil)),
    forall (J2 : rw_cells psegsS m (Z.add A2 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) jj2) nil)),
    forall (J3 : rw_cells psegsS m (Z.add A3 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) jj3) nil)),
    forall (wb : Z),
    forall (WBR0 : and (Z.le 8 wb) (Z.le wb 15)),
    forall (EWB : eq (Z.add (Z.land (u8_val c P) 7) 8) wb),
    forall (WFC : vmc_wf c),
    forall (PRE : u8_pre (Z.add (ac_sp F) S_V_OFF) c (to_bytes (d_prog d))),
    forall (PPOS : Z.lt 0 (ac_pay F)),
    forall (PTOP : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) ATOP),
    forall (E1 : eq (mv_prog c) (ac_pay F)),
    forall (E2 : eq (mv_prog_len c) (zlength (d_prog d))),
    forall (E3 : eq (mv_pc c) (d_pc d)),
    forall (E4 : eq (mv_op_off c) (d_op_off d)),
    forall (E5 : eq (mv_frame_end c) (d_fe d)),
    forall (Erest : and (eq (mv_cfg c) (ac_cfg F)) (and (eq (mv_cfg_len c) (zlength (d_cfg d))) (and (eq (mv_repeats c) (d_repeats d)) (and (eq (mv_terse c) (zb (d_terse d))) (and (eq (mv_step_max c) (d_step_max d)) (and (eq (mv_budget c) (d_budget d)) (and (eq (mv_steps c) (d_steps d)) (and (eq (mv_n_ok c) (d_n_ok d)) (and (eq (mv_n_liberr c) (d_n_liberr d)) (and (eq (mv_n_skip c) (d_n_skip d)) (and (eq (mv_saw_liberr c) (zb (d_saw_liberr d))) (and (eq (mv_last_rc c) (d_last_rc d)) (and (eq (mv_n_chk c) (d_n_chk d)) (and (eq (mv_n_fail c) (d_n_fail d)) (and (eq (mv_failed c) (zb (d_failed d))) (and (eq (mv_alloc_base c) (d_alloc_base d)) (and (eq (mv_out_bytes c) (d_out_bytes d)) (and (eq (mv_out_written c) (d_out_written d)) (and (eq (mv_digest c) (d_digest d)) (and (eq (mv_rng c) (d_rng d)) (and (eq (mv_live c) (d_live d)) (and (hs_rel hp (d_h d) (mv_h c)) (and (eq (mv_bits c) (d_bits d)) (eq (mv_nbits c) (d_nbits d))))))))))))))))))))))))),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (CE : Z.le ATOP (ac_lo F)),
    forall (ALO : Z.le (Z.add (ac_lo F) ARM_STACK_S) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : eq (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (PB : u8ro psegsS m (mv_prog c) P),
    forall (PLOc : Z.le (Z.add (mv_prog c) (mv_prog_len c)) (Z.add (ac_sp F) S_V_OFF)),
    forall (FOK : flag_ok (nx1 c)),
    forall (IN1 : In (pair (pair p1 A1) 8208) (app (ac_lb F) (app LA LBL))),
    forall (IN4 : In (pair (pair p4 A4) 32784) (app (ac_lb F) (app LA LBL))),
    forall (B11 : Z.lt 0 A1),
    forall (B12 : eq (Z.modulo A1 16) 0),
    forall (B13 : Z.le 0 8208),
    forall (B14 : Z.le (Z.add A1 8208) ATOP),
    forall (B15 : or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)),
    forall (B41 : Z.lt 0 A4),
    forall (B42 : eq (Z.modulo A4 16) 0),
    forall (B43 : Z.le 0 32784),
    forall (B44 : Z.le (Z.add A4 32784) ATOP),
    forall (B45 : or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4)),
    forall (FB : and (Z.le 140735332483072 ATOP) (and (Z.le ATOP 140737479966720) (and (Z.le ATOP (ac_lo F)) (and (Z.le (Z.add (ac_lo F) ARM_STACK_S) (Z.sub (ac_sp F) S_DS_FRAME)) (and (Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)) (and (Z.le (ac_ab F) (Z.pow 2 47)) (and (Z.lt 0 A1) (and (eq (Z.modulo A1 16) 0) (and (Z.le 0 8208) (and (Z.le (Z.add A1 8208) ATOP) (and (or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)) (and (Z.lt 0 A4) (and (eq (Z.modulo A4 16) 0) (and (Z.le 0 32784) (and (Z.le (Z.add A4 32784) ATOP) (or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4))))))))))))))))),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (z14 : bv 64),
    forall (VA2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) (flag_vmc (nx1 c) P)),
    forall (PB2 : u8ro psegsS m2 (mv_prog c) P),
    forall (MI2 : mem_inv psegsS m2),
    forall (MU02 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) nil)) m m2),
    forall (WM02 : wmono psegsS m m2),
    forall (SC2 : rw_cells psegsS m2 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (EHV2 : eq (mv_h c2) (mv_h c)),
    forall (EAR2 : eq (mv_arena c2) (mv_arena c)),
    forall (PWS2 : eq (pws c2) (pws c)),
    forall (MC2 : MemInvSc librep hp F d2 st m2 c2),
    forall (SP21 : rw_cells psegsS m2 (Z.add (Z.add PDSL_STATICS 8) (Z.mul 8 (Z.of_nat 0))) (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (SP24 : rw_cells psegsS m2 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : bv 64),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (c3 : vmc),
    forall (MC3 : MemInvSc librep hp F d3 st m3 c3),
    forall (EH3 : eq (mv_h c3) (mv_h c2)),
    forall (EA3 : eq (mv_arena c3) (mv_arena c2)),
    forall (K23 : dkeep d2 d3),
    forall (MF23 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (INL : Z.le (zlength inb) 8192),
    forall (INB3 : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) inb),
    forall (BYT3 : bytes_at psegsS m3 (Z.add A1 16) (to_bytes inb)),
    forall (MU23 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 168) (Z.add (Z.add (ac_sp F) S_V_OFF) 176)) (cons (pair (Z.add A1 16) (Z.add (Z.add A1 16) (Z.of_N (stage_consts_S.scr_cap 0)))) (cons (pair (Z.sub (Z.sub (ac_sp F) S_DS_FRAME) stage_consts_S.STAGE_DEPTHP) (Z.sub (ac_sp F) S_DS_FRAME)) nil)))) m2 m3),
    forall (WM23 : wmono psegsS m2 m3),
    forall (PR23 : presS F (winVS F) m2 m3),
    forall (LA3 LBL3 : list block),
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (CH3 : arena_chain psegsS m3 (mv_arena c3) (d_arena d3) LA3),
    forall (SCR3 : scratch_ok m3 d3 LA3),
    forall (HP3 : RMalloc_iface.RHEAP st (app (ac_lb F) (app LA3 LBL3)) m3),
    forall (C6B3 : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 d3),
    forall (SO3 : StdioFiles.stdout_file m3 (ps_so st)),
    forall (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (d_prog d3))),
    forall (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (d_cfg d3))),
    forall (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB23 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d3))) (ac_pay F)),
    forall (IB33 : Z.le (Z.add (ac_pay F) (zlength (d_prog d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR3 : rw_cells psegsS m3 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (UP3 : RDriver_iface.stdout_ptr_cells m3),
    forall (UR3 : prelro_cells0 m3),
    forall (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (d_t d3))),
    forall (SB3 : sbufs_cellsS m3),
    forall (MEMI3 : mem_inv psegsS m3),
    forall (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)),
    forall (AUX3 : RMallocTree.rauxv_ok m3 (ac_ab F)),
    forall (FAR3 : rw_cells psegsS m3 S_IB_FA_READY (cons (CB 1 (cons (Z_to_bv 8 1) nil)) nil)),
    forall (L23 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (cons (CB 112 lb2) nil)),
    forall (SC3 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : bv 64),
    forall (MI4 : mem_inv psegsS m4),
    forall (MU34 : munch (cons (pair (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224)) nil) m3 m4),
    forall (WM34 : wmono psegsS m3 m4),
    forall (ZF4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) ib_fresh_cells),
    forall (FA4 : rw_cells psegsS m4 S_IB_FA_READY (cons (CB 1 (cons (Z_to_bv 8 1) nil)) nil)),
    forall (SPC4 : rw_cells psegsS m4 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (HP4 : RMalloc_iface.RHEAP st (app (app (ac_lb F) LA3) LBL3) m4),
    forall (AUX4 : RMallocTree.rauxv_ok m4 (ac_ab F)),
    forall (ERR4 : rw_cells psegsS m4 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (AEF4 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 d3),
    forall (ST4L : stk psegsS m4 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (LBR3 : LibBlkMap.lbl_rel (d_blocks d3) LBL3),
    forall (SCH3 : and (Z.le 0 (d_sched32 d3)) (Z.lt (d_sched32 d3) (Z.pow 2 32))),
    forall (AN3 : and (Z.le 0 (d_alloc_n d3)) (Z.lt (d_alloc_n d3) (Z.pow 2 31))),
    forall (CF3 : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (d_cfg d3)),
    forall (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3)),
    forall (ist : inflate_state),
    forall (z1 : zstrm),
    forall (st4 : PState),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : bv 64),
    forall (FR4 : bvmap 5 (bv 64)),
    forall (fc4 : bv 32),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (i0 : N),
    forall (p0 : bptr),
    forall (n0 : Z),
    forall (blk0 : block),
    forall (FRM4 : frm0 fc4),
    forall (n4 : Z),
    let d4 : dstate bptr zt zobj := sd_alloc_n (sd_blocks d3 (cons (pair i0 (pair p0 n0)) (d_blocks d3))) n4 in
    forall (EN4 : eq n4 (d_alloc_n d4)),
    forall (AN4 : and (Z.le (d_alloc_n d3) n4) (Z.le n4 (Z.add (d_alloc_n d3) ZiStmtDP.ZI_TICKS))),
    forall (NBI : forall (b : N) (_ : In b (cons (fst (pair i0 (pair p0 n0))) nil)), and (Z.le (d_alloc_n d3) (Z.of_N b)) (Z.lt (Z.of_N b) n4)),
    forall (NBND : List.NoDup (cons (fst (pair i0 (pair p0 n0))) nil)),
    forall (EP0 : eq (blk_id blk0) p0),
    forall (EN0 : eq (blk_size blk0) n0),
    let LB5 : list block := app (app (ac_lb F) LA3) (cons blk0 LBL3) in
    forall (HP5 : RMalloc_iface.RHEAP st4 LB5 m5),
    forall (CB5 : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st4))) Malloc.BrkUntried)),
    forall (SO5 : eq (ps_so st4) (ps_so st)),
    forall (AEF5 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 d4),
    forall (MI5 : mem_inv psegsS m5),
    forall (ST5 : stk psegsS m5 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (ERR5 : rw_cells psegsS m5 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (AUX5 : RMallocTree.rauxv_ok m5 (ac_ab F)),
    forall (PR45 : PSpPres.rpres (app (app (ac_lb F) LA3) LBL3) (Z.sub (ac_sp F) S_DS_FRAME) (zib_libDPS.zbiX (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112)) m4 m5),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) Z_OK) (Z.lt Z_OK (Z.pow 2 31))),
    forall (EI0 : eq i0 (is_self_blk ist)),
    forall (WS4 : and (Z.lt 0 (is_wsize ist)) (Z.le (is_wsize ist) zib_libDPS.WIN_P)),
    forall (WN4 : eq (is_wnext ist) 0),
    forall (SN4 : eq (is_sane ist) 1),
    forall (S : Z),
    forall (j1 j2 : list (bv 8)),
    let L5 : forall _ : N, option block := LibBlkMap.bmap (cons (pair i0 (pair p0 n0)) (d_blocks d3)) (cons blk0 LBL3) in
    forall (GR4 : ZRepP.grant_at L5 (is_self_blk ist) S zib_libDPS.ISTATE_SIZE),
    forall (ZS5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (zib_libDPS.zstrm_back_cells j1 S j2)),
    forall (BR5 : zib_libDPS.brep_infP m5 L5 S (Z.add A4 16) ist),
    forall (IHI : Z.lt 1667072 (Z.pow 2 40)),
    forall (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (V5 : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (T5 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m A cs) (_ : Z.le (Z.sub (ac_sp F) S_DS_FRAME) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)) (_ : or (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112)) (Z.le (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) A)), rw_cells psegsS m5 A cs),
    forall (SVS : eq (Z.of_nat (cells_size (map C8 sv))) 104),
    forall (L05 : rw_cells psegsS m5 (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 64 lb0) nil)),
    forall (L15 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (cons (CB 48 lb1) nil)),
    forall (L35 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) (cons (CB 8 lb3) nil)),
    forall (SAV5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) S_DS_SAVES_OFF) (map C8 sv)),
    forall (SCI : and (Z.le AddrPS.seg2_lo AddrPS.d_sc_in) (and (Z.le (Z.add AddrPS.d_sc_in 32) 1667072) (and (or (Z.le (Z.add AddrPS.d_sc_in 32) RLIBC) (Z.le (Z.add RCTX 928) AddrPS.d_sc_in)) (and (or (Z.le (Z.add AddrPS.d_sc_in 32) RERRNO) (Z.le (Z.add RERRNO 4) AddrPS.d_sc_in)) (and (or (Z.le (Z.add AddrPS.d_sc_in 32) RSSP_GUARD) (Z.le (Z.add RSSP_GUARD 8) AddrPS.d_sc_in)) (or (Z.le (Z.add AddrPS.d_sc_in 32) RGOT_SSP) (Z.le (Z.add RGOT_SSP 8) AddrPS.d_sc_in))))))),
    forall (SCH : and (or (Z.le (Z.add PAEF_BLOCK 12) AddrPS.d_sc_in) (Z.le (Z.add AddrPS.d_sc_in 32) (Z.add PAEF_BLOCK 8))) (or (Z.le (Z.add AddrPS.d_fa_n 4) AddrPS.d_sc_in) (Z.le (Z.add AddrPS.d_sc_in 32) AddrPS.d_fa_n))),
    forall (SPC5 : rw_cells psegsS m5 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (E3P : eq (d_prog d3) (d_prog d2)),
    forall (E3C : eq (d_cfg d3) (d_cfg d2)),
    forall (E3F : eq (d_fe d3) (d_fe d2)),
    forall (E3H : eq (d_h d3) (d_h d2)),
    forall (E3T : eq (d_t d3) (d_t d2)),
    forall (E3A : eq (d_arena d3) (d_arena d2)),
    forall (E3B : eq (d_blocks d3) (d_blocks d2)),
    forall (E3S : eq (d_sched32 d3) (d_sched32 d2)),
    forall (E3N : eq (d_alloc_n d3) (d_alloc_n d2)),
    forall (E3OB : eq (d_out_bytes d3) (d_out_bytes d2)),
    forall (E3OW : eq (d_out_written d3) (d_out_written d2)),
    forall (E3DG : eq (d_digest d3) (d_digest d2)),
    forall (E3TE : eq (d_terse d3) (d_terse d2)),
    forall (PC3a : and (Z.le (d_pc d2) (d_pc d3)) (Z.le (d_pc d3) (d_fe d2))),
    forall (FE3a : eq (d_fe d3) (d_fe d2)),
    forall (WB5 : eq (is_window_blk ist) None),
    forall (I0F : and (Z.le (d_alloc_n d3) (Z.of_N i0)) (Z.lt (Z.of_N i0) n4)),
    forall (L5I : eq (L5 (is_self_blk ist)) (Some blk0)),
    forall (SZ0 : Z.le (Z.add S zib_libDPS.ISTATE_SIZE) (Z.add (blk_addr blk0) (blk_size blk0))),
    forall (ES0 : eq S (Z.add (blk_addr blk0) ZRepP.HOOK_HDR)),
    forall (IN0 : In blk0 LB5),
    forall (R01 : Z.lt 0 (blk_addr blk0)),
    forall (R02 : eq (Z.modulo (blk_addr blk0) 16) 0),
    forall (R03 : Z.le 0 (blk_size blk0)),
    forall (R04 : Z.le (Z.add (blk_addr blk0) (blk_size blk0)) ATOP),
    forall (R05 : or (Z.le (Z.add (blk_addr blk0) (blk_size blk0)) 65536) (Z.le 1667072 (blk_addr blk0))),
    forall (L3SUB : forall (b : block) (_ : In b (app (ac_lb F) (app LA3 LBL3))), In b LB5),
    forall (LA03 : list block),
    forall (q1 q2 q3 q4 : bptr),
    forall (B2' B3' : Z),
    forall (k1 k2 k3 : list (bv 8)),
    forall (INW3 : In (pair (pair q4 A4) 32784) (app (ac_lb F) (app LA3 LBL3))),
    forall (ELA3 : eq LA3 (app LA03 (cons (pair (pair q4 A4) 32784) (cons (pair (pair q3 B3') 32784) (cons (pair (pair q2 B2') 16400) (cons (pair (pair q1 A1) 8208) nil)))))),
    forall (SCS3 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add B2' 16))) (cons (C8 (Z_to_bv 64 (Z.add B3' 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (INI3 : In (pair (pair q1 A1) 8208) (app (ac_lb F) (app LA3 LBL3))),
    forall (W32 : eq (Z.modulo A4 16) 0),
    forall (W31 : Z.lt 0 A4),
    forall (W33 : Z.le 0 32784),
    forall (W35 : or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4)),
    forall (W34 : Z.le (Z.add A4 32784) ATOP),
    forall (I32 : eq (Z.modulo A1 16) 0),
    forall (I31 : Z.lt 0 A1),
    forall (I33 : Z.le 0 8208),
    forall (SC31 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (I35 : or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)),
    forall (I34 : Z.le (Z.add A1 8208) ATOP),
    forall (SC34 : rw_cells psegsS m3 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (SP31 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (SP34 : rw_cells psegsS m3 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (EB1 : eq (Z.add A1 16) (Z.add A1 16)),
    forall (EB4 : eq (Z.add A4 16) (Z.add A4 16)),
    let WCs : list cell := cons (CB (Z.to_nat zib_libDPS.WIN_P) (to_bytes (arr_slice (zt_win (d_t d3)) 0 zib_libDPS.WIN_P))) nil in
    forall (WIN3 : rw_cells psegsS m3 (Z.add A4 16) WCs),
    forall (WINL4 : eq (arr_len (zt_win (d_t d3))) (Z.of_N SC_WIN)),
    forall (WINB4 : forall j : Z, and (Z.le 0 (arr_get (zt_win (d_t d3)) j)) (Z.lt (arr_get (zt_win (d_t d3)) j) 256)),
    forall (WSZ : eq (Z.of_nat (cells_size WCs)) 32768),
    forall (WIN4 : rw_cells psegsS m4 (Z.add A4 16) WCs),
    forall (WIN5 : rw_cells psegsS m5 (Z.add A4 16) WCs),
    forall (BYT4 : bytes_at psegsS m4 (Z.add A1 16) (to_bytes inb)),
    forall (BYT5 : bytes_at psegsS m5 (Z.add A1 16) (to_bytes inb)),
    let oc0 : ZArmsGen.ib_outst := {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} in
    let bytes : list Z := if kf then inb else nil in
    let res : InfBack.ib_result := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (pair kf inb) oc0 (zib_libDPS.ib_in_n bytes (pair kf inb)) in
    forall (ERES : eq (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) false inb (pair true inb) oc0 (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) true nil (pair false inb) oc0 (zlength inb)) res),
    let d5 : dstate bptr zt zobj := sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res)) in
    implM psegsS (bindD (ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) z1)) (fun '(pair _ rce) => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) (app (sdecZ wb) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (udecZ (zlength inb)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (app (sdecZ (if kf then 1 else 0)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (sdecZ (InfBack.ibr_rc res)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (app (sdecZ rce) nl))))))))))) (fun _ : unit => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) (app (udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) (app (udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))) (app (sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) (app (hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res))) nl))))))))) (fun _ : unit => ret (if Z.eqb (InfBack.ibr_rc res) Z_STREAM_END then DSL_OK else DSL_LIBERR)))) d5) st4 (arm_postS librep hp F 24 d m sv gp tp) (MS (mkR (Z_to_bv 64 S_IB_RET_INIT) (Z_to_bv 64 (Z.sub (ac_sp F) S_DS_FRAME)) gp tp t0' t1' t2' (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) (Z_to_bv 64 (flag_val (nx1 c) P)) (Z_to_bv 64 PDSL_STATICS) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR4 (ret_pc (Z_to_bv 64 S_IB_RET_INIT)) fc4 None m5 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_WIN_SET NOTE TW ZIB.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC EGP ETP FRM FCAP LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC AL AH PB PLOc FOK IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 FB m2 z14 VA2 PB2 MI2 MU02 WM02 SC2 ST2 EHV2 EAR2 PWS2 MC2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3 ist z1 st4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m5 i0 p0 n0 blk0 FRM4 n4 d4 EN4 AN4 NBI NBND EP0 EN0 LB5 HP5 CB5 SO5 AEF5 MI5 ST5 ERR5 AUX5 PR45 RCR EI0 WS4 WN4 SN4 S j1 j2 L5 GR4 ZS5 BR5 IHI V4 V5 T5 SVS L05 L15 L35 SAV5 SCI SCH SPC5 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE PC3a FE3a WB5 I0F L5I SZ0 ES0 IN0 R01 R02 R03 R04 R05 L3SUB LA03 q1 q2 q3 q4 B2' B3' k1 k2 k3 INW3 ELA3 SCS3 INI3 W32 W31 W33 W35 W34 I32 I31 I33 SC31 I35 I34 SC34 SP31 SP34 EB1 EB4 WCs WIN3 WINL4 WINB4 WSZ WIN4 WIN5 BYT4 BYT5 oc0 bytes res ERES d5.
    try clearbody P. try clearbody wb. try clearbody c2.
    assert (LJ1 : length j1 = 56%nat).
    { pose proof ZS5 as [[WFc _] _]. unfold zib_libDPS.zstrm_back_cells in WFc. cbn [cells_wf cell_wf] in WFc. destruct WFc as [X _]. exact X. }
    pose proof WBR0 as WBR.
    assert (INR : 0 <= zlength inb < 2 ^ 32) by (clear - INL; unfold zlength in *; lia).
    assert (PREV : flag_val (nx1 c) P = 0 \/ flag_val (nx1 c) P = 1) by (first [rewrite <- KFV | change (nx1 c) with c1; rewrite <- KFV]; destruct kf; cbn; auto).
    assert (DIN : 0 <= A1 + 16 < 2 ^ 64) by (clear - B11 B12 B13 B14 B15 AH; lia).
    rewrite (ret_pc_even S_IB_RET_INIT) by (unfold S_IB_RET_INIT; vm_compute; first [split; congruence| reflexivity]).
    subst gp tp.
    apply implM_prefix'.
    eapply (sw_init_ret _ (ac_sp F - S_DS_FRAME) wb (zlength inb) (flag_val (nx1 c) P) 0 (A1 + 16) (A4 + 16) S _ _ lb1 j1 j2 m5 FR4 fc4);
      [ unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia | unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia | exact INR | exact PREV | clear - F; lia | clear - WBR; lia | exact DIN | exact LJ1 | exact MI5 | exact SPC5
      | intros E; exfalso; exact (E eq_refl) | intros _; exact L15 | intros _; exact ZS5 | ].
    intros _ m6 MI6 MU56 WM56 CTX6 ZST6 SPC6.
     
    assert (AP0 : forall b, In b (ac_lb F ++ LA3 ++ LBL3) -> blk_addr b + blk_size b <= blk_addr blk0 \/ blk_addr blk0 + blk_size blk0 <= blk_addr b).
    { intros b0 Hb0. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5.
      apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP5 (L3SUB b0 Hb0) IN0).
      intros E. subst LB5. rewrite map_app in ND5. cbn [map] in ND5. apply NoDup_remove_2 in ND5.
      apply ND5. rewrite <- E, <- map_app. apply in_map. rewrite <- app_assoc. exact Hb0. }
    assert (HP6 : RMalloc_iface.RHEAP st4 LB5 m6).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP5| exact MU56| exact WM56|].
      constructor; [left; cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor; [left; cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]]. }
    assert (AUX6 : RMallocTree.rauxv_ok m6 (ac_ab F)).
    { eapply RMallocTree.rauxv_ok_frame; [exact AUX5| exact MU56| exact WM56|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor; [cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]]. }
    assert (ERR6 := ltac:(eapply rw_cells_transport; [exact ERR5| exact MU56| exact WM56| unfold RERRNO; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]) : rw_cells psegsS m6 RERRNO _).
    assert (ST6L : stk psegsS m6 (ac_lo F) (ac_sp F - S_DS_FRAME))
      by (eapply stk_transport_disjoint; [exact ST5| exact MU56| exact WM56| cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]).
    assert (WIN6 : rw_cells psegsS m6 (A4 + 16) WCs)
      by (eapply rw_cells_transport; [exact WIN5| exact MU56| exact WM56| rewrite WSZ; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO W31 W34; lia]).
    assert (V6 : VAT psegsS m6 (ac_sp F + S_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V5| exact MU56| exact WM56| rewrite vcells_size; unfold VSIZE; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]. }
    assert (BYT6 : bytes_at psegsS m6 (A1 + 16) (to_bytes inb))
      by (eapply bytes_at_transport; [exact BYT5| exact MU56| rewrite to_bytes_length; unfold zlength in *; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO I31 I34 INL; lia]).
    assert (BR6 : zib_libDPS.brep_infP m6 L5 S (A4 + 16) ist).
    { apply (proj1 (zib_libDPS.zib_laws _ ZIB) m5 m6 L5 S (A4 + 16) ist BR5).
      intros a (bq & blkq & Hbq & Hlq & Rq). rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]].
      rewrite L5I in Hlq. injection Hlq as <-.
      apply (munch_pt24S _ _ _ _ MU56); [clear - Rq R01 R04 AH; lia| cbn [outside fst snd];
        unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; split; [clear - Rq R04 CE ALO AL AH; lia| split; [clear - Rq R04 CE ALO AL AH; lia| exact I]]]. }
     
    assert (UR4 : prelro_cells0 m4).
    { eapply (PA_fr_lib.prelro_cells0_frame m3 m4 _ (ac_lo F) (ac_sp F)); [exact UR3| exact MU34| | ].
      - unfold wbelow. repeat (apply Forall_cons; [cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO; lia|]). apply Forall_nil.
      - assert (IH2 := IHI). unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO IH2; lia. }
    assert (URR : AddrPS.seg2_lo <= RDriver_iface.PRELRO_LO /\ RDriver_iface.PRELRO_HI <= AddrPS.img_hi /\ (RDriver_iface.PRELRO_HI <= RLIBC \/ RCTX + 928 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= RERRNO \/ RERRNO + 4 <= RDriver_iface.PRELRO_LO) /\ (RDriver_iface.PRELRO_HI <= RSSP_GUARD \/ RSSP_GUARD + 8 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= RGOT_SSP \/ RGOT_SSP + 8 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= PAEF_BLOCK + 8 \/ PAEF_BLOCK + 12 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= AddrPS.d_fa_n \/ AddrPS.d_fa_n + AddrPS.dz_fa_n <= RDriver_iface.PRELRO_LO)).
    { split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]| first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]]. }
    assert (UR5 : prelro_cells0 m5).
    { intros a Ha. destruct URR as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8).
      replace (wz a) with (wa a) by reflexivity.
      destruct (PR45 a ltac:(assert (IH2 := IHI); clear - Ha U1 U2 IH2; lia)) as [E _].
      - right; left. split; [clear - Ha U1 U2; lia|]. unfold RMalloc_iface.ralloc_static. clear - Ha U3 U4 U5 U6. lia.
      - intros Xa. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa. destruct Xa as [Xa|Xa].
        + unfold ZiStmtDP.ZSTRM_SIZE', S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. assert (IH2 := IHI). clear - Xa Ha U2 IH2 AL AH CE ALO. lia.
        + unfold ZdStmtDP.hook_XP in Xa. clear - Xa Ha U7 U8. lia.
      - rewrite E. exact (UR4 a Ha). }
    assert (UR6 : prelro_cells0 m6).
    { eapply (PA_fr_lib.prelro_cells0_frame m5 m6 _ (ac_lo F) (ac_sp F)); [exact UR5| exact MU56| | ].
      - unfold wbelow. repeat (apply Forall_cons; [cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO; lia|]). apply Forall_nil.
      - assert (IH2 := IHI). unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO IH2; lia. }
     
    assert (PRE6 : flag_val (nx1 c) P = if kf then 1 else 0)
      by (clear - KFV; first [rewrite <- KFV | change (nx1 c) with c1; rewrite <- KFV]; destruct kf; reflexivity).
    rewrite PRE6 in CTX6, ZST6.
    assert (CTX6' : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + 64) (zib_libDPS.ibctx_cells (A1 + 16) (kf, inb) oc0 (Z_to_bv 64 0)))
      by (clear - CTX6; destruct kf; exact CTX6).
    assert (ZST6' : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + 112)
                      (zib_libDPS.zstrm_back_in_cells (if kf then A1 + 16 else 0) (zlength bytes) (firstn 44 (skipn 4 (skipn 8 j1))) S j2))
      by (clear - ZST6; subst bytes; destruct kf; exact ZST6).
     
    assert (NZB : forall a, A1 + 16 <= a < A1 + 8208 -> ~ zib_libDPS.zbX L5 (ac_sp F - S_DS_FRAME + 112) (ac_sp F - S_DS_FRAME + 64) (A4 + 16) ist a).
    { intros a Ha. pose proof (scr_last_sep _ (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ (q4, A4, 32784) HP3 ELA3 ltac:(apply in_or_app; right; left; reflexivity)) as SW.
      pose proof (AP0 _ INI3) as SI. cbn [blk_addr blk_size fst snd] in SW, SI.
      intros [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa.
        clear - Ha Xb I31 I34 CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia.
      - unfold zib_libDPS.IBC_SIZE in Xa. clear - Ha Xa I31 I34 CE ALO AL AH. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia.
      - replace zib_libDPS.WIN_P with 32768 in Xa by reflexivity. clear - Ha Xa SW. lia.
      - rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. clear - Ha Rq SI. lia. }
    assert (NZIN : forall a, A1 + 16 <= a < A1 + 16 + zlength inb -> ~ zib_libDPS.zbX L5 (ac_sp F - S_DS_FRAME + 112) (ac_sp F - S_DS_FRAME + 64) (A4 + 16) ist a)
      by (intros a Ha; apply NZB; clear - Ha INL; lia).
    pose (errv6 := ltac:(match type of ERR6 with context [C4 ?e] => exact e end)).
     
    eapply evt_mono.
    { eapply (zib_libDPS.zib_back _ ZIB) with (st := st4) (LB := LB5) (L := L5) (m := m6) (lo := ac_lo F) (ab := ac_ab F) (S := S)
          (w := A4 + 16) (pv := ac_sp F - S_DS_FRAME + 112) (cp := ac_sp F - S_DS_FRAME + 64) (inp := A1 + 16)
          (nin := if kf then A1 + 16 else 0) (j1 := firstn 44 (skipn 4 (skipn 8 j1))) (j2 := j2) (pad := Z_to_bv 64 0) (errv := errv6)
          (ist := ist) (win := zt_win (d_t d4)) (in_null := negb kf) (bytes := bytes) (ic := (kf, inb)) (oc := oc0).
       
      - exact BR6.
      - exact GR4.
      - intros bq blkq Hbq Hlq; rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq; destruct Hbq as [<-|[]]; rewrite L5I in Hlq; injection Hlq as <-; exact IN0.
      - exact HP6.
      - exact ERR6.
      - exact AUX6.
      - exact MI6.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; exact ST6L.
      - exact CE.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; unfold ZiStmtDP.ZI_STACK_P; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - exact AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; mod24 A16.
      - reflexivity.
      - reflexivity.
      - exact FRM4.
      - bnd24 AL AH CE ALO AAB AB47.
      - mod24 A16.
      - unfold ZiStmtDP.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDP.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - exact ZST6'.
      - subst bytes; destruct kf; cbn [negb]; split; intros HH; first [discriminate HH| reflexivity| exfalso; clear - HH I31; lia].
      - intros HH; subst bytes; destruct kf; [discriminate HH| reflexivity].
      - intros HH; destruct kf; [reflexivity| discriminate HH].
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; cbn [fst snd]; split; [exact BYT6| clear - I31 I34 AH INL; lia].
      - subst bytes; destruct kf; cbn [fst snd]; [clear - INR; lia| apply Z.ltb_lt; vm_compute; reflexivity].
      - subst bytes; destruct kf; [exact INB3| constructor].
      - unfold zib_libDPS.ib_in_n; subst bytes; destruct kf; cbn [fst snd]; [clear - INL INR; lia| change (zlength (@nil Z)) with 0; clear - INL INR; lia].
      - cbn [snd]; clear - INL INR; lia.
      - exact WIN6.
      - clear - W31; lia.
      - replace zib_libDPS.WIN_P with 32768 by reflexivity; clear - W34 AH; lia.
      - exists (q4, A4, 32784); split; [apply L3SUB; exact INW3| cbn [blk_addr blk_size fst snd]; replace zib_libDPS.WIN_P with 32768 by reflexivity; clear - W31; lia].
      - exact WS4.
      - exact WINL4.
      - exact WINB4.
      - exact WN4.
      - exact SN4.
      - exact CTX6'.
      - bnd24 AL AH CE ALO AAB AB47.
      - mod24 A16.
      - unfold zib_libDPS.IBC_SIZE; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold zib_libDPS.IBC_SIZE; bnd24 AL AH CE ALO AAB AB47.
      - unfold zib_libDPS.ibctx_ok; cbn [fst snd]; split; [clear - INR; lia|]; split; [exact INB3|]; subst oc0;
          cbn [ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h];
          split; [split; [apply Z.le_refl| apply Z.leb_le; vm_compute; reflexivity]|]; split; [split; [apply Z.le_refl| apply Z.ltb_lt; vm_compute; reflexivity]|];
          split; [left; reflexivity| split; [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity]].
      - cbn [snd]; exact BYT6.
      - clear - I31; lia.
      - cbn [snd]; clear - I34 AH INL INR; lia.
      - right; cbn [snd]; clear - I34 CE INL INR; lia.
      - cbn [snd]; clear - I34 AH INL INR; lia.
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; cbn [fst snd]; split; [right|]; clear - I34 CE AH INL INR; lia.
      - exact (Z.le_refl 0).
      - right; unfold zib_libDPS.IBC_SIZE; clear - CE; lia.
      - right; replace zib_libDPS.WIN_P with 32768 by reflexivity; clear - W34 CE ALO AL AH; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia.
      - right; replace zib_libDPS.WIN_P with 32768 by reflexivity; clear - W34 CE ALO AL AH; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia.
      - intros a (bq & blkq & Hbq & Hlq & Rq); rewrite (zib_libDPS.inf_blks_back ist WB5) in Hbq; destruct Hbq as [<-|[]]; rewrite L5I in Hlq;
          injection Hlq as <-; pose proof (AP0 _ INW3) as APW; cbn [blk_addr blk_size fst snd] in APW;
          split; [intros Xa; assert (Xb : ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 112 + 112) by exact Xa;
                  clear - Rq Xb R01 R04 CE ALO AL AH; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia|];
          split; [unfold zib_libDPS.IBC_SIZE; clear - Rq R01 R04 CE ALO AL AH; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia|];
          replace zib_libDPS.WIN_P with 32768 by reflexivity; clear - Rq APW; lia.
      - cbn [snd]; exact NZIN.
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; cbn [fst snd]; exact NZIN.
      - intros _; apply NZB; clear - I31; lia.
      - intros HH _; destruct kf; cbn [negb]; [apply NZB; clear - I31; lia| discriminate HH].
      - exact UR6. }
    cbv beta. intros ms7 PO7.
    change (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDPS.ib_in_n bytes (kf, inb))) with res in PO7.
    destruct PO7 as (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u3 & u4 & u5 & u6 & fc7 & m7 & j1' & j2' & -> & FRM7 & RCR7
                     & HP7 & ERR7 & AUX7 & MI7 & ST7 & PR67 & ZS7 & WIN7 & CTX7 & OUT7 & WL7 & WG7).
    rewrite unsigned_lit in ST7, PR67 by (bnd24 AL AH CE ALO AAB AB47).
    rewrite (ret_pc_even S_IB_RET_BACK) by (unfold S_IB_RET_BACK; vm_compute; first [split; congruence| reflexivity]).
     
    exact (ib_after_back24S F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC FRM FCAP LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC AL AH PB PLOc FOK IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 FB m2 z14 VA2 PB2 MI2 MU02 WM02 SC2 ST2 EHV2 EAR2 PWS2 MC2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3 ist z1 st4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m5 i0 p0 n0 blk0 FRM4 n4 EN4 AN4 NBI NBND EP0 EN0 HP5 CB5 SO5 AEF5 MI5 ST5 ERR5 AUX5 PR45 RCR EI0 WS4 WN4 SN4 S j1 j2 GR4 ZS5 BR5 IHI V4 V5 T5 SVS L05 L15 L35 SAV5 SCI SCH SPC5 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE PC3a FE3a WB5 I0F L5I SZ0 ES0 IN0 R01 R02 R03 R04 R05 L3SUB LA03 q1 q2 q3 q4 B2' B3' k1 k2 k3 INW3 ELA3 SCS3 INI3 W32 W31 W33 W35 W34 I32 I31 I33 SC31 I35 I34 SC34 SP31 SP34 EB1 EB4 WCs WIN3 WINL4 WINB4 WSZ WIN4 WIN5 BYT4 BYT5 oc0 bytes ERES LJ1 WBR INR PREV DIN m6 MI6 MU56 WM56 CTX6 ZST6 SPC6 AP0 HP6 AUX6 ERR6 ST6L WIN6 V6 BYT6 BR6 UR4 URR UR5 UR6 PRE6 CTX6' ZST6' NZB NZIN u0 u1 u2 u11 u12 u13 u14 u15 u16 u17 u3 u4 u5 u6 fc7 m7 j1' j2' FRM7 RCR7 HP7 ERR7 AUX7 MI7 ST7 PR67 ZS7 WIN7 CTX7 OUT7 WL7 WG7).
  Qed.

   
  Lemma ib_after_head24S :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (MI : MemInvSc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : eq (d_nbits d) 0),
    forall (LSV : eq (length sv) 13%nat),
    forall (SAV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) S_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsS m (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 232 loc) nil)),
    forall (EGP : eq gp (Z_to_bv 64 (ac_gp F))),
    forall (ETP : eq tp (Z_to_bv 64 RATP)),
    forall (FRM : frm0 fc),
    forall (FCAP : forall _ : N.le 28 24, Z.le (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX),
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegsS m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RMalloc_iface.RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (C6B : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR : librep m d (pws c) LA LBL),
    forall (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : StdioFiles.stdout_file m (ps_so st)),
    forall (P : list (bv 8)),
    forall (PAY : bytes_at psegsS m (ac_pay F) P),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsS m RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d)))) nil)),
    forall (UP : RDriver_iface.stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (d_t d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : RMallocTree.rauxv_ok m (ac_ab F)),
    forall (lb0 lb1 lb2 lb3 : list (bv 8)),
    forall (L0 : rw_cells psegsS m (Z.sub (ac_sp F) S_DS_FRAME) (cons (CB 64 lb0) nil)),
    forall (L1 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 64) (cons (CB 48 lb1) nil)),
    forall (L2 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (cons (CB 112 lb2) nil)),
    forall (L3 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224) (cons (CB 8 lb3) nil)),
    forall (RM1 : Z.le (d_pc d) (d_fe d)),
    forall (RM2 : Z.lt (Z.add (d_alloc_n d) ARM_TICKS_MAX) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (b : Z),
    forall (d1 : dstate bptr zt zobj),
    forall (EU1 : eq (u8D d) (pair b d1)),
    forall (UB1 : eq b (u8_val c P)),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeep d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (BR : and (Z.le 0 b) (Z.lt b 256)),
    forall (K1P : eq (d_prog d1) (d_prog d)),
    forall (PC1 : Z.le (d_pc d1) (d_fe d1)),
    forall (kf : bool),
    forall (d2 : dstate bptr zt zobj),
    forall (EFL : eq (flagD d1) (pair kf d2)),
    forall (KFV : eq (Z.b2z kf) (flag_val c1 P)),
    forall (c2 : vmc),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (K2 : dkeep d1 d2),
    forall (MF2 : mf 0 d1 d2),
    forall (DI2 : dinv d2),
    forall (K02 : dkeep d d2),
    forall (E2P : eq (d_prog d2) (d_prog d)),
    forall (E2C : eq (d_cfg d2) (d_cfg d)),
    forall (E2F : eq (d_fe d2) (d_fe d)),
    forall (E2H : eq (d_h d2) (d_h d)),
    forall (E2T : eq (d_t d2) (d_t d)),
    forall (E2A : eq (d_arena d2) (d_arena d)),
    forall (E2B : eq (d_blocks d2) (d_blocks d)),
    forall (E2S : eq (d_sched32 d2) (d_sched32 d)),
    forall (E2N : eq (d_alloc_n d2) (d_alloc_n d)),
    forall (E2OB : eq (d_out_bytes d2) (d_out_bytes d)),
    forall (E2OW : eq (d_out_written d2) (d_out_written d)),
    forall (E2DG : eq (d_digest d2) (d_digest d)),
    forall (E2TE : eq (d_terse d2) (d_terse d)),
    forall (ZIO : eq (zt_in_ok (d_t d)) true),
    forall (ZOO : eq (zt_out_ok (d_t d)) true),
    forall (ZDO : eq (zt_dict_ok (d_t d)) true),
    forall (ZWO : eq (zt_win_ok (d_t d)) true),
    forall (LA0 : list block),
    forall (p1 p2 p3 p4 : bptr),
    forall (A1 A2 A3 A4 : Z),
    forall (jj1 jj2 jj3 : list (bv 8)),
    forall (ELA : eq LA (app LA0 (cons (pair (pair p4 A4) 32784) (cons (pair (pair p3 A3) 32784) (cons (pair (pair p2 A2) 16400) (cons (pair (pair p1 A1) 8208) nil)))))),
    forall (SPC : rw_cells psegsS m AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (J1 : rw_cells psegsS m (Z.add A1 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) jj1) nil)),
    forall (J2 : rw_cells psegsS m (Z.add A2 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) jj2) nil)),
    forall (J3 : rw_cells psegsS m (Z.add A3 16) (cons (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) jj3) nil)),
    forall (wb : Z),
    forall (WBR0 : and (Z.le 8 wb) (Z.le wb 15)),
    forall (EWB : eq (Z.add (Z.land (u8_val c P) 7) 8) wb),
    forall (WFC : vmc_wf c),
    forall (PRE : u8_pre (Z.add (ac_sp F) S_V_OFF) c (to_bytes (d_prog d))),
    forall (PPOS : Z.lt 0 (ac_pay F)),
    forall (PTOP : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) ATOP),
    forall (E1 : eq (mv_prog c) (ac_pay F)),
    forall (E2 : eq (mv_prog_len c) (zlength (d_prog d))),
    forall (E3 : eq (mv_pc c) (d_pc d)),
    forall (E4 : eq (mv_op_off c) (d_op_off d)),
    forall (E5 : eq (mv_frame_end c) (d_fe d)),
    forall (Erest : and (eq (mv_cfg c) (ac_cfg F)) (and (eq (mv_cfg_len c) (zlength (d_cfg d))) (and (eq (mv_repeats c) (d_repeats d)) (and (eq (mv_terse c) (zb (d_terse d))) (and (eq (mv_step_max c) (d_step_max d)) (and (eq (mv_budget c) (d_budget d)) (and (eq (mv_steps c) (d_steps d)) (and (eq (mv_n_ok c) (d_n_ok d)) (and (eq (mv_n_liberr c) (d_n_liberr d)) (and (eq (mv_n_skip c) (d_n_skip d)) (and (eq (mv_saw_liberr c) (zb (d_saw_liberr d))) (and (eq (mv_last_rc c) (d_last_rc d)) (and (eq (mv_n_chk c) (d_n_chk d)) (and (eq (mv_n_fail c) (d_n_fail d)) (and (eq (mv_failed c) (zb (d_failed d))) (and (eq (mv_alloc_base c) (d_alloc_base d)) (and (eq (mv_out_bytes c) (d_out_bytes d)) (and (eq (mv_out_written c) (d_out_written d)) (and (eq (mv_digest c) (d_digest d)) (and (eq (mv_rng c) (d_rng d)) (and (eq (mv_live c) (d_live d)) (and (hs_rel hp (d_h d) (mv_h c)) (and (eq (mv_bits c) (d_bits d)) (eq (mv_nbits c) (d_nbits d))))))))))))))))))))))))),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (CE : Z.le ATOP (ac_lo F)),
    forall (ALO : Z.le (Z.add (ac_lo F) ARM_STACK_S) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : eq (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (PB : u8ro psegsS m (mv_prog c) P),
    forall (PLOc : Z.le (Z.add (mv_prog c) (mv_prog_len c)) (Z.add (ac_sp F) S_V_OFF)),
    forall (FOK : flag_ok (nx1 c)),
    forall (IN1 : In (pair (pair p1 A1) 8208) (app (ac_lb F) (app LA LBL))),
    forall (IN4 : In (pair (pair p4 A4) 32784) (app (ac_lb F) (app LA LBL))),
    forall (B11 : Z.lt 0 A1),
    forall (B12 : eq (Z.modulo A1 16) 0),
    forall (B13 : Z.le 0 8208),
    forall (B14 : Z.le (Z.add A1 8208) ATOP),
    forall (B15 : or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)),
    forall (B41 : Z.lt 0 A4),
    forall (B42 : eq (Z.modulo A4 16) 0),
    forall (B43 : Z.le 0 32784),
    forall (B44 : Z.le (Z.add A4 32784) ATOP),
    forall (B45 : or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4)),
    forall (FB : and (Z.le 140735332483072 ATOP) (and (Z.le ATOP 140737479966720) (and (Z.le ATOP (ac_lo F)) (and (Z.le (Z.add (ac_lo F) ARM_STACK_S) (Z.sub (ac_sp F) S_DS_FRAME)) (and (Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)) (and (Z.le (ac_ab F) (Z.pow 2 47)) (and (Z.lt 0 A1) (and (eq (Z.modulo A1 16) 0) (and (Z.le 0 8208) (and (Z.le (Z.add A1 8208) ATOP) (and (or (Z.le (Z.add A1 8208) 65536) (Z.le 1667072 A1)) (and (Z.lt 0 A4) (and (eq (Z.modulo A4 16) 0) (and (Z.le 0 32784) (and (Z.le (Z.add A4 32784) ATOP) (or (Z.le (Z.add A4 32784) 65536) (Z.le 1667072 A4))))))))))))))))),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (z14 : bv 64),
    forall (VA2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) (flag_vmc (nx1 c) P)),
    forall (PB2 : u8ro psegsS m2 (mv_prog c) P),
    forall (MI2 : mem_inv psegsS m2),
    forall (MU02 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) nil)) m m2),
    forall (WM02 : wmono psegsS m m2),
    forall (SC2 : rw_cells psegsS m2 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (EHV2 : eq (mv_h c2) (mv_h c)),
    forall (EAR2 : eq (mv_arena c2) (mv_arena c)),
    forall (PWS2 : eq (pws c2) (pws c)),
    forall (MC2 : MemInvSc librep hp F d2 st m2 c2),
    forall (SP21 : rw_cells psegsS m2 (Z.add (Z.add PDSL_STATICS 8) (Z.mul 8 (Z.of_nat 0))) (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (SP24 : rw_cells psegsS m2 (Z.add AddrPS.d_sc_in 24) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil)),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : bv 64),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (c3 : vmc),
    forall (MC3 : MemInvSc librep hp F d3 st m3 c3),
    forall (EH3 : eq (mv_h c3) (mv_h c2)),
    forall (EA3 : eq (mv_arena c3) (mv_arena c2)),
    forall (K23 : dkeep d2 d3),
    forall (MF23 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (INL : Z.le (zlength inb) (Z.of_N (stage_consts_S.scr_cap 0))),
    forall (INB3 : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) inb),
    forall (BYT3 : bytes_at psegsS m3 (Z.add A1 16) (to_bytes inb)),
    forall (MU23 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 168) (Z.add (Z.add (ac_sp F) S_V_OFF) 176)) (cons (pair (Z.add A1 16) (Z.add (Z.add A1 16) (Z.of_N (stage_consts_S.scr_cap 0)))) (cons (pair (Z.sub (Z.sub (ac_sp F) S_DS_FRAME) stage_consts_S.STAGE_DEPTHP) (Z.sub (ac_sp F) S_DS_FRAME)) nil)))) m2 m3),
    forall (WM23 : wmono psegsS m2 m3),
    forall (PR23 : presS F (winVS F) m2 m3),
    forall (LA3 LBL3 : list block),
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (CH3 : arena_chain psegsS m3 (mv_arena c3) (d_arena d3) LA3),
    forall (SCR3 : scratch_ok m3 d3 LA3),
    forall (HP3 : RMalloc_iface.RHEAP st (app (ac_lb F) (app LA3 LBL3)) m3),
    forall (C6B3 : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 d3),
    forall (SO3 : StdioFiles.stdout_file m3 (ps_so st)),
    forall (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (d_prog d3))),
    forall (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (d_cfg d3))),
    forall (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB23 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d3))) (ac_pay F)),
    forall (IB33 : Z.le (Z.add (ac_pay F) (zlength (d_prog d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR3 : rw_cells psegsS m3 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (UP3 : RDriver_iface.stdout_ptr_cells m3),
    forall (UR3 : prelro_cells0 m3),
    forall (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (d_t d3))),
    forall (SB3 : sbufs_cellsS m3),
    forall (MEMI3 : mem_inv psegsS m3),
    forall (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)),
    forall (AUX3 : RMallocTree.rauxv_ok m3 (ac_ab F)),
    forall (FAR3 : rw_cells psegsS m3 S_IB_FA_READY (cons (CB 1 (cons (Z_to_bv 8 1) nil)) nil)),
    forall (L23 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (cons (CB 112 lb2) nil)),
    forall (SC3 : rw_cells psegsS m3 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : bv 64),
    forall (MI4 : mem_inv psegsS m4),
    forall (MU34 : munch (cons (pair (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 224)) nil) m3 m4),
    forall (WM34 : wmono psegsS m3 m4),
    forall (ZF4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112) ib_fresh_cells),
    forall (FA4 : rw_cells psegsS m4 S_IB_FA_READY (cons (CB 1 (cons (Z_to_bv 8 1) nil)) nil)),
    forall (SPC4 : rw_cells psegsS m4 AddrPS.d_sc_in (cons (C8 (Z_to_bv 64 (Z.add A1 16))) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) (cons (C8 (Z_to_bv 64 (Z.add A3 16))) (cons (C8 (Z_to_bv 64 (Z.add A4 16))) nil))))),
    forall (HP4 : RMalloc_iface.RHEAP st (app (app (ac_lb F) LA3) LBL3) m4),
    forall (AUX4 : RMallocTree.rauxv_ok m4 (ac_ab F)),
    forall (ERR4 : rw_cells psegsS m4 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d3)))) nil)),
    forall (AEF4 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 d3),
    forall (ST4L : stk psegsS m4 (ac_lo F) (Z.sub (ac_sp F) S_DS_FRAME)),
    forall (LBR3 : LibBlkMap.lbl_rel (d_blocks d3) LBL3),
    forall (SCH3 : and (Z.le 0 (d_sched32 d3)) (Z.lt (d_sched32 d3) (Z.pow 2 32))),
    forall (AN3 : and (Z.le 0 (d_alloc_n d3)) (Z.lt (d_alloc_n d3) (Z.pow 2 31))),
    forall (CF3 : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (d_cfg d3)),
    forall (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3)),
    implM psegsS (bindD (ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackInit_m hk zstrm0 wb false)) (fun r : prod (prod (option inflate_state) zstrm) Z => match r with | pair (pair (Some st0) z1) rc0 => if negb (Z.eqb rc0 Z_OK) then bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))))))))) (app (sdecZ wb) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (sdecZ rc0) nl))))) (fun _ : unit => ret DSL_LIBERR) else bindD tget (fun t7 : zt => bindD (tput (zt_set_win t7 (InfBack.ibr_win (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))))) (fun _ : unit => bindD (ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))) z1)) (fun '(pair _ rce) => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) (app (sdecZ wb) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (udecZ (zlength inb)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (app (sdecZ (if kf then 1 else 0)) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (sdecZ (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb)))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (app (sdecZ rce) nl))))))))))) (fun _ : unit => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) (app (udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))) (app (udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))) (app (sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))))) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) (app (hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))))) nl))))))))) (fun _ : unit => ret (if Z.eqb (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (pair true inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true nil (pair false inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))) Z_STREAM_END then DSL_OK else DSL_LIBERR)))))) | pair (pair None _) rc0 => bindD (znote ps_so set_so_ps (app (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))))))))) (app (sdecZ wb) (app (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (app (sdecZ rc0) nl))))) (fun _ : unit => ret DSL_LIBERR) end) d3) st (arm_postS librep hp F 24 d m sv gp tp) (MS (mkR (Z_to_bv 64 S_IB_RET_INIT) (Z_to_bv 64 (Z.sub (ac_sp F) S_DS_FRAME)) gp tp w5 w6 w7 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (Z.add (Z.sub (ac_sp F) S_DS_FRAME) 112)) (Z_to_bv 64 wb) (Z_to_bv 64 (Z.add A4 16)) (Z_to_bv 64 S_IB_VERSION) (Z_to_bv 64 112) w15 w16 w17 (Z_to_bv 64 wb) (Z_to_bv 64 (flag_val (nx1 c) P)) (Z_to_bv 64 PDSL_STATICS) s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31) FR (Z_to_bv 64 AddrPS.f_inflateBackInit_) fc None m4 (seg_rom psegsS)).
  Proof using LR_FRAME LR_FRAME_S LR_VM LR_WIN_GET LR_WIN_SET NOTE TW ZIB.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC EGP ETP FRM FCAP LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC AL AH PB PLOc FOK IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 FB m2 z14 VA2 PB2 MI2 MU02 WM02 SC2 ST2 EHV2 EAR2 PWS2 MC2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3.
    try clearbody P. try clearbody wb. try clearbody c2.
    eapply implMD_bind.
    { eapply (zib_libDPS.zib_init _ ZIB) with (LB := ac_lb F ++ LA3) (LBL := LBL3) (lo := ac_lo F) (ab := ac_ab F).
       
      - exact HP4.
      - exact C6B3.
      - exact LBR3.
      - exact AEF4.
      - exact ERR4.
      - exact AUX4.
      - exact MI4.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; exact ST4L.
      - exact CE.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; unfold ZiStmtDP.ZI_STACK_P; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - exact AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; mod24 A16.
      - exact ETP.
      - vm_compute; reflexivity.
      - exact FRM.
      - exact SCH3.
      - clear - AN3; lia.
      - clear - K23 E2N RM2. destruct K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & _).
        rewrite E3N, E2N. unfold ZiStmtDP.ZI_TICKS, ARM_TICKS_MAX in *. lia.
      - exact CF3.
      - exact IDS3.
      - exact ZF4.
      - mod24 A16.
      - bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDP.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDP.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - clear - B41 B44 AH. lia.
      - exact WBR0.
    }
    cbv beta. intros [[os z1] rc0] d4 st4 ms4 PO4. cbv beta iota in PO4. cbv beta iota.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m5 & nb & NL
                     & -> & FRM4 & ED4 & AN4 & NBI & NBND & LNB & HP5 & CB5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & PR45 & RCR & PP4).
     
      assert (IHI : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity).
       
      assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) c3).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU34| exact WM34| rewrite vcells_size; unfold VSIZE; cbn; flia FB]. }
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c3).
      { unfold VAT in *. eapply PSpPres.rpres_rw_cells; [exact PR45| exact V4| left; rewrite unsigned_lit by (bnd24 AL AH CE ALO AAB AB47); bnd24 AL AH CE ALO AAB AB47|].
        intros a Ha Xa. rewrite vcells_size in Ha. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX, ZiStmtDP.ZSTRM_SIZE' in Xa.
        destruct Xa as [Xa|Xa]; [unfold VSIZE in Ha; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47 Ha Xa; unfold ATOP in *; lia| pose proof (A_closeXP.hook_X_img a Xa) as (I1 & I2); unfold VSIZE in Ha;
          assert (IH : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity);
          unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO Ha I2 IH; lia]. }
       
      assert (T5 : forall A cs, rw_cells psegsS m A cs -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F - S_DS_FRAME + 112 \/ ac_sp F - S_DS_FRAME + 224 <= A) ->
                     rw_cells psegsS m5 A cs).
      { intros A cs H HA HB HZ.
        assert (H2 : rw_cells psegsS m2 A cs)
          by (eapply rw_cells_transport; [exact H| exact MU02| exact WM02| cbn; flia2 FB HB]).
        assert (H3 : rw_cells psegsS m3 A cs)
          by (eapply rw_cells_transport; [exact H2| exact MU23| exact WM23|
              cbn; flia3 FB HA HB]).
        assert (H4 : rw_cells psegsS m4 A cs) by (eapply rw_cells_transport; [exact H3| exact MU34| exact WM34| cbn; clear - HZ; lia]).
        eapply PSpPres.rpres_rw_cells; [rewrite unsigned_lit in PR45 by (unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia); exact PR45| exact H4| left; exact HA|].
        intros a Ha Xa. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa.
        destruct Xa as [Xa|Xa]; [unfold ZiStmtDP.ZSTRM_SIZE' in Xa; clear - Xa Ha HZ; lia|
          pose proof (A_closeXP.hook_X_img a Xa) as (I1 & I2); unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO Ha I2 IHI HA; lia]. }
      assert (SVS : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cells_size_mapC8_24, LSV; reflexivity).
      assert (L05 := T5 _ _ L0 ltac:(clear - F; lia) ltac:(cbn; clear - F; unfold S_DS_FRAME; lia) ltac:(left; cbn; clear - F; lia)).
      assert (L15 := T5 _ _ L1 ltac:(clear - F; lia) ltac:(cbn; clear - F; unfold S_DS_FRAME; lia) ltac:(left; cbn; clear - F; lia)).
      assert (L35 := T5 _ _ L3 ltac:(clear - F; lia) ltac:(cbn; clear - F; unfold S_DS_FRAME; lia) ltac:(right; clear - F; lia)).
      assert (SAV5 := T5 _ _ SAV ltac:(unfold S_DS_SAVES_OFF; clear - F; lia) ltac:(rewrite SVS; unfold S_DS_SAVES_OFF, S_DS_FRAME; clear - F; lia)
                       ltac:(right; unfold S_DS_SAVES_OFF; clear - F; lia)).
      assert (SCI : AddrPS.seg2_lo <= AddrPS.d_sc_in /\ AddrPS.d_sc_in + 32 <= AddrPS.img_hi /\ (AddrPS.d_sc_in + 32 <= RLIBC \/ RCTX + 928 <= AddrPS.d_sc_in)
                    /\ (AddrPS.d_sc_in + 32 <= RERRNO \/ RERRNO + 4 <= AddrPS.d_sc_in) /\ (AddrPS.d_sc_in + 32 <= RSSP_GUARD \/ RSSP_GUARD + 8 <= AddrPS.d_sc_in)
                    /\ (AddrPS.d_sc_in + 32 <= RGOT_SSP \/ RGOT_SSP + 8 <= AddrPS.d_sc_in)).
      { split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]| first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]]. }
      assert (SCH : (PAEF_BLOCK + 12 <= AddrPS.d_sc_in \/ AddrPS.d_sc_in + 32 <= PAEF_BLOCK + 8) /\ (AddrPS.d_fa_n + AddrPS.dz_fa_n <= AddrPS.d_sc_in \/ AddrPS.d_sc_in + 32 <= AddrPS.d_fa_n)).
      { split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]| first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]]. }
      assert (SPC5 : rw_cells psegsS m5 AddrPS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
      { eapply PSpPres.rpres_rw_cells; [rewrite unsigned_lit in PR45 by (unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia); exact PR45| exact SPC4| right; left; cbn [cells_size csize]; exact SCI|].
        intros a Ha Xa. cbn [cells_size csize] in Ha. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa.
        destruct Xa as [Xa|Xa]; [unfold ZiStmtDP.ZSTRM_SIZE', S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; destruct SCI as (SCa & SCb & _);
                                 assert (IH2 := IHI); clear - AL AH CE ALO Xa Ha IH2 SCb; lia|].
        unfold ZdStmtDP.hook_XP in Xa. destruct SCH as [H1 H2]. clear - Xa Ha H1 H2. lia. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    pose proof (mf_pc _ _ _ MF23) as PC3a. pose proof (mf_fe _ _ _ MF23) as FE3a.
    destruct os as [ist|].
    2:{  
      destruct PP4 as (RNZ & -> & -> & ZF5). cbn [app] in ED4, HP5.
      remember (d_alloc_n d4) as n4 eqn:EN4. subst d4.
      assert (DI4 : dinv (sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4)).
      { apply dinv_hook24S; [exact DI3| eapply ids_ok_mono; [exact IDS3| clear - AN4; lia]| clear - AN4 E3N E2N RM2; unfold ZiStmtDP.ZI_TICKS, ARM_TICKS_MAX in *; lia]. }
      assert (MF34 : mf 1 d3 (sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4))
        by (apply mf_hook24S; [clear - F; lia| clear - PC3a FE3a; lia| clear - AN4; unfold ZiStmtDP.ZI_TICKS in *; lia]).
      set (d4 := sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4) in *.
       
      assert (LR5 : librep m5 d4 (pws c3) LA3 LBL3).
      { eapply (LR_VM m5 d3 d4); [| reflexivity| reflexivity| reflexivity| reflexivity].
        eapply (LR_FRAME_S m3 m5 d3); [exact LR3| | eapply arena_chain_blocks_of; exact CH3].
        intros a Ha. eapply (lib_frame24S F st LA3 LBL3 m3 m4 m5 HP3 AOK MU34); [| exact Ha].
        rewrite unsigned_lit in PR45 by (unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia). exact PR45. }
       
      assert (HP5' : RMalloc_iface.RHEAP st4 (ac_lb F ++ LA3 ++ LBL3) m5) by (rewrite app_assoc; exact HP5).
      assert (PR35 : PSpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) (fun _ => False)) m3 m5).
      { eapply PSpPres.rpres_trans.
        - eapply (PSpPres.rpres_of_munch st (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - S_DS_FRAME) (ac_lo F) _ _ m3 m4);
            [exact HP3| exact MU34| exact WM34| | exact CE| clear - AL CE IHI; lia].
          constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *;
                        clear - ALO Ha; lia| constructor].
        - eapply PSpPres.rpres_weaken; [rewrite unsigned_lit in PR45 by (unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia); exact PR45| apply Z.le_refl| intros bk Hbk; rewrite <- app_assoc; exact Hbk|].
          intros a Xa. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa.
          destruct Xa as [Xa|Xa]; [left; left; left; unfold ZiStmtDP.ZSTRM_SIZE', S_DS_SAVES_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *;
                                   clear - ALO Xa; lia| right; exact Xa]. }
      rewrite unsigned_lit in ST5 by (unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia).
      assert (STK5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { assert (KS0 : stk psegsS m5 (ac_sp F - S_DS_FRAME) ((ac_sp F - S_DS_FRAME) + 64))
          by (replace ((ac_sp F - S_DS_FRAME) + 64) with ((ac_sp F - S_DS_FRAME) + Z.of_nat (cells_size [CB 64 lb0])) by (clear - F; cbn; lia); exact (stk_of_rw_cells _ _ _ _ L05)).
        assert (KS1 : stk psegsS m5 ((ac_sp F - S_DS_FRAME) + 64) ((ac_sp F - S_DS_FRAME) + 112))
          by (replace ((ac_sp F - S_DS_FRAME) + 112) with ((ac_sp F - S_DS_FRAME) + 64 + Z.of_nat (cells_size [CB 48 lb1])) by (clear - F; cbn; lia); exact (stk_of_rw_cells _ _ _ _ L15)).
        assert (KS2 : stk psegsS m5 ((ac_sp F - S_DS_FRAME) + 112) ((ac_sp F - S_DS_FRAME) + 224))
          by (replace ((ac_sp F - S_DS_FRAME) + 224) with ((ac_sp F - S_DS_FRAME) + 112 + Z.of_nat (cells_size ZiStmtDP.fresh_zstream_cells')) by (clear - F; cbn; lia);
              exact (stk_of_rw_cells _ _ _ _ ZF5)).
        assert (KS3 : stk psegsS m5 ((ac_sp F - S_DS_FRAME) + 224) ((ac_sp F - S_DS_FRAME) + 232))
          by (replace ((ac_sp F - S_DS_FRAME) + 232) with ((ac_sp F - S_DS_FRAME) + 224 + Z.of_nat (cells_size [CB 8 lb3])) by (clear - F; cbn; lia); exact (stk_of_rw_cells _ _ _ _ L35)).
        assert (KS4 : stk psegsS m5 ((ac_sp F - S_DS_FRAME) + 232) (ac_sp F)).
        { pose proof (stk_of_rw_cells _ _ _ _ SAV5) as KK. rewrite SVS in KK. unfold S_DS_SAVES_OFF in KK.
          replace (ac_sp F - S_DS_FRAME + 232 + 104) with (ac_sp F) in KK by (unfold S_DS_FRAME; clear - F; lia). exact KK. }
        eapply stk_merge; [exact ST5| | flia FB].
        eapply stk_merge; [exact KS0| | clear - F; unfold S_DS_FRAME; lia].
        eapply stk_merge; [exact KS1| | clear - F; unfold S_DS_FRAME; lia].
        eapply stk_merge; [exact KS2| | clear - F; unfold S_DS_FRAME; lia].
        eapply stk_merge; [exact KS3| exact KS4| clear - F; unfold S_DS_FRAME; lia]. }
      assert (MC5 : MemInvSc librep hp F d4 st4 m5 c3).
      { eapply (A_closeXP.minvc_close_hookX librep hp F d3 d4 st st4 m3 m5 (fun _ => False) c3 c3 LA3 LBL3 LBL3 LBL3 (ac_sp F - S_DS_FRAME));
          try first [assumption | reflexivity | exact (di_wf _ DI4) | exact REL3 | exact PR35 | exact STK5
                    | exact (gz_keep24 d3 d4 (minvsc_gz24 _ _ _ _ _ _ _ MC3) eq_refl eq_refl)
                    | (split; [ exact (gz_keep24 d3 d4 (minvsc_gz24 _ _ _ _ _ _ _ MC3) eq_refl eq_refl)
                              | pose proof MC3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G3S); exact (proj2 G3S) ])
                    | (intros a [])].
      }
       
      assert (PRA5 : presS F (winArmS F) m m5).
      { eapply presS_trans24.
        - eapply (PA_hnO.presS_storeO F st (LA ++ LBL) m m2 (winArmS F) (ac_sp F + S_V_OFF) (ac_sp F + S_V_OFF + 648));
            [exact HP| exact AOK| unfold S_V_OFF, S_DS_FRAME in *; clear - F; lia| | exact WM02| intros a Ha; left; exact Ha].
          eapply munch_weaken; [| exact MU02]. intros x [Hx _]. cbn [outside fst snd].
          split; [clear - Hx; unfold S_V_OFF, S_DS_FRAME in *; lia| split; [clear - Hx; unfold S_V_OFF, S_DS_FRAME in *; lia| exact I]].
        - eapply presS_trans24; [eapply presS_weaken24; [intros a W; left; exact W| exact PR23]|].
          exact (A_closeXP.presS_supdX F st LA3 LBL3 LBL3 (fun _ => False) m3 m5 HP3 AOK PR35 (fun a H => match H with end)). }
       
      pose proof (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ MF1 MF2 ltac:(clear - F; lia) ltac:(clear - F; lia)) MF23 ltac:(clear - F; lia) ltac:(clear - F; lia)) MF34 ltac:(clear - F; lia) ltac:(clear - F; lia)) as MF04.
      pose proof (mf_pc _ _ _ MF34) as PC4a. pose proof (mf_fe _ _ _ MF34) as FE4a.
       
      rewrite (ret_pc_even S_IB_RET_INIT) by (unfold S_IB_RET_INIT; vm_compute; first [split; congruence| reflexivity]).
      subst gp tp.
      match goal with |- context [znote _ _ ?l] => change l with (ib_init_line wb rc0) end.
      pose proof WBR0 as WBR.
      assert (INR : 0 <= zlength inb < 2 ^ 32) by (change (Z.of_N (stage_consts_S.scr_cap 0)) with 8192 in INL; clear - INL; unfold zlength in *; lia).
      assert (PREV : flag_val (nx1 c) P = 0 \/ flag_val (nx1 c) P = 1) by (first [rewrite <- KFV | change (nx1 c) with c1; rewrite <- KFV]; destruct kf; cbn; auto).
      assert (DIN : 0 <= A1 + 16 < 2 ^ 64) by (clear - B11 B12 B13 B14 B15 AH; lia).
      assert (PC4 : d_pc d4 <= d_fe d4) by (clear - PC4a FE4a; lia).
      assert (OB4 : d_out_bytes d4 + 239 < 2 ^ 63)
        by (unfold d4; cbn [d_out_bytes sd_alloc_n sd_blocks]; rewrite E3OB, E2OB; clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
      eapply (inf_back_failS librep hp LR_FRAME LR_VM NOTE TW F d d4 st4 m m5 c3 sv lb0 lb3 lb1 ZiStmtDP.fresh_zstream_cells' (0 + 0 + 0 + 1));
        [ exact AOK | exact MC5 | exact MI5 | exact SPC5 | exact SAV5 | exact LSV | exact L05 | exact L15 | exact ZF5 | reflexivity | exact L35
        | exact RCR | exact RNZ | exact WBR | exact INR | exact PREV | exact DIN | exact MF04 | clear - F; lia
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - F; lia | exact PC4 | exact OB4 | exact PRA5 | exact FRM4 ]. }
     
    destruct PP4 as (RZ & PERM4 & WS4 & WN4 & SN4 & S & j1 & j2 & GR4 & ZS5 & BR5).
    subst rc0. cbn [Z_OK Z.eqb negb].
    eapply (implMD_run_bind tget (fun d0 => (d_t d0, d0))); [intros st0; reflexivity|]. cbn [fst snd].
     
    pose proof BR5 as (_ & WB5 & _).
    rewrite (zib_libDPS.inf_blks_back ist WB5) in PERM4. apply Permutation_sym, Permutation_length_1_inv in PERM4.
    destruct nb as [|[i0 [p0 n0]] [|nb2 nb]]; cbn [map] in PERM4; try discriminate PERM4.
    injection PERM4 as EI0.
    destruct NL as [|blk0 [|bl2 NL]]; cbn [LibBlkMap.lbl_rel] in LNB; [contradiction| | destruct LNB as (_ & _ & [])].
    destruct LNB as (EP0 & EN0 & _).
    cbn [app map] in ED4, HP5, NBI, NBND, GR4, BR5.
    remember (d_alloc_n d4) as n4 eqn:EN4. subst d4.
    assert (I0F : d_alloc_n d3 <= Z.of_N i0 < n4) by (apply NBI; left; reflexivity).
    set (d4 := sd_alloc_n (sd_blocks d3 ((i0, (p0, n0)) :: d_blocks d3)) n4) in *.
    set (L5 := LibBlkMap.bmap ((i0, (p0, n0)) :: d_blocks d3) (blk0 :: LBL3)) in *.
    assert (L5I : L5 (is_self_blk ist) = Some blk0) by (subst L5; cbn [LibBlkMap.bmap]; rewrite <- EI0, N.eqb_refl; reflexivity).
    pose proof GR4 as (blk0' & GB0 & ES0 & SZ0). rewrite L5I in GB0. injection GB0 as <-.
    set (LB5 := (ac_lb F ++ LA3) ++ blk0 :: LBL3) in *.
    assert (IN0 : In blk0 LB5) by (subst LB5; apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IN0) as (R01 & R02 & R03 & R04 & R05).
    assert (L3SUB : forall b, In b (ac_lb F ++ LA3 ++ LBL3) -> In b LB5).
    { intros b0 Hb0. subst LB5. rewrite app_assoc in Hb0. apply in_app_or in Hb0.
      destruct Hb0 as [Hb0|Hb0]; apply in_or_app; [left; exact Hb0| right; right; exact Hb0]. }
    rewrite unsigned_lit in PR45, ST5 by (unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia).
     
    pose proof SCR3 as (_ & _ & _ & _ & LA03 & q1 & q2 & q3 & q4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA3 & SCS3 & _ & _ & _).
    rewrite <- sc_in_addr24 in SCS3.
    assert (INW3 : In (q4, B4', 32784) (ac_lb F ++ LA3 ++ LBL3))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    assert (INI3 : In (q1, B1', 8208) (ac_lb F ++ LA3 ++ LBL3))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INW3) as (W31 & W32 & W33 & W34 & W35).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INI3) as (I31 & I32 & I33 & I34 & I35).
    cbn [blk_addr blk_size fst snd] in W31, W32, W33, W34, W35, I31, I32, I33, I34, I35.
    destruct (rw_cells_4C8_24S psegsS m3 AddrPS.d_sc_in _ _ _ _ SCS3) as [SC31 SC34].
    destruct (rw_cells_4C8_24S psegsS m3 AddrPS.d_sc_in _ _ _ _ SC3) as [SP31 SP34].
    assert (EB1 : B1' + 16 = A1 + 16)
      by (eapply rw_cells_C8_lit_eq24; [exact SC31| exact SP31| clear - I31 I34 B11 B14 AH; lia| clear - I31 I34 B11 B14 AH; lia]).
    assert (EB4 : B4' + 16 = A4 + 16)
      by (eapply rw_cells_C8_lit_eq24; [exact SC34| exact SP34| clear - W31 W34 B41 B44 AH; lia| clear - W31 W34 B41 B44 AH; lia]).
    assert (EB1' : B1' = A1) by (clear - EB1; lia). assert (EB4' : B4' = A4) by (clear - EB4; lia). subst B1' B4'.
     
    destruct (LR_WIN_GET m3 d3 (pws c3) LA3 LBL3 LA03 q4 A4 _ _ _ LR3 ELA3) as (WIN3 & WINL4 & WINB4).
    change (Z.of_N SC_WIN) with zib_libDPS.WIN_P in WIN3.
    set (WCs := [CB (Z.to_nat zib_libDPS.WIN_P) (to_bytes (arr_slice (zt_win (d_t d3)) 0 zib_libDPS.WIN_P))]) in *.
    assert (WSZ : Z.of_nat (cells_size WCs) = 32768) by (subst WCs; cbn [cells_size csize]; rewrite Nat.add_0_r; reflexivity).
    assert (WIN4 : rw_cells psegsS m4 (A4 + 16) WCs)
      by (eapply rw_cells_transport; [exact WIN3| exact MU34| exact WM34| rewrite WSZ; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO W31 W34; lia]).
    assert (WIN5 : rw_cells psegsS m5 (A4 + 16) WCs).
    { eapply PSpPres.rpres_rw_cells; [exact PR45| exact WIN4| right; right; exists (q4, A4, 32784); split; [rewrite <- app_assoc; exact INW3| rewrite WSZ; cbn; clear - F; lia]|].
      intros a Ha Xa. rewrite WSZ in Ha. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa.
      destruct Xa as [Xa|Xa]; [unfold ZiStmtDP.ZSTRM_SIZE', S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - Ha Xa W31 W34 CE ALO AL AH; lia|].
      pose proof (A_closeXP.hook_X_img a Xa) as (HI1 & HI2). clear - Ha HI2 W31 W34 W35. lia. }
    change (Z.of_N (stage_consts_S.scr_cap 0)) with 8192 in INL.
    assert (BYT4 : bytes_at psegsS m4 (A1 + 16) (to_bytes inb))
      by (eapply bytes_at_transport; [exact BYT3| exact MU34| rewrite to_bytes_length; unfold zlength in *; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO I31 I34 INL; lia]).
    assert (BYT5 : bytes_at psegsS m5 (A1 + 16) (to_bytes inb)).
    { eapply PSpPres.rpres_bytes_at; [exact PR45| exact BYT4| right; right; exists (q1, A1, 8208); rewrite to_bytes_length; unfold zlength in *;
                                       cbn [blk_addr blk_size fst snd]; split; [rewrite <- app_assoc; exact INI3| clear - INL; lia]|].
      intros a Ha Xa. rewrite to_bytes_length in Ha. unfold zlength in *. unfold zib_libDPS.zbiX, ZiStmtDP.ziiX in Xa.
      destruct Xa as [Xa|Xa]; [unfold ZiStmtDP.ZSTRM_SIZE', S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - Ha Xa I31 I34 CE ALO AL AH INL; lia|].
      pose proof (A_closeXP.hook_X_img a Xa) as (HI1 & HI2). clear - Ha HI2 I31 I34 I35 INL. lia. }
     
    set (oc0 := {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}) in *.
    set (bytes := if kf then inb else []).
    assert (ERES : (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) false inb (true, inb) oc0 (zlength inb)
                    else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) true [] (false, inb) oc0 (zlength inb))
                   = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDPS.ib_in_n bytes (kf, inb))).
    { subst bytes. unfold zib_libDPS.ib_in_n. destruct kf; cbn [negb fst snd]; f_equal; unfold zlength in *; cbn [length Z.of_nat]; clear - F; lia. }
    rewrite ERES.
    set (res := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDPS.ib_in_n bytes (kf, inb))) in *.
    apply implMD_modify_bind. cbv beta.
    set (d5 := sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res))) in *.
     
    exact (ib_after_init24S F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC EGP ETP FRM FCAP LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC AL AH PB PLOc FOK IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 FB m2 z14 VA2 PB2 MI2 MU02 WM02 SC2 ST2 EHV2 EAR2 PWS2 MC2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3 ist z1 st4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m5 i0 p0 n0 blk0 FRM4 n4 EN4 AN4 NBI NBND EP0 EN0 HP5 CB5 SO5 AEF5 MI5 ST5 ERR5 AUX5 PR45 RCR EI0 WS4 WN4 SN4 S j1 j2 GR4 ZS5 BR5 IHI V4 V5 T5 SVS L05 L15 L35 SAV5 SCI SCH SPC5 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE PC3a FE3a WB5 I0F L5I SZ0 ES0 IN0 R01 R02 R03 R04 R05 L3SUB LA03 q1 q2 q3 q4 B2' B3' k1 k2 k3 INW3 ELA3 SCS3 INI3 W32 W31 W33 W35 W34 I32 I31 I33 SC31 I35 I34 SC34 SP31 SP34 EB1 EB4 WIN3 WINL4 WINB4 WSZ WIN4 WIN5 BYT4 BYT5 ERES).
  Qed.

  Theorem inf_back_coreS : arm_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 24%N.
  Proof.
    unfold arm_stmtS.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SAV LOC EGP ETP FRM FCAP0 GROOM.
     
    first [pose proof (fun HK => proj1 (FCAP0 HK)) as FCAP | pose proof FCAP0 as FCAP].
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
     
    destruct (locals_split24 psegsS m (ac_sp F - S_DS_FRAME) loc LOC) as (lb0 & lb1 & lb2 & lb3 & L0 & L1 & L2 & L3).
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 24%N d) with (zstepS 24%N d).
    rewrite Z24S. unfold Spec.DslSpec.ZArmsGen.op_inf_back.
    set (P := to_bytes (d_prog d)) in *.
     
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|].
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB1 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PS1. pose proof (prstep_dinv _ _ PS1 RM1 DI) as DI1. pose proof (prstep_mf _ _ PS1 RM1) as MF1.
    unfold choiceD. destruct (u8D d) as [b d1] eqn:EU1. cbn [fst snd N.eqb] in UB1, REL1, WF1, K1, DI1, MF1, PS1 |- *.
    fold P in UB1.
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (u8_val_range c P) as BR. rewrite <- UB1 in BR.
    pose proof K1 as (K1P & _).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (mf_pcfe _ _ _ MF1).
     
    eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (KFV & REL2 & WF2 & K2). rewrite K1P in KFV, REL2. fold P in KFV, REL2.
    pose proof (flagD_mf d1 PC1) as MF2. pose proof (flagD_dinv d1 DI1) as DI2.
    destruct (flagD d1) as [kf d2] eqn:EFL. cbn [fst snd] in KFV, REL2, WF2, K2, MF2, DI2 |- *.
    assert (K02 : dkeep d d2) by (eapply dkeep_trans; [exact K1| exact K2]).
    pose proof K02 as (E2P & E2C & E2F & E2H & E2T & E2A & E2B & E2S & E2N & E2OB & E2OW & E2DG & E2TE).
     
    pose proof SCR as (ZIO & ZOO & ZDO & ZWO & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & jj1 & jj2 & jj3 & ELA & SPC & J1 & J2 & J3).
    eapply (implMD_run_bind tget (fun d0 => (d_t d0, d0))); [intros st0; reflexivity|]. cbn [fst snd].
    rewrite E2T, ZIO, ZWO. cbn [andb negb].
    set (wb := 8 + Z.of_N (Z.to_N b mod 8)) in *.
    assert (WBR0 : 8 <= wb <= 15) by (subst wb; rewrite N2Z.inj_mod, Z2N.id by lia; cbn; pose proof (Z.mod_pos_bound b 8 ltac:(lia)); lia).
    assert (EWB : Z.land (u8_val c P) 7 + 8 = wb).
    { subst wb. rewrite N2Z.inj_mod, Z2N.id by lia. rewrite <- UB1. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ 3) with 8. change (Z.of_N 8) with 8. lia. }
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (PB : u8ro psegsS m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
    assert (PLOc : mv_prog c + mv_prog_len c <= ac_sp F + S_V_OFF)
      by (rewrite E1, E2; unfold S_DS_FRAME, ARM_STACK_S, S_V_OFF in *; clear - PTOP CE ALO AL; unfold zlength in *; lia).
    assert (FOK : flag_ok (nx1 c)).
    { pose proof (vw_bits _ WF) as WB. pose proof (vw_nbits _ WF) as WNB.
      pose proof REL as RX. unfold vm_rel in RX.
      repeat match type of RX with _ /\ _ => let A := fresh "RX" in destruct RX as [A RX] end.
      unfold flag_ok, nx1, set_pc. cbn. lia. }
    rewrite <- sc_in_addr24 in SPC.
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    assert (IN4 : In (p4, A4, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1) as (B11 & B12 & B13 & B14 & B15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN4) as (B41 & B42 & B43 & B44 & B45).
    cbn [blk_addr blk_size fst snd] in B11, B12, B13, B14, B15, B41, B42, B43, B44, B45.
    pose proof (conj AL (conj AH (conj CE (conj ALO (conj AAB (conj AB47 (conj B11 (conj B12 (conj B13 (conj B14 (conj B15
                 (conj B41 (conj B42 (conj B43 (conj B44 B45))))))))))))))) as FB.
     
    apply implM_prefix'.
    unfold wz. rewrite <- S_IB_ENTRY_arm.
    eapply (a24_headS _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) (A1 + 16) (A4 + 16) c P m
              (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (A3 + 16)) FR fc);
      [ | | exact V| exact PB| exact MEMI| exact PRE| exact PLOc| exact FOK| | | exact SPC|].
    1-2: unfold S_DS_FRAME, ARM_STACK_S, S_V_OFF, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia.
    1-2: flia FB.
    intros m2 z14 VA2 PB2 MI2 MU02 WM02 SC2.
    apply evt_done.
     
    set (c2 := flag_vmc c1 P) in *.
    assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU02| exact WM02| cbn; flia FB]).
    assert (EHV2 : mv_h c2 = mv_h c /\ mv_arena c2 = mv_arena c /\ pws c2 = pws c)
      by (subst c2 c1; unfold flag_vmc, pws; cbn; repeat split; reflexivity).
    destruct EHV2 as (EHV2 & EAR2 & PWS2).
    assert (E2ST : d_steps d2 = d_steps d) by (rewrite (mf_steps _ _ _ MF2), (mf_steps _ _ _ MF1); reflexivity).
    assert (MC2 : MemInvSc librep hp F d2 st m2 c2).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d2 st m m2 _ c c2 LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact C6B| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact GZ| exact E2ST| exact AOK
                  | exact MU02| exact WM02| exact MI2| exact ST2| exact VA2| exact REL2| exact WF2
                  | exact E2A| exact E2H| exact E2T| exact E2B| exact E2P| exact E2C| exact E2S| exact E2N| exact EAR2| exact EHV2].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, S_V_OFF, ARM_STACK_S, S_DS_FRAME in *; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
     
    destruct (rw_cells_4C8_24S psegsS m2 AddrPS.d_sc_in _ _ _ _ SC2) as [SP21 SP24].
    rewrite sc_in_addr24 in SP21.
    replace (PDSL_STATICS + 8) with (PDSL_STATICS + 8 + 8 * Z.of_nat 0) in SP21 by (cbn; clear - F; lia).
    eapply implMD_bind.
    { eapply (STAGE F d2 st m2 c2 (ac_sp F - S_DS_FRAME) (A1 + 16) 0%nat K_ZBUF FR fc);
        [ exact AOK | exact MC2 | exact DI2 | flia FB | exact SP21 | flia FB | right; reflexivity
        | flia FB | flia FB
        | unfold S_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stage_siteS_stmt.stageP_post in PO3. cbv beta iota in PO3.
    destruct PO3 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q28 & q29 & q30 & q31 & m3 & c3 & -> & Est3 & MC3 & EH3 & EA3
                     & K23 & MF23 & DI3 & INL & INB3 & BYT3 & MU23 & WM23 & PR23).
    subst st3.
    unfold wz in *.
    rewrite (ret_pc_even S_IB_RET_STAGE) by (unfold S_IB_RET_STAGE; vm_compute; first [split; congruence| reflexivity]).
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & C6B3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
    pose proof (LR_FA_READY m3 d3 (pws c3) LA3 LBL3 LR3) as FAR3. rewrite <- fa_ready_addr24 in FAR3.
    assert (L23 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + 112) [CB 112 lb2]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact L2| exact MU02| exact WM02|]| exact MU23| exact WM23|];
        cbn; flia FB. }
    assert (SC3 : rw_cells psegsS m3 AddrPS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rw_cells_transport; [exact SC2| exact MU23| exact WM23|].
      assert (SCB : AddrPS.d_sc_in + 32 <= AddrPS.img_hi) by (vm_compute; congruence).
      cbn; flia2 FB SCB. }
     
    rewrite EWB.
    apply implM_prefix'.
    eapply (sw_stage_ret _ (ac_sp F - S_DS_FRAME) wb (zlength inb) (A1 + 16) (A4 + 16) _ _ lb2 m3 FR fc);
      [ | | | | exact MEMI3| exact L23| exact FAR3| exact SC3|].
    1-2: unfold S_DS_FRAME, ARM_STACK_S, S_V_OFF, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia.
    1: change (Z.of_N (stage_consts_S.scr_cap 0)) with 8192 in INL; clear - INL; unfold zlength in *; lia.
    1: clear - WBR0; lia.
    intros m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4.
    apply evt_done.
     
    assert (HP4 : RMalloc_iface.RHEAP st ((ac_lb F ++ LA3) ++ LBL3) m4).
    { rewrite <- app_assoc. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU34| exact WM34|].
      constructor; [left; cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]. }
    assert (AUX4 : RMallocTree.rauxv_ok m4 (ac_ab F)).
    { eapply RMallocTree.rauxv_ok_frame; [exact AUX3| exact MU34| exact WM34|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]. }
    assert (ERR4 := ltac:(eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34| unfold RERRNO; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia])
             : rw_cells psegsS m4 RERRNO _).
    assert (AEF4 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 d3).
    { destruct AEF3 as (AR & NC & EL & (rest & RL & EXT)). unfold aef_cells.
      split; [eapply rw_cells_transport; [exact AR| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]|].
      exists rest. split; [exact RL|]. eapply rw_cells_transport; [exact EXT| exact MU34| exact WM34|].
      cbn [disjoint_from cells_size csize]; rewrite ?Nat.add_0_r; change (Z.of_nat 4096) with 4096.
      unfold PAEF_EXT; cbn [fst snd]; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia. }
     
    assert (ST4L : stk psegsS m4 (ac_lo F) (ac_sp F - S_DS_FRAME)).
    { destruct (stk_split _ _ _ (ac_sp F - S_DS_FRAME) _ ST3 ltac:(unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia)) as [SL _].
      eapply stk_transport_disjoint; [exact SL| exact MU34| exact WM34| cbn; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]. }
    pose proof (LR_LBL_REL m3 d3 (pws c3) LA3 LBL3 LR3) as LBR3.
    pose proof (vw_sched32 _ WF3) as SCH3. pose proof (vw_alloc_n _ WF3) as AN3. pose proof (vw_cfg _ WF3) as CF3.
    pose proof (di_ids _ DI3) as IDS3.
     
    exact (ib_after_head24S F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC EGP ETP FRM FCAP LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC AL AH PB PLOc FOK IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 FB m2 z14 VA2 PB2 MI2 MU02 WM02 SC2 ST2 EHV2 EAR2 PWS2 MC2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3).
  Qed.

   
  Theorem S_A24_proof : S_A24.S_A24_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof. exact (S_A24_of_core inf_back_coreS). Qed.
End Arm24S.
