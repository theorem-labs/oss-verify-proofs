(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes Mem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface RMallocTree RMalloc_ifaceP RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A24.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 P_aflag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_sites PA_model PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zib_libDUSU LibRepWin_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_hnO USpPres A_closeXP A_closeL PA_supd HookU ZiStmtDU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A24_lbl SU_A24_pts SU_A24_walk SU_A24_aux SU_A24_cl SU_A24_fail SU_A24_tail.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma mf_hook24SU : forall k (d : dstate bptr DslZlibS.zt DslZlibS.zobj) bl n, 0 <= k -> d_pc d <= d_fe d ->
  d_alloc_n d <= n <= d_alloc_n d + k -> mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.    



Lemma lib_frame24SU {rc : runConstT} : forall F st LA LBL (m3 m4 m5 : word -> option byte),
  RMalloc_iface.RHEAP st (ac_lb F ++ LA ++ LBL) m3 -> suactx_ok F ->
  munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 240)] m3 m4 ->
  USpPres.rpres ((ac_lb F ++ LA) ++ LBL) (ac_sp F - SU_DS_FRAME) (ZiStmtDU.ziiX (ac_sp F - SU_DS_FRAME + 128)) m4 m5 ->
  forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m5 (wa a) = m3 (wa a).
Proof.
  intros F st LA LBL m3 m4 m5 HP AOK MU PR a Ha.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  assert (SIMG : AddrUS.img_hi <= ATOP) by (assert (IH : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity); unfold ATOP in *; lia).
  destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]].
  1,2: assert (HbL : In b ((ac_lb F ++ LA) ++ LBL))
         by (rewrite <- app_assoc; apply in_or_app; right; apply in_or_app; first [right; exact Hb| left; apply PA_fr_lib.In_lib_arena; exact Hb]);
       pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(rewrite app_assoc; exact HbL)) as (R1 & R2 & R3 & R4 & R5);
       destruct (PR a ltac:(lia) ltac:(right; right; exists b; split; [exact HbL| exact Hr])) as [E2 _];
       [ intros [X|X]; [unfold ZiStmtDU.ZSTRM_SIZE' in X; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; unfold ATOP in *; lia
                       | pose proof (A_closeXP.hook_X_img a X) as (I1 & I2); lia] | ];
       rewrite E2; apply MU; cbn [outside]; rewrite wa_unsigned by (unfold ATOP in *; lia);
       split; [unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; unfold ATOP in *; lia| exact I].
  assert (S0 : 0 <= AddrUS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S1 : AddrUS.seg2_lo <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S2 : PDSL_STATICS + 88 <= AddrUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S3 : PDSL_STATICS + 88 <= RLIBC) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S4 : PDSL_STATICS + 88 <= RERRNO) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S5 : PDSL_STATICS + 88 <= RSSP_GUARD) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S6 : RGOT_SSP + 8 <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S7 : AddrUS.d_fa_n + AddrUS.dz_fa_n <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S8 : PDSL_STATICS + 88 <= PAEF_BLOCK + 8) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (IH : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity).
  destruct (PR a ltac:(lia)) as [E2 _].
  - right; left. split; [lia|]. unfold RMalloc_iface.ralloc_static. lia.
  - intros [X|X]; [unfold ZiStmtDU.ZSTRM_SIZE' in X; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; unfold ATOP in *; lia|].
    unfold HookU.hook_X in X. lia.
  - rewrite E2. apply MU. cbn [outside]. rewrite wa_unsigned by lia.
    split; [unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; unfold ATOP in *; lia| exact I].
Qed.



Lemma lib_frame_XW24SU {rc : runConstT} : forall F st LA LBL (m3 m8 : word -> option byte) (XW : Z -> Prop),
  RMalloc_iface.RHEAP st (ac_lb F ++ LA ++ LBL) m3 -> suactx_ok F ->
  USpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m3 m8 ->
  forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> ~ XW a -> m8 (wa a) = m3 (wa a).
Proof.
  intros F st LA LBL m3 m8 XW HP AOK PR a Ha NX.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  assert (SIMG : AddrUS.img_hi <= ATOP) by (assert (IH : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity); unfold ATOP in *; lia).
  destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]].
  1,2: assert (HbL : In b (ac_lb F ++ LA ++ LBL))
         by (apply in_or_app; right; apply in_or_app; first [right; exact Hb| left; apply PA_fr_lib.In_lib_arena; exact Hb]);
       pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5);
       destruct (PR a ltac:(lia) ltac:(right; right; exists b; split; [exact HbL| exact Hr])) as [E2 _];
       [ intros [[[X|X]|X]|X];
         [ unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_DS_SAVES_OFF in *; unfold ATOP in *; lia
         | unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; unfold ATOP in *; lia
         | exact (NX X)
         | pose proof (A_closeXP.hook_X_img a X) as (I1 & I2); lia ]
       | exact E2 ].
  assert (S0 : 0 <= AddrUS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S1 : AddrUS.seg2_lo <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S2 : PDSL_STATICS + 88 <= AddrUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S3 : PDSL_STATICS + 88 <= RLIBC) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S4 : PDSL_STATICS + 88 <= RERRNO) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S5 : PDSL_STATICS + 88 <= RSSP_GUARD) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S6 : RGOT_SSP + 8 <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S7 : AddrUS.d_fa_n + AddrUS.dz_fa_n <= PDSL_STATICS) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S8 : PDSL_STATICS + 88 <= PAEF_BLOCK + 8) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (IH : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity).
  destruct (PR a ltac:(lia)) as [E2 _].
  - right; left. split; [lia|]. unfold RMalloc_iface.ralloc_static. lia.
  - intros [[[X|X]|X]|X].
    + unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_DS_SAVES_OFF in *; unfold ATOP in *; lia.
    + unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; unfold ATOP in *; lia.
    + exact (NX X).
    + unfold A_closeXP.hook_XP in X. lia.
  - exact E2.
Qed.

 
Lemma mf_hookt24SU : forall k (d : dstate bptr DslZlibS.zt DslZlibS.zobj) t bl bl' n, 0 <= k -> d_pc d <= d_fe d ->
  d_alloc_n d <= n <= d_alloc_n d + k -> mf k d (sd_blocks (sd_t (sd_alloc_n (sd_blocks d bl) n) t) bl').
Proof. intros k d t bl bl' n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

 
Local Ltac bnd24 h1 h2 h3 h4 h5 h6 := clear - h1 h2 h3 h4 h5 h6; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; unfold ATOP in *; lia.
Local Ltac mod24 h := clear - h; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; Z.div_mod_to_equations; lia.
 
Local Ltac flia_end := repeat match goal with H : _ /\ _ |- _ => destruct H end;
  unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF, SU_DS_SAVES_OFF, stage_consts_r2.STAGE_DEPTHP in *; unfold ATOP in *; lia.
Local Ltac flia h := clear - h; flia_end.
Local Ltac flia2 h h' := clear - h h'; flia_end.
Local Ltac flia3 h h' h'' := clear - h h' h''; flia_end.
 
Local Ltac cfact24 := first [apply Z.leb_le; vm_compute; reflexivity| left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity].



Lemma aef_cells_back24SU {rc : runConstT} : forall (d : dstate bptr DslZlibS.zt DslZlibS.zobj) (m5 m6 m7 : word -> option byte) (SP : Z)
    (LB : list block) (SP' : Z) (X : Z -> Prop),
  aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 d ->
  munch [(SP + 128, SP + 240); (SP + 80, SP + 128)] m5 m6 -> wmono psegsUS m5 m6 -> AddrUS.img_hi <= SP ->
  USpPres.rpres LB SP' X m6 m7 -> (forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> ~ X a) ->
  aef_cells psegsUS PAEF_BLOCK PAEF_EXT m7 d.
Proof.
  intros d m5 m6 m7 SP LB SP' X AEF5 MU56 WM56 SPH PR67 NZIMG.
  assert (SGL : AddrUS.img_lo <= AddrUS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
  destruct AEF5 as (AR & NC & EL & (rest & RL & EXT)). unfold aef_cells.
  assert (T : forall A cs, rw_cells psegsUS m5 A cs -> AddrUS.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrUS.img_hi ->
                (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
                (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
                rw_cells psegsUS m7 A cs).
  { intros A cs RW H1 H2 H3 H4 H5 H6.
    assert (RW6 : rw_cells psegsUS m6 A cs) by (eapply rw_cells_transport; [exact RW| exact MU56| exact WM56| cbn; clear - H1 H2 SPH; lia]).
    eapply USpPres.rpres_rw_cells; [exact PR67| exact RW6| right; left; repeat split; assumption|].
    intros a Ha. apply NZIMG. clear - Ha H1 H2 SGL; lia. }
  split; [apply T; [exact AR| cfact24 ..]|].
  split; [apply T; [exact NC| cfact24 ..]|].
  split; [apply T; [exact EL| cfact24 ..]|].
  exists rest. split; [exact RL|]. apply T; [exact EXT| cfact24 ..].
Qed.



Module C8Lit24SU.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
  Local Open Scope Z_scope.

  Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
  Proof.
    induction n as [|n IH]; intros z.
    - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
    - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
      rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
      assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
      pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
      pose proof (Z.mod_pos_bound (Z.shiftr z 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
      rewrite lor_shiftl8_add by lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
      replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
      rewrite Z.rem_mul_r by lia. reflexivity.
  Qed.

  Lemma rw_cells_C8_lit_eq24SU : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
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
    apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
    rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
  Qed.
End C8Lit24SU.

Section Arm24SU.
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

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.

   
  Hypothesis STAGE : stage_sitePSU_stmt librep hp.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.    
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
   
  Hypothesis LR_LBL_REL : LibRepWin_r2.LR_LBL_REL_stmt librep.
  Hypothesis LR_WIN_GET : LibRepWin_r2.LR_WIN_GET_stmt librep.
  Hypothesis LR_WIN_SET : LibRepWin_r2.LR_WIN_SET_stmt librep.
  Hypothesis ZIB : zib_libDUSU.zib_libDUSU_stmt.    

   
  Hypothesis Z24S : zstepS 24%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_back raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK24S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 24%N.
  Hypothesis BKK24S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 24%N.

   
  Lemma SU_A24_of_core :
    arm_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 24%N ->
    SU_A24.SU_A24_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK24S BKK24S.
    intros CORE. unfold SU_A24.SU_A24_stmt.
    eapply arm_stmtSUxB_of0; [eapply arm_stmtSUx_of; exact CORE| exact BK24S| exact BKK24S].
  Qed.

   
   
   
  

  Lemma a24_headSU : forall (Q : machine_state -> Prop) (SP V lo Din Dwin : Z) (v : vmc) (P : list byte) (m : word -> option byte)
      (y1 y2 : word) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsUS m V v -> u8ro psegsUS m (mv_prog v) P -> mem_inv psegsUS m -> u8_pre V v P ->
    dsl_flag_spec_r2.flag_ok (set_pc v (u8_pc v)) ->
    stk psegsUS m lo SP -> lo + 16 <= SP -> SP <= V -> mv_prog v + mv_prog_len v <= lo ->
    0 < Din < 2^64 -> 0 < Dwin < 2^64 ->
    rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
    AddrUS.img_hi <= lo ->
    (forall (m2 : word -> option byte),
       VAT psegsUS m2 V (dsl_flag_spec_r2.flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegsUS m2 (mv_prog v) P -> mem_inv psegsUS m2 ->
       munch [(V + 16, V + 24); (V + 576, V + 584); (SP - 16, SP)] m m2 -> wmono psegsUS m m2 -> stk psegsUS m2 lo SP ->
       rw_cells psegsUS m2 AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V)
                             (Z_to_bv 64 (Z.land (u8_val v P) 7 + 8)) (Z_to_bv 64 V) (Z_to_bv 64 Din) (Z_to_bv 64 8192)
                             (Z_to_bv 64 2) x14 x15 x16 x17
                             (Z_to_bv 64 (dsl_flag_spec_r2.flag_val (set_pc v (u8_pc v)) P)) (Z_to_bv 64 (u8_val v P))
                             (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m2 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 SU_IB_ENTRY) fc None m (seg_rom psegsUS)).
  Proof using.
    intros until x31. intros VA PB MI PRE FOK ST LO16 SPV PLO DIN DWIN SC IMG K.
    assert (SCB : AddrUS.d_sc_in + 32 <= AddrUS.img_hi) by (vm_compute; congruence).
    apply sw_head.
    eapply evt_cut.
    { exact (dsl_u8_spec V v P m F fc (Z_to_bv 64 SU_IB_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 VA PB MI PRE). }
    cbv beta. intros ms1 (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & VA1 & PB1).
    rewrite (ret_pc_even SU_IB_RET_U8) by (unfold SU_IB_RET_U8; vm_compute; first [split; congruence| reflexivity]).
    apply sw_u8_ret.
    assert (ST1 : stk psegsUS m1 lo SP) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    eapply evt_cut.
    { exact (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 SP V (set_pc v (u8_pc v)) P lo m1 F fc (Z_to_bv 64 SU_IB_RET_FLAG)
               x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 z11 z12 z13 x14 x15 x16 x17 x18 (Z_to_bv 64 (u8_val v P)) x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               VA1 PB1 MI1 (u8_pre_next V v P PRE) FOK ST1 LO16 SPV PLO). }
    cbv beta. intros ms2 (w1 & w11 & w12 & w13 & m2 & -> & MU2 & WM2 & MI2 & VA2 & PB2 & ST2).
    rewrite (ret_pc_even SU_IB_RET_FLAG) by (unfold SU_IB_RET_FLAG; vm_compute; first [split; congruence| reflexivity]).
    assert (SC1 : rw_cells psegsUS m1 AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)]).
    { eapply rw_cells_transport; [exact SC| exact MU1| exact WM1|]. cbn. lia. }
    assert (SC2 : rw_cells psegsUS m2 AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)]).
    { eapply rw_cells_transport; [exact SC1| exact MU2| exact WM2|]. cbn. lia. }
    eapply sw_flag_ret; [exact (u8_val_range v P)| exact DIN| exact DWIN| exact MI2| exact SC2|].
    apply (K m2); [exact VA2| exact PB2| exact MI2| | eapply wmono_trans; [exact WM1| exact WM2]| exact ST2| exact SC2].
    eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2].
    unfold sub_fp. cbn [outside]. intros x Hx. tauto.
  Qed.


  

  Lemma inf_back_coreSU_end :
    forall (F : actxSU)
      (d : dstate bptr zt zobj)
      (st : PState)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (sv : list word)
      (m : mem)
      (AOK : suactx_ok F)
      (c : vmc)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (LBL : list block)
      (C6B : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (P : list byte := to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZ : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      (lb0 : list byte)
      (lb3 : list byte)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (b : Z)
      (d1 : dstate bptr zt zobj)
      (EU1 : u8D d = (b, d1))
      (UB1 : b = u8_val c P)
      (c1 : vmc := set_pc c (u8_pc c))
      (MF1 : mf 0 d d1)
      (BR : 0 <= b < 256)
      (K1P : d_prog d1 = d_prog d)
      (PC1 : d_pc d1 <= d_fe d1)
      (kf : bool)
      (d2 : dstate bptr zt zobj)
      (EFL : flagD d1 = (kf, d2))
      (KFV : Z.b2z kf = flag_val c1 P)
      (MF2 : mf 0 d1 d2)
      (E2P : d_prog d2 = d_prog d)
      (E2C : d_cfg d2 = d_cfg d)
      (E2F : d_fe d2 = d_fe d)
      (E2H : d_h d2 = d_h d)
      (E2T : d_t d2 = d_t d)
      (E2A : d_arena d2 = d_arena d)
      (E2B : d_blocks d2 = d_blocks d)
      (E2S : d_sched32 d2 = d_sched32 d)
      (E2N : d_alloc_n d2 = d_alloc_n d)
      (E2OB : d_out_bytes d2 = d_out_bytes d)
      (E2OW : d_out_written d2 = d_out_written d)
      (E2DG : d_digest d2 = d_digest d)
      (E2TE : d_terse d2 = d_terse d)
      (ZIO : zt_in_ok (d_t d) = true)
      (ZOO : zt_out_ok (d_t d) = true)
      (ZDO : zt_dict_ok (d_t d) = true)
      (ZWO : zt_win_ok (d_t d) = true)
      (A1 : Z)
      (A4 : Z)
      (wb : Z := 8 + Z.of_N (Z.to_N b mod 8))
      (WBR0 : 8 <= wb <= 15)
      (EWB : Z.land (u8_val c P) 7 + 8 = wb)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (E3 : mv_pc c = d_pc d)
      (E4 : mv_op_off c = d_op_off d)
      (E5 : mv_frame_end c = d_fe d)
      (Erest : mv_cfg c = ac_cfg F /\ mv_cfg_len c = zlength (d_cfg d) /\ mv_repeats c = d_repeats d /\ mv_terse c = zb (d_terse d) /\ mv_step_max c = d_step_max d /\ mv_budget c = d_budget d /\ mv_steps c = d_steps d /\ mv_n_ok c = d_n_ok d /\ mv_n_liberr c = d_n_liberr d /\ mv_n_skip c = d_n_skip d /\ mv_saw_liberr c = zb (d_saw_liberr d) /\ mv_last_rc c = d_last_rc d /\ mv_n_chk c = d_n_chk d /\ mv_n_fail c = d_n_fail d /\ mv_failed c = zb (d_failed d) /\ mv_alloc_base c = d_alloc_base d /\ mv_out_bytes c = d_out_bytes d /\ mv_out_written c = d_out_written d /\ mv_digest c = d_digest d /\ mv_rng c = d_rng d /\ mv_live c = d_live d /\ hs_rel hp (d_h d) (mv_h c) /\ mv_bits c = d_bits d /\ mv_nbits c = d_nbits d)
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (AAB : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (PLOc : mv_prog c + mv_prog_len c <= ac_lo F)
      (B11 : 0 < A1)
      (B12 : A1 mod 16 = 0)
      (B13 : 0 <= 8208)
      (B14 : A1 + 8208 <= ATOP)
      (B15 : A1 + 8208 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= A1)
      (B41 : 0 < A4)
      (B42 : A4 mod 16 = 0)
      (B43 : 0 <= 32784)
      (B44 : A4 + 32784 <= ATOP)
      (B45 : A4 + 32784 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= A4)
      (IMG : (addr! AddrUS.seg3_hi) <= ac_lo F)
      (m2 : mem)
      (DST2 : d_steps d2 = d_steps d)
      (PRA2 : presSU F (winArmSU F) m m2)
      (inb : list Z)
      (d3 : dstate bptr zt zobj)
      (m3 : mem)
      (c3 : vmc)
      (MF23 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (INL : zlength inb <= 8192)
      (INB3 : Forall (fun b : Z => 0 <= b < 256) inb)
      (PR23 : presSU F (winVSU F) m2 m3)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (CH3 : arena_chain psegsUS m3 (mv_arena c3) (d_arena d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (C6B3 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtSU.sys_cells m3 (zt_sys (d_t d3)))
      (SB3 : sbufs_cellsSU m3)
      (GZ3 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
      (ASTR3 : astr_okSU m3)    
      (m4 : mem)
      (MU34 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 240)] m3 m4)
      (WM34 : wmono psegsUS m3 m4)
      (LBR3 : LibBlkMap.lbl_rel (d_blocks d3) LBL3)
      (SCH3 : 0 <= d_sched32 d3 < 2 ^ 32)
      (AN3 : 0 <= d_alloc_n d3 < 2 ^ 31)
      (CF3 : Forall (fun b : Z => 0 <= b < 256) (d_cfg d3))
      (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3))
      (ist : inflate_state)
      (z1 : zstrm)
      (st4 : PState)
      (FR4 : bvmap 5 word)
      (m5 : mem)
      (i0 : N)
      (p0 : bptr)
      (n0 : Z)
      (blk0 : block)
      (n4 : Z)
      (d4 : dstate bptr zt zobj := sd_alloc_n (sd_blocks d3 ((i0, (p0, n0)) :: d_blocks d3)) n4)
      (EN4 : n4 = d_alloc_n d4)
      (AN4 : d_alloc_n d3 <= n4 <= d_alloc_n d3 + ZiStmtDU.ZI_TICKS)
      (NBI : forall b : N, In b [(i0, (p0, n0)).1] -> d_alloc_n d3 <= Z.of_N b < n4)
      (EP0 : blk_id blk0 = p0)
      (EN0 : blk_size blk0 = n0)
      (LB5 : list block := (ac_lb F ++ LA3) ++ blk0 :: LBL3)
      (HP5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st4 LB5 m5)
      (CB5 : Malloc.c_brk (Malloc.s_ctx (ps_m st4)) <> Malloc.BrkUntried)
      (SO5 : ps_so st4 = ps_so st)
      (AEF5 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 d4)
      (PR45 : USpPres.rpres ((ac_lb F ++ LA3) ++ LBL3) (ac_sp F - SU_DS_FRAME) (zib_libDUSU.zbiX (ac_sp F - SU_DS_FRAME + 128)) m4 m5)
      (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31)
      (EI0 : i0 = is_self_blk ist)
      (WS4 : 0 < is_wsize ist <= zib_libDUSU.WIN_U)
      (WN4 : is_wnext ist = 0)
      (SN4 : is_sane ist = 1)
      (S : Z)
      (j1 : list byte)
      (j2 : list byte)
      (L5 : N -> option block := LibBlkMap.bmap ((i0, (p0, n0)) :: d_blocks d3) (blk0 :: LBL3))
      (IHI : (addr! AddrUS.seg3_hi) < 2 ^ 40)
      (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c3)
      (SVS : Z.of_nat (cells_size (map C8 sv)) = 104)
      (L05 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 80 lb0])
      (L35 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 240) [CB 8 lb3])
      (SAV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (SCI : (addr! AddrUS.seg2_lo) <= (addr! AddrUS.d_sc_in) /\ (addr! AddrUS.d_sc_in) + 32 <= (addr! AddrUS.seg3_hi) /\ ((addr! AddrUS.d_sc_in) + 32 <= RLIBC \/ RCTX + 928 <= (addr! AddrUS.d_sc_in)) /\ ((addr! AddrUS.d_sc_in) + 32 <= RERRNO \/ RERRNO + 4 <= (addr! AddrUS.d_sc_in)) /\ ((addr! AddrUS.d_sc_in) + 32 <= RSSP_GUARD \/ RSSP_GUARD + 8 <= (addr! AddrUS.d_sc_in)) /\ ((addr! AddrUS.d_sc_in) + 32 <= RGOT_SSP \/ RGOT_SSP + 8 <= (addr! AddrUS.d_sc_in)))
      (SCH : (PAEF_BLOCK + 12 <= (addr! AddrUS.d_sc_in) \/ (addr! AddrUS.d_sc_in) + 32 <= PAEF_BLOCK + 8) /\ ((addr! AddrUS.d_fa_n) + 4 <= (addr! AddrUS.d_sc_in) \/ (addr! AddrUS.d_sc_in) + 32 <= (addr! AddrUS.d_fa_n)))
      (E3P : d_prog d3 = d_prog d2)
      (E3C : d_cfg d3 = d_cfg d2)
      (E3F : d_fe d3 = d_fe d2)
      (E3H : d_h d3 = d_h d2)
      (E3T : d_t d3 = d_t d2)
      (E3A : d_arena d3 = d_arena d2)
      (E3B : d_blocks d3 = d_blocks d2)
      (E3S : d_sched32 d3 = d_sched32 d2)
      (E3N : d_alloc_n d3 = d_alloc_n d2)
      (E3OB : d_out_bytes d3 = d_out_bytes d2)
      (E3OW : d_out_written d3 = d_out_written d2)
      (E3DG : d_digest d3 = d_digest d2)
      (E3TE : d_terse d3 = d_terse d2)
      (PC3a : d_pc d2 <= d_pc d3 <= d_fe d2)
      (FE3a : d_fe d3 = d_fe d2)
      (WB5 : is_window_blk ist = None)
      (I0F : d_alloc_n d3 <= Z.of_N i0 < n4)
      (L5I : L5 (is_self_blk ist) = Some blk0)
      (SZ0 : S + zib_libDUSU.ISTATE_SIZE <= blk_addr blk0 + blk_size blk0)
      (ES0 : S = blk_addr blk0 + HookHdrU.HOOK_HDR)
      (R01 : 0 < blk_addr blk0)
      (R02 : blk_addr blk0 mod 16 = 0)
      (R03 : 0 <= blk_size blk0)
      (R04 : blk_addr blk0 + blk_size blk0 <= ATOP)
      (R05 : blk_addr blk0 + blk_size blk0 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= blk_addr blk0)
      (L3SUB : forall b : block, In b (ac_lb F ++ LA3 ++ LBL3) -> In b LB5)
      (LA03 : list block)
      (q1 : bptr)
      (q2 : bptr)
      (q3 : bptr)
      (q4 : bptr)
      (B2' : Z)
      (B3' : Z)
      (INW3 : In (q4, A4, 32784) (ac_lb F ++ LA3 ++ LBL3))
      (ELA3 : LA3 = LA03 ++ [(q4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (q1, A1, 8208)])
      (W32 : A4 mod 16 = 0)
      (W31 : 0 < A4)
      (W33 : 0 <= 32784)
      (W35 : A4 + 32784 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= A4)
      (W34 : A4 + 32784 <= ATOP)
      (I32 : A1 mod 16 = 0)
      (I31 : 0 < A1)
      (I33 : 0 <= 8208)
      (I35 : A1 + 8208 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= A1)
      (I34 : A1 + 8208 <= ATOP)
      (EB1 : A1 + 16 = A1 + 16)
      (EB4 : A4 + 16 = A4 + 16)
      (WINL4 : arr_len (zt_win (d_t d3)) = Z.of_N SC_WIN)
      (WINB4 : forall j : Z, 0 <= arr_get (zt_win (d_t d3)) j < 256)
      (oc0 : ZArmsGen.ib_outst := {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |})
      (bytes : list Z := if kf then inb else [])
      (res : InfBack.ib_result := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))
      (ERES : (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) false inb (true, inb) oc0 (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) true [] (false, inb) oc0 (zlength inb)) = res)
      (d5 : dstate bptr zt zobj := sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res)))
      (LJ1 : length j1 = 56%nat)
      (WBR : 8 <= wb <= 15)
      (INR : 0 <= zlength inb < 2 ^ 32)
      (PREV : flag_val c1 P = 0 \/ flag_val c1 P = 1)
      (DIN : 0 <= A1 + 16 < 2 ^ 64)
      (m6 : mem)
      (MU56 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 240); (ac_sp F - SU_DS_FRAME + 80, ac_sp F - SU_DS_FRAME + 128)] m5 m6)
      (WM56 : wmono psegsUS m5 m6)
      (AP0 : forall b : block, In b (ac_lb F ++ LA3 ++ LBL3) -> blk_addr b + blk_size b <= blk_addr blk0 \/ blk_addr blk0 + blk_size blk0 <= blk_addr b)
      (URR : (addr! AddrUS.seg2_lo) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= (addr! AddrUS.seg3_hi) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= RLIBC \/ RCTX + 928 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= RERRNO \/ RERRNO + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= RSSP_GUARD \/ RSSP_GUARD + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= RGOT_SSP \/ RGOT_SSP + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= PAEF_BLOCK + 8 \/ PAEF_BLOCK + 12 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI <= (addr! AddrUS.d_fa_n) \/ (addr! AddrUS.d_fa_n) + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO))
      (PRE6 : flag_val c1 P = (if kf then 1 else 0))
      (NZB : forall a : Z, A1 + 16 <= a < A1 + 8208 -> ~ zib_libDUSU.zbX L5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (A4 + 16) ist a)
      (NZIN : forall a : Z, A1 + 16 <= a < A1 + 16 + zlength inb -> ~ zib_libDUSU.zbX L5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (A4 + 16) ist a)
      (errv6 : word := Z_to_bv 64 (zt_errno (d_t d3))),
    forall ms' : machine_state, (fun ms'0 : machine_state => exists (t0'0 t1'0 t2'0 a8 a9 a10 a11 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (fc' : bv 32) (m' : mem) (j1' j2' : list byte), ms'0 = MS (mkR (Z_to_bv 64 SU_IB_RET_BACK) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0'0 t1'0 t2'0 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 wb) (Z_to_bv 64 (InfBack.ibr_rc (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb))))) a8 a9 a10 a11 a5'0 a6'0 a7'0 (Z_to_bv 64 (flag_val c1 P)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 PDSL_STATICS) s5 s6 s7 s8 s9 s10 s11 t3'0 t4'0 t5'0 t6'0) FR4 (ret_pc (Z_to_bv 64 SU_IB_RET_BACK)) fc' None m' (seg_rom psegsUS) /\ frm0 fc' /\ - 2 ^ 31 <= InfBack.ibr_rc (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb))) < 2 ^ 31 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st4 LB5 m' /\ rw_cells psegsUS m' RERRNO [C4 errv6] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m' (ac_ab F) /\ mem_inv psegsUS m' /\ stk psegsUS m' (ac_lo F) (bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME))) /\ USpPres.rpres LB5 (bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME))) (zib_libDUSU.zbX L5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (A4 + 16) ist) m6 m' /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) (zib_libDUSU.zstrm_back_cells j1' S j2') /\ rw_cells psegsUS m' (A4 + 16) [CB (Z.to_nat zib_libDUSU.WIN_U) (to_bytes (arr_slice (InfBack.ibr_win (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))) 0 zib_libDUSU.WIN_U))] /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 80) (zib_libDUSU.ibctx_cells (A1 + 16) (InfBack.ibr_ins (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))) (InfBack.ibr_outs (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))) (Z_to_bv 64 0)) /\ zib_libDUSU.ibout_rng (InfBack.ibr_outs (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))) /\ arr_len (InfBack.ibr_win (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))) = zib_libDUSU.WIN_U /\ forall j : Z, 0 <= arr_get (InfBack.ibr_win (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb)))) j < 256) ms' -> implM psegsUS ((' (_, rce) <- ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) z1);; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ wb ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (zlength inb) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if kf then 1 else 0) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc res) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl);;; znote ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl);;; ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)) d5) st4 (arm_postSU librep hp F 24 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'.
  Proof using LR_FA_READY LR_FRAME LR_FRAME_S LR_LBL_REL LR_VM LR_WIN_GET LR_WIN_SET NOTE STAGE TW Z24S ZIB.
    intros F d st s5 s6 s7 s8 s9 s10 s11 sv m AOK c NB0 LSV LBL C6B P IB1 IB2 IB3 GZ lb0 lb3 RM1 RM2 RM3 b d1 EU1 UB1 c1 MF1 BR K1P PC1 kf d2 EFL KFV MF2 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO A1 A4 wb WBR0 EWB PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 PKC PLOc B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 IMG m2 DST2 PRA2 inb d3 m3 c3 MF23 DI3 INL INB3 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 SYS3 SB3 GZ3 ASTR3 m4 MU34 WM34 LBR3 SCH3 AN3 CF3 IDS3 ist z1 st4 FR4 m5 i0 p0 n0 blk0 n4 d4 EN4 AN4 NBI EP0 EN0 LB5 HP5 CB5 SO5 AEF5 PR45 RCR EI0 WS4 WN4 SN4 S j1 j2 L5 IHI V5 SVS L05 L35 SAV5 SCI SCH E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE PC3a FE3a WB5 I0F L5I SZ0 ES0 R01 R02 R03 R04 R05 L3SUB LA03 q1 q2 q3 q4 B2' B3' INW3 ELA3 W32 W31 W33 W35 W34 I32 I31 I33 I35 I34 EB1 EB4 WINL4 WINB4 oc0 bytes res ERES d5 LJ1 WBR INR PREV DIN m6 MU56 WM56 AP0 URR PRE6 NZB NZIN errv6.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    pose proof (conj AL (conj AH (conj CE (conj ALO (conj AAB (conj AB47 (conj B11 (conj B12 (conj B13 (conj B14 (conj B15 (conj B41 (conj B42 (conj B43 (conj B44 B45))))))))))))))) as FB.
    cbv beta. intros ms7 PO7.
    change (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb))) with res in PO7.
    destruct PO7 as (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u3 & u4 & u5 & u6 & fc7 & m7 & j1' & j2' & -> & FRM7 & RCR7
                     & HP7 & ERR7 & AUX7 & MI7 & ST7 & PR67 & ZS7 & WIN7 & CTX7 & OUT7 & WL7 & WG7).
    rewrite unsigned_lit in ST7, PR67 by (bnd24 AL AH CE ALO AAB AB47).
    rewrite (ret_pc_even SU_IB_RET_BACK) by (unfold SU_IB_RET_BACK; vm_compute; first [split; congruence| reflexivity]).
     
    apply implM_prefix'.
    eapply (sw_back_ret _ (ac_sp F - SU_DS_FRAME) m7 FR4 fc7); [bnd24 AL AH CE ALO AAB AB47| bnd24 AL AH CE ALO AAB AB47|].
    apply evt_done.
     
    assert (NZIMG : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> ~ zib_libDUSU.zbX L5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (A4 + 16) ist a).
    { intros a Ha [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa.
        clear - Ha Xb IHI CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. unfold ATOP in *. lia.
      - unfold zib_libDUSU.IBC_SIZE in Xa. clear - Ha Xa IHI CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. unfold ATOP in *. lia.
      - replace zib_libDUSU.WIN_U with 32768 in Xa by reflexivity. clear - Ha Xa W35. lia.
      - rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. clear - Ha Rq R05. lia. }
    assert (AEF7 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m7 d5)
      by (exact (aef_cells_back24SU d5 m5 m6 m7 (ac_sp F - SU_DS_FRAME) _ _ _ AEF5 MU56 WM56 ltac:(assert (IH2 := IHI); bnd24 AL AH CE ALO AAB IH2) PR67 NZIMG)).
    assert (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist) by reflexivity.
    assert (LBR0 : lb_remove (blk_id blk0) (blk0 :: LBL3) = LBL3).
    { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_closeL.lb_remove_hitC. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_closeL.lb_remove_notinC.
      intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5. clear - ND5 Hin.
      subst LB5. rewrite map_app in ND5. cbn [map] in ND5. apply NoDup_remove_2 in ND5. apply ND5. apply in_or_app. right. exact Hin. }
     
    eapply implMD_bind.
    { eapply (zib_libDUSU.zib_end _ ZIB) with (LB := ac_lb F ++ LA3) (LBL := blk0 :: LBL3) (lo := ac_lo F) (ab := ac_ab F) (errv := errv6)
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
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; unfold ZiStmtDU.ZI_STACK_U; bnd24 AL AH CE ALO AAB AB47.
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
      - unfold ZiStmtDU.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDU.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47. }
    cbv beta. intros [z8 rce] d8 st8 ms8 PO8. cbv beta iota in PO8. cbv beta iota.
    destruct PO8 as (v0 & v1 & v2 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v3 & v4 & v5 & v6 & fc8 & m8 & -> & FRM8 & RCE & ED8 & LBR8
                     & HP8 & CB8 & SO8 & AEF8 & MI8 & ST8 & ERR8 & AUX8 & ZS8 & PR78).
    rewrite ESB in ED8, LBR8. change (d_blocks d5) with ((i0, (p0, n0)) :: d_blocks d3) in ED8, LBR8.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove] in ED8, LBR8. rewrite <- EI0, N.eqb_refl in ED8, LBR8. subst d8 rce.
    rewrite LBR0 in HP8, PR78. rewrite unsigned_lit in ST8, PR78 by (bnd24 AL AH CE ALO AAB AB47).
    set (d8 := sd_blocks d5 (d_blocks d3)) in *.
    rewrite (ret_pc_even SU_IB_RET_END) by (unfold SU_IB_RET_END; vm_compute; first [split; congruence| reflexivity]).
    assert (SGL : AddrUS.img_lo <= AddrUS.seg2_lo) by (apply Z.leb_le; vm_compute; reflexivity).
     
    assert (T8 : forall A cs, rw_cells psegsUS m5 A cs -> ac_sp F - SU_DS_FRAME <= A ->
                   (A + Z.of_nat (cells_size cs) <= ac_sp F - SU_DS_FRAME + 80 \/ ac_sp F - SU_DS_FRAME + 240 <= A) ->
                   rw_cells psegsUS m8 A cs).
    { intros A cs H HA HZ.
      assert (H6 : rw_cells psegsUS m6 A cs) by (eapply rw_cells_transport; [exact H| exact MU56| exact WM56| cbn; clear - HZ; lia]).
      assert (H7 : rw_cells psegsUS m7 A cs).
      { eapply USpPres.rpres_rw_cells; [exact PR67| exact H6| left; exact HA|].
        intros a Ha [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
        - assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa. clear - Ha Xb HZ. lia.
        - unfold zib_libDUSU.IBC_SIZE in Xa. clear - Ha Xa HZ. lia.
        - replace zib_libDUSU.WIN_U with 32768 in Xa by reflexivity. clear - Ha Xa HA W34 CE ALO AL AH.
          unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. unfold ATOP in *. lia.
        - rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-.
          clear - Ha Rq HA R04 CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. unfold ATOP in *. lia. }
      eapply USpPres.rpres_rw_cells; [exact PR78| exact H7| left; exact HA|].
      intros a Ha Xa. assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa. clear - Ha Xb HZ. lia. }
    assert (L08 := T8 _ _ L05 ltac:(apply Z.le_refl) ltac:(left; cbn [cells_size csize]; clear - F; lia)).
    assert (L38 := T8 _ _ L35 ltac:(clear - F; lia) ltac:(right; clear - F; lia)).
    assert (SAV8 := T8 _ _ SAV5 ltac:(unfold SU_DS_SAVES_OFF; clear - F; lia) ltac:(right; unfold SU_DS_SAVES_OFF; clear - F; lia)).
    assert (V8 : VAT psegsUS m8 (ac_sp F + SU_V_OFF) c3)
      by (unfold VAT; apply T8; [exact V5| unfold SU_V_OFF, SU_DS_FRAME in *; clear - F; lia| right; unfold SU_V_OFF, SU_DS_FRAME in *; clear - F; lia]).
    assert (CTX8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + 80) (zib_libDUSU.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))).
    { eapply USpPres.rpres_rw_cells; [exact PR78| exact CTX7| left; clear - F; lia|].
      intros a Ha Xa. assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa.
      unfold zib_libDUSU.ibctx_cells in Ha. cbn [cells_size csize] in Ha. clear - Ha Xb. lia. }
    assert (WSZ8 : Z.of_nat (cells_size [CB (Z.to_nat zib_libDUSU.WIN_U) (to_bytes (arr_slice (InfBack.ibr_win res) 0 zib_libDUSU.WIN_U))]) = 32768)
      by (cbn [cells_size csize]; rewrite Nat.add_0_r; reflexivity).
    assert (WIN8 : rw_cells psegsUS m8 (A4 + 16) [CB (Z.to_nat zib_libDUSU.WIN_U) (to_bytes (arr_slice (InfBack.ibr_win res) 0 zib_libDUSU.WIN_U))]).
    { eapply USpPres.rpres_rw_cells; [exact PR78| exact WIN7| right; right; exists (q4, A4, 32784); split; [rewrite <- app_assoc; exact INW3|]|].
      - rewrite WSZ8. cbn [blk_addr blk_size fst snd]. clear - W31. lia.
      - intros a Ha Xa. rewrite WSZ8 in Ha. assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa.
        clear - Ha Xb W34 CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. unfold ATOP in *. lia. }
     
    assert (STK8 : stk psegsUS m8 (ac_lo F) (ac_sp F)).
    { assert (KS0 : stk psegsUS m8 (ac_sp F - SU_DS_FRAME) ((ac_sp F - SU_DS_FRAME) + 80))
        by (pose proof (stk_of_rw_cells _ _ _ _ L08) as KK; cbn [cells_size csize] in KK; exact KK).
      assert (KS1 : stk psegsUS m8 ((ac_sp F - SU_DS_FRAME) + 80) ((ac_sp F - SU_DS_FRAME) + 128)).
      { pose proof (stk_of_rw_cells _ _ _ _ CTX8) as KK.
        assert (E : Z.of_nat (cells_size (zib_libDUSU.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))) = 48)
          by (unfold zib_libDUSU.ibctx_cells; cbn [cells_size csize]; reflexivity).
        rewrite E in KK. replace (ac_sp F - SU_DS_FRAME + 80 + 48) with (ac_sp F - SU_DS_FRAME + 128) in KK by (clear - F; lia). exact KK. }
      assert (KS2 : stk psegsUS m8 ((ac_sp F - SU_DS_FRAME) + 128) ((ac_sp F - SU_DS_FRAME) + 240)).
      { pose proof (stk_of_rw_cells _ _ _ _ ZS8) as KK.
        assert (E : Z.of_nat (cells_size (zib_libDUSU.zstrm_back_cells j1' 0 j2')) = 112) by (unfold zib_libDUSU.zstrm_back_cells; cbn [cells_size csize]; reflexivity).
        rewrite E in KK. replace (ac_sp F - SU_DS_FRAME + 128 + 112) with (ac_sp F - SU_DS_FRAME + 240) in KK by (clear - F; lia). exact KK. }
      assert (KS3 : stk psegsUS m8 ((ac_sp F - SU_DS_FRAME) + 240) ((ac_sp F - SU_DS_FRAME) + 248))
        by (pose proof (stk_of_rw_cells _ _ _ _ L38) as KK; cbn [cells_size csize] in KK; replace (ac_sp F - SU_DS_FRAME + 240 + Z.of_nat (8 + 0)) with (ac_sp F - SU_DS_FRAME + 248) in KK by (clear - F; lia); exact KK).
      assert (KS4 : stk psegsUS m8 ((ac_sp F - SU_DS_FRAME) + 248) (ac_sp F)).
      { pose proof (stk_of_rw_cells _ _ _ _ SAV8) as KK. rewrite SVS in KK. unfold SU_DS_SAVES_OFF in KK.
        replace (ac_sp F - SU_DS_FRAME + 248 + 104) with (ac_sp F) in KK by (unfold SU_DS_FRAME; clear - F; lia). exact KK. }
      eapply stk_merge; [exact ST8| | bnd24 AL AH CE ALO AAB AB47].
      eapply stk_merge; [exact KS0| | unfold SU_DS_FRAME in *; clear - F; lia].
      eapply stk_merge; [exact KS1| | unfold SU_DS_FRAME in *; clear - F; lia].
      eapply stk_merge; [exact KS2| | unfold SU_DS_FRAME in *; clear - F; lia].
      eapply stk_merge; [exact KS3| exact KS4| unfold SU_DS_FRAME in *; clear - F; lia]. }
     
    set (XW := fun a => A4 + 16 <= a < A4 + 16 + 32768).
    assert (XDOMW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_supd.libdom LA3 LBL3 XW).
    { intros a Xa. right. exists (q4, A4, 32784). split; [rewrite ELA3; apply lib_arena_win24SU| cbn [blk_addr blk_size fst snd]; subst XW; cbv beta in Xa; clear - Xa; lia]. }
    assert (PR34 : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m3 m4).
    { eapply (USpPres.rpres_of_munch st (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m3 m4);
        [exact HP3| exact MU34| exact WM34| | exact CE| clear - AL CE IHI; lia].
      constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *;
                    clear - ALO Ha; lia| constructor]. }
    assert (PR45w : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m4 m5).
    { eapply USpPres.rpres_weaken; [exact PR45| apply Z.le_refl| intros bk Hbk; rewrite <- app_assoc; exact Hbk|].
      intros a Xa. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa.
      destruct Xa as [Xa|Xa]; [left; left; left; unfold ZiStmtDU.ZSTRM_SIZE', SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *;
                               clear - ALO Xa; lia| right; exact Xa]. }
    assert (PR56w : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m5 m6).
    { eapply USpPres.rpres_weaken; [| apply Z.le_refl| exact L3SUB| intros a Xa; exact Xa].
      eapply (USpPres.rpres_of_munch st4 LB5 (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m5 m6); [exact HP5| exact MU56| exact WM56| | exact CE| clear - AL CE IHI; lia].
      constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - ALO Ha; lia|].
      constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - ALO Ha; lia| constructor]. }
    assert (PR67w : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m6 m7).
    { intros a Ha HC NX. apply PR67; [exact Ha| |].
      - destruct HC as [HC|[HC|(b0 & Hb0 & Hr0)]]; [left; exact HC| right; left; exact HC| right; right; exists b0; split; [apply L3SUB; exact Hb0| exact Hr0]].
      - intros [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
        + apply NX. left; left; left. assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa.
          clear - Xb ALO. unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia.
        + apply NX. left; left; left. unfold zib_libDUSU.IBC_SIZE in Xa. clear - Xa ALO. unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia.
        + apply NX. left; right. replace zib_libDUSU.WIN_U with 32768 in Xa by reflexivity. exact Xa.
        + rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-.
          destruct HC as [HC|[[HC1 HC2]|(b0 & Hb0 & Hr0)]].
          * clear - HC Rq R04 CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. unfold ATOP in *. lia.
          * clear - HC1 Rq R05 SGL. lia.
          * pose proof (AP0 b0 Hb0) as APb. clear - Hr0 Rq APb. lia. }
    assert (PR78w : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m7 m8).
    { eapply USpPres.rpres_weaken; [exact PR78| apply Z.le_refl| intros b0 Hb0; rewrite app_assoc in Hb0; exact Hb0|].
      intros a Xa. left; left; left. assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa.
      clear - Xb ALO. unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia. }
    assert (PR38 : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XW) m3 m8).
    { eapply USpPres.rpres_trans; [exact PR34|]. eapply USpPres.rpres_trans; [exact PR45w|].
      eapply USpPres.rpres_trans; [exact PR56w|]. eapply USpPres.rpres_trans; [exact PR67w| exact PR78w]. }
     
    assert (LR8 : librep m8 d8 (pws c3) LA3 LBL3).
    { eapply (LR_VM m8 (sd_t d3 (zt_set_win (d_t d3) (InfBack.ibr_win res))) d8); [| reflexivity| reflexivity| reflexivity| reflexivity].
      eapply (LR_WIN_SET st (ac_lb F) m3 m8 d3 (pws c3) LA3 LBL3 LA03 q4 A4 _ _ _ (InfBack.ibr_win res));
        [ exact LR3 | exact HP3 | exact ELA3 | eapply arena_chain_blocks_of; exact CH3 | | exact WIN8 | exact WL7 | exact WG7 ].
      intros a Ha NW. apply (lib_frame_XW24SU F st LA3 LBL3 m3 m8 XW HP3 AOK PR38 a Ha).
      subst XW. cbv beta. change (Z.of_N SC_WIN) with 32768 in NW. exact NW. }
    assert (DI8 : dinv d8).
    { apply dinv_hookw24SU; [exact DI3| eapply ids_ok_mono; [exact IDS3| clear - AN4; lia]| clear - AN4 E3N E2N RM2; unfold ZiStmtDU.ZI_TICKS, ARM_TICKS_MAX in *; lia]. }
    assert (MF38 : mf 1 d3 d8)
      by (apply mf_hookt24SU; [clear - F; lia| clear - PC3a FE3a; lia| clear - AN4; unfold ZiStmtDU.ZI_TICKS in *; lia]).
     
    assert (MC8 : MemInvSUc librep hp F d8 st8 m8 c3).
    { eapply (minvc_close_ibXW24 librep hp F d3 d8 st st8 m3 m8 XW c3 c3 LA3 LBL3 LBL3 LBL3 (ac_sp F - SU_DS_FRAME)).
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
      - first [exact GZ3| split; [exact GZ3| exact ASTR3]]. }
     
    assert (PRA8 : presSU F (winArmSU F) m m8).
    { eapply presSU_trans24.
      - exact PRA2.
      - eapply presSU_trans24; [eapply presSU_weaken24; [intros a W; left; exact W| exact PR23]|].
        exact (A_closeXP.presSU_supdX F st LA3 LBL3 LBL3 XW m3 m8 HP3 AOK PR38 XDOMW). }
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
    eapply (inf_back_tailSU librep hp LR_FRAME LR_VM NOTE TW F d d8 st8 m m8 c3 sv lb0 lb3 (zib_libDUSU.zstrm_back_cells j1' 0 j2') (0 + 0 + 0 + 1)).
    - exact AOK.
    - exact MC8.
    - exact MI8.
    - exact SAV8.
    - exact LSV.
    - exact L08.
    - exact CTX8.
    - exact ZS8.
    - unfold zib_libDUSU.zstrm_back_cells; cbn [cells_size csize]; reflexivity.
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

  

  Lemma inf_back_coreSU_mid :
    forall (F : actxSU)
      (d : dstate bptr zt zobj)
      (st : PState)
      (ra : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : suactx_ok F)
      (c : vmc)
      (MI : MemInvSUc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (SAV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (EGP : gp = Z_to_bv 64 (ac_gp F))
      (ETP : tp = Z_to_bv 64 RATP)
      (FRM : frm0 fc)
      (GZR : gz_roomSU d)
      (LA : list block)
      (LBL : list block)
      (V : VAT psegsUS m (ac_sp F + SU_V_OFF) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegsUS m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_ok m d LA)
      (HP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (C6B : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (LR : librep m d (pws c) LA LBL)
      (AEF : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d)
      (SO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.stdout_file m (ps_so st))
      (P : list byte := to_bytes (d_prog d))
      (PAY : bytes_at psegsUS m (ac_pay F) P)
      (CFG : bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR : rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d)))])
      (UP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.stdout_ptr_cells m)
      (UR : prelro_cells0 m)
      (SYS : TrampSysStmtSU.sys_cells m (zt_sys (d_t d)))
      (SB : sbufs_cellsSU m)
      (MEMI : mem_inv psegsUS m)
      (ST : stk psegsUS m (ac_lo F) (ac_sp F))
      (AUX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m (ac_ab F))
      (GZ : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      (lb0 : list byte)
      (lb1 : list byte)
      (lb2 : list byte)
      (lb3 : list byte)
      (L0 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 80 lb0])
      (L1 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 80) [CB 48 lb1])
      (L2 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 128) [CB 112 lb2])
      (L3 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 240) [CB 8 lb3])
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (b : Z)
      (d1 : dstate bptr zt zobj)
      (EU1 : u8D d = (b, d1))
      (UB1 : b = u8_val c P)
      (c1 : vmc := set_pc c (u8_pc c))
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1)
      (WF1 : vm_wf d1)
      (K1 : dkeep d d1)
      (PS1 : prstep d d1)
      (DI1 : dinv d1)
      (MF1 : mf 0 d d1)
      (FOK : flag_ok c1)
      (BR : 0 <= b < 256)
      (K1P : d_prog d1 = d_prog d)
      (PC1 : d_pc d1 <= d_fe d1)
      (kf : bool)
      (d2 : dstate bptr zt zobj)
      (EFL : flagD d1 = (kf, d2))
      (KFV : Z.b2z kf = flag_val c1 P)
      (c2 : vmc := flag_vmc c1 P)
      (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : vm_wf d2)
      (K2 : dkeep d1 d2)
      (MF2 : mf 0 d1 d2)
      (DI2 : dinv d2)
      (K02 : dkeep d d2)
      (E2P : d_prog d2 = d_prog d)
      (E2C : d_cfg d2 = d_cfg d)
      (E2F : d_fe d2 = d_fe d)
      (E2H : d_h d2 = d_h d)
      (E2T : d_t d2 = d_t d)
      (E2A : d_arena d2 = d_arena d)
      (E2B : d_blocks d2 = d_blocks d)
      (E2S : d_sched32 d2 = d_sched32 d)
      (E2N : d_alloc_n d2 = d_alloc_n d)
      (E2OB : d_out_bytes d2 = d_out_bytes d)
      (E2OW : d_out_written d2 = d_out_written d)
      (E2DG : d_digest d2 = d_digest d)
      (E2TE : d_terse d2 = d_terse d)
      (ZIO : zt_in_ok (d_t d) = true)
      (ZOO : zt_out_ok (d_t d) = true)
      (ZDO : zt_dict_ok (d_t d) = true)
      (ZWO : zt_win_ok (d_t d) = true)
      (LA0 : list block)
      (p1 : bptr)
      (p2 : bptr)
      (p3 : bptr)
      (p4 : bptr)
      (A1 : Z)
      (A2 : Z)
      (A3 : Z)
      (A4 : Z)
      (jj1 : list byte)
      (jj2 : list byte)
      (jj3 : list byte)
      (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
      (SPC : rw_cells psegsUS m (addr! AddrUS.d_sc_in) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
      (J1 : rw_cells psegsUS m (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) jj1])
      (J2 : rw_cells psegsUS m (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) jj2])
      (J3 : rw_cells psegsUS m (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) jj3])
      (wb : Z := 8 + Z.of_N (Z.to_N b mod 8))
      (WBR0 : 8 <= wb <= 15)
      (EWB : Z.land (u8_val c P) 7 + 8 = wb)
      (WFC : vmc_wf c)
      (PRE : u8_pre (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)))
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (E3 : mv_pc c = d_pc d)
      (E4 : mv_op_off c = d_op_off d)
      (E5 : mv_frame_end c = d_fe d)
      (Erest : mv_cfg c = ac_cfg F /\ mv_cfg_len c = zlength (d_cfg d) /\ mv_repeats c = d_repeats d /\ mv_terse c = zb (d_terse d) /\ mv_step_max c = d_step_max d /\ mv_budget c = d_budget d /\ mv_steps c = d_steps d /\ mv_n_ok c = d_n_ok d /\ mv_n_liberr c = d_n_liberr d /\ mv_n_skip c = d_n_skip d /\ mv_saw_liberr c = zb (d_saw_liberr d) /\ mv_last_rc c = d_last_rc d /\ mv_n_chk c = d_n_chk d /\ mv_n_fail c = d_n_fail d /\ mv_failed c = zb (d_failed d) /\ mv_alloc_base c = d_alloc_base d /\ mv_out_bytes c = d_out_bytes d /\ mv_out_written c = d_out_written d /\ mv_digest c = d_digest d /\ mv_rng c = d_rng d /\ mv_live c = d_live d /\ hs_rel hp (d_h d) (mv_h c) /\ mv_bits c = d_bits d /\ mv_nbits c = d_nbits d)
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (AAB : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (PB : u8ro psegsUS m (mv_prog c) P)
      (PLOc : mv_prog c + mv_prog_len c <= ac_lo F)
      (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      (IN4 : In (p4, A4, 32784) (ac_lb F ++ LA ++ LBL))
      (B11 : 0 < A1)
      (B12 : A1 mod 16 = 0)
      (B13 : 0 <= 8208)
      (B14 : A1 + 8208 <= ATOP)
      (B15 : A1 + 8208 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= A1)
      (B41 : 0 < A4)
      (B42 : A4 mod 16 = 0)
      (B43 : 0 <= 32784)
      (B44 : A4 + 32784 <= ATOP)
      (B45 : A4 + 32784 <= (addr! AddrUS.seg0_lo) \/ (addr! AddrUS.seg3_hi) <= A4)
      (IMG : (addr! AddrUS.seg3_hi) <= ac_lo F)
      (STlo : stk psegsUS m (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (SThi : stk psegsUS m (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (m2 : mem)
      (VA2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) (flag_vmc (set_pc c (u8_pc c)) P))
      (PB2 : u8ro psegsUS m2 (mv_prog c) P)
      (MI2 : mem_inv psegsUS m2)
      (MU02 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m m2)
      (WM02 : wmono psegsUS m m2)
      (STlo2 : stk psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (SC2 : rw_cells psegsUS m2 (addr! AddrUS.d_sc_in) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
      (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      (DST2 : d_steps d2 = d_steps d)
      (EHV2 : mv_h c2 = mv_h c)
      (EAR2 : mv_arena c2 = mv_arena c)
      (PWS2 : pws c2 = pws c)
      (MC2 : MemInvSUc librep hp F d2 st m2 c2)
      (PRA2 : presSU F (winArmSU F) m m2)
      (SP21 : rw_cells psegsUS m2 (PDSL_STATICS + 8 + 8 * Z.of_nat 0) [C8 (Z_to_bv 64 (A1 + 16))])
      (SP24 : rw_cells psegsUS m2 ((addr! AddrUS.d_sc_in) + 24) [C8 (Z_to_bv 64 (A4 + 16))])
      (inb : list Z)
      (d3 : dstate bptr zt zobj)
      (q5 : word)
      (q6 : word)
      (q7 : word)
      (q11 : word)
      (q12 : word)
      (q13 : word)
      (q14 : word)
      (q15 : word)
      (q16 : word)
      (q17 : word)
      (q28 : word)
      (q29 : word)
      (q30 : word)
      (q31 : word)
      (m3 : mem)
      (c3 : vmc)
      (MC3 : MemInvSUc librep hp F d3 st m3 c3)
      (EH3 : mv_h c3 = mv_h c2)
      (EA3 : mv_arena c3 = mv_arena c2)
      (K23 : dkeep d2 d3)
      (MF23 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (INL : zlength inb <= Z.of_N (scr_cap 0))
      (INB3 : Forall (fun b : Z => 0 <= b < 256) inb)
      (BYT3 : bytes_at psegsUS m3 (A1 + 16) (to_bytes inb))
      (MU23 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176); (A1 + 16, A1 + 16 + Z.of_N (scr_cap 0)); (ac_sp F - SU_DS_FRAME - STAGE_DEPTHP, ac_sp F - SU_DS_FRAME)] m2 m3)
      (WM23 : wmono psegsUS m2 m3)
      (PR23 : presSU F (winVSU F) m2 m3)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (CH3 : arena_chain psegsUS m3 (mv_arena c3) (d_arena d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (C6B3 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR3 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d3)))])
      (UP3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtSU.sys_cells m3 (zt_sys (d_t d3)))
      (SB3 : sbufs_cellsSU m3)
      (MEMI3 : mem_inv psegsUS m3)
      (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (AUX3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m3 (ac_ab F))
      (GZ3 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
      (ASTR3 : astr_okSU m3)    
      (FAR3 : rw_cells psegsUS m3 SU_IB_FA_READY [CB 1 [Z_to_bv 8 1]])
      (L23 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [CB 112 lb2])
      (SC3 : rw_cells psegsUS m3 (addr! AddrUS.d_sc_in) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
      (m4 : mem)
      (w5 : word)
      (w6 : word)
      (w7 : word)
      (w15 : word)
      (w16 : word)
      (w17 : word)
      (w28 : word)
      (w29 : word)
      (w30 : word)
      (w31 : word)
      (MI4 : mem_inv psegsUS m4)
      (MU34 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 240)] m3 m4)
      (WM34 : wmono psegsUS m3 m4)
      (ZF4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + 128) ib_fresh_cells)
      (FA4 : rw_cells psegsUS m4 SU_IB_FA_READY [CB 1 [Z_to_bv 8 1]])
      (SPC4 : rw_cells psegsUS m4 (addr! AddrUS.d_sc_in) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
      (HP4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st ((ac_lb F ++ LA3) ++ LBL3) m4)
      (AUX4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m4 (ac_ab F))
      (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d3)))])
      (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d3)
      (ST4L : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (LBR3 : LibBlkMap.lbl_rel (d_blocks d3) LBL3)
      (SCH3 : 0 <= d_sched32 d3 < 2 ^ 32)
      (AN3 : 0 <= d_alloc_n d3 < 2 ^ 31)
      (CF3 : Forall (fun b : Z => 0 <= b < 256) (d_cfg d3))
      (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3)),
    forall (a : option inflate_state * zstrm * Z) (d' : dstate bptr zt zobj) (s' : PState) (ms' : machine_state), (fun (r : option inflate_state * zstrm * Z * dstate bptr zt zobj) (st' : PState) (ms'0 : machine_state) => let '(os, _, rcv, d'0) := r in exists (t0' t1' t2' a8 a9 a10 a11 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR (Z_to_bv 64 SU_IB_RET_INIT) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) gp tp t0' t1' t2' (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 wb) (Z_to_bv 64 rcv) a8 a9 a10 a11 a5' a6' a7' (Z_to_bv 64 (flag_val (set_pc c (u8_pc c)) P)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 PDSL_STATICS) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 SU_IB_RET_INIT)) fc' None m' (seg_rom psegsUS) /\ frm0 fc' /\ d'0 = sd_alloc_n (sd_blocks d3 (nb ++ d_blocks d3)) (d_alloc_n d'0) /\ d_alloc_n d3 <= d_alloc_n d'0 <= d_alloc_n d3 + ZiStmtDU.ZI_TICKS /\ (forall b0 : N, In b0 (map fst nb) -> d_alloc_n d3 <= Z.of_N b0 < d_alloc_n d'0) /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st' ((ac_lb F ++ LA3) ++ NL ++ LBL3) m' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ ps_so st' = ps_so st /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'0 /\ mem_inv psegsUS m' /\ stk psegsUS m' (ac_lo F) (bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME))) /\ rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d3)))] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m' (ac_ab F) /\ USpPres.rpres ((ac_lb F ++ LA3) ++ LBL3) (bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME))) (zib_libDUSU.zbiX (ac_sp F - SU_DS_FRAME + 128)) m4 m' /\ - 2 ^ 31 <= rcv < 2 ^ 31 /\ match os with | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (Spec.DslSpec.LibInvD.inf_blks ist) /\ 0 < is_wsize ist <= zib_libDUSU.WIN_U /\ is_wnext ist = 0 /\ is_sane ist = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepU.grant_at (LibBlkMap.bmap (nb ++ d_blocks d3) (NL ++ LBL3)) (is_self_blk ist) S zib_libDUSU.ISTATE_SIZE /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) (zib_libDUSU.zstrm_back_cells j1 S j2) /\ zib_libDUSU.brep_infU m' (LibBlkMap.bmap (nb ++ d_blocks d3) (NL ++ LBL3)) S (A4 + 16) ist | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) ZiStmtDU.fresh_zstream_cells' end) (a, d') s' ms' -> implM psegsUS (match a with | (Some st0, z1, rc0) => if negb (rc0 =? Z_OK) then znote ps_so set_so_ps (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ wb ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl);;; ret DSL_LIBERR else t7 <- tget;; tput (zt_set_win t7 (InfBack.ibr_win (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))));;; ' (_, rce) <- ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))) z1);; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ wb ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (zlength inb) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if kf then 1 else 0) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb))) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl);;; znote ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb)))) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb)))) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb)))) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb)))) ++ nl);;; ret (if InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (zlength inb)) =? Z_STREAM_END then DSL_OK else DSL_LIBERR) | (None, _, rc0) => znote ps_so set_so_ps (s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ wb ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl);;; ret DSL_LIBERR end d') s' (arm_postSU librep hp F 24 d m sv gp tp) ms'.
  Proof using LR_FA_READY LR_FRAME LR_FRAME_S LR_LBL_REL LR_VM LR_WIN_GET LR_WIN_SET NOTE STAGE TW Z24S ZIB.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC EGP ETP FRM GZR LA LBL V REL WF CH SCR HP C6B LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 FOK BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC PB PLOc IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 IMG STlo SThi m2 VA2 PB2 MI2 MU02 WM02 STlo2 SC2 ST2 DST2 EHV2 EAR2 PWS2 MC2 PRA2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 GZ3 ASTR3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    pose proof (conj AL (conj AH (conj CE (conj ALO (conj AAB (conj AB47 (conj B11 (conj B12 (conj B13 (conj B14 (conj B15 (conj B41 (conj B42 (conj B43 (conj B44 B45))))))))))))))) as FB.
    cbv beta. intros [[os z1] rc0] d4 st4 ms4 PO4. cbv beta iota in PO4. cbv beta iota.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m5 & nb & NL
                     & -> & FRM4 & ED4 & AN4 & NBI & NBND & LNB & HP5 & CB5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & PR45 & RCR & PP4).
     
      assert (IHI : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity).
       
      assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c3).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU34| exact WM34| rewrite vcells_size; unfold VSIZE; cbn; flia FB]. }
      assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c3).
      { unfold VAT in *. eapply USpPres.rpres_rw_cells; [exact PR45| exact V4| left; rewrite unsigned_lit by (bnd24 AL AH CE ALO AAB AB47); bnd24 AL AH CE ALO AAB AB47|].
        intros a Ha Xa. rewrite vcells_size in Ha. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE' in Xa.
        destruct Xa as [Xa|Xa]; [unfold VSIZE in Ha; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47 Ha Xa; unfold ATOP in *; lia| pose proof (A_closeXP.hook_X_img a Xa) as (I1 & I2); unfold VSIZE in Ha;
          assert (IH : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity);
          unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO Ha I2 IH; lia]. }
       
      assert (T5 : forall A cs, rw_cells psegsUS m A cs -> ac_sp F - SU_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F - SU_DS_FRAME + 128 \/ ac_sp F - SU_DS_FRAME + 240 <= A) ->
                     rw_cells psegsUS m5 A cs).
      { intros A cs H HA HB HZ.
        assert (H2 : rw_cells psegsUS m2 A cs)
          by (eapply rw_cells_transport; [exact H| exact MU02| exact WM02| cbn; flia3 FB HA HB]).
        assert (H3 : rw_cells psegsUS m3 A cs)
          by (eapply rw_cells_transport; [exact H2| exact MU23| exact WM23|
              cbn; flia3 FB HA HB]).
        assert (H4 : rw_cells psegsUS m4 A cs) by (eapply rw_cells_transport; [exact H3| exact MU34| exact WM34| cbn; clear - HZ; lia]).
        eapply USpPres.rpres_rw_cells; [rewrite unsigned_lit in PR45 by (unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia); exact PR45| exact H4| left; exact HA|].
        intros a Ha Xa. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa.
        destruct Xa as [Xa|Xa]; [unfold ZiStmtDU.ZSTRM_SIZE' in Xa; clear - Xa Ha HZ; lia|
          pose proof (A_closeXP.hook_X_img a Xa) as (I1 & I2); unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO Ha I2 IHI HA; lia]. }
      assert (SVS : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cells_size_mapC8_24SU, LSV; reflexivity).
      assert (L05 := T5 _ _ L0 ltac:(clear - F; lia) ltac:(cbn; clear - F; unfold SU_DS_FRAME; lia) ltac:(left; cbn; clear - F; lia)).
      assert (L15 := T5 _ _ L1 ltac:(clear - F; lia) ltac:(cbn; clear - F; unfold SU_DS_FRAME; lia) ltac:(left; cbn; clear - F; lia)).
      assert (L35 := T5 _ _ L3 ltac:(clear - F; lia) ltac:(cbn; clear - F; unfold SU_DS_FRAME; lia) ltac:(right; clear - F; lia)).
      assert (SAV5 := T5 _ _ SAV ltac:(unfold SU_DS_SAVES_OFF; clear - F; lia) ltac:(rewrite SVS; unfold SU_DS_SAVES_OFF, SU_DS_FRAME; clear - F; lia)
                       ltac:(right; unfold SU_DS_SAVES_OFF; clear - F; lia)).
      assert (SCI : AddrUS.seg2_lo <= AddrUS.d_sc_in /\ AddrUS.d_sc_in + 32 <= AddrUS.img_hi /\ (AddrUS.d_sc_in + 32 <= RLIBC \/ RCTX + 928 <= AddrUS.d_sc_in)
                    /\ (AddrUS.d_sc_in + 32 <= RERRNO \/ RERRNO + 4 <= AddrUS.d_sc_in) /\ (AddrUS.d_sc_in + 32 <= RSSP_GUARD \/ RSSP_GUARD + 8 <= AddrUS.d_sc_in)
                    /\ (AddrUS.d_sc_in + 32 <= RGOT_SSP \/ RGOT_SSP + 8 <= AddrUS.d_sc_in)).
      { split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]| first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]]. }
      assert (SCH : (PAEF_BLOCK + 12 <= AddrUS.d_sc_in \/ AddrUS.d_sc_in + 32 <= PAEF_BLOCK + 8) /\ (AddrUS.d_fa_n + AddrUS.dz_fa_n <= AddrUS.d_sc_in \/ AddrUS.d_sc_in + 32 <= AddrUS.d_fa_n)).
      { split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]| first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]]. }
      assert (SPC5 : rw_cells psegsUS m5 AddrUS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
      { eapply USpPres.rpres_rw_cells; [rewrite unsigned_lit in PR45 by (unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia); exact PR45| exact SPC4| right; left; cbn [cells_size csize]; exact SCI|].
        intros a Ha Xa. cbn [cells_size csize] in Ha. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa.
        destruct Xa as [Xa|Xa]; [unfold ZiStmtDU.ZSTRM_SIZE', SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; destruct SCI as (SCa & SCb & _);
                                 assert (IH2 := IHI); clear - AL AH CE ALO Xa Ha IH2 SCb; lia|].
        unfold HookU.hook_X in Xa. destruct SCH as [H1 H2]. clear - Xa Ha H1 H2. lia. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    pose proof (mf_pc _ _ _ MF23) as PC3a. pose proof (mf_fe _ _ _ MF23) as FE3a.
    destruct os as [ist|].
    2:{  
      destruct PP4 as (RNZ & -> & -> & ZF5). cbn [app] in ED4, HP5.
      remember (d_alloc_n d4) as n4 eqn:EN4. subst d4.
      assert (DI4 : dinv (sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4)).
      { apply dinv_hook24SU; [exact DI3| eapply ids_ok_mono; [exact IDS3| clear - AN4; lia]| clear - AN4 E3N E2N RM2; unfold ZiStmtDU.ZI_TICKS, ARM_TICKS_MAX in *; lia]. }
      assert (MF34 : mf 1 d3 (sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4))
        by (apply mf_hook24SU; [clear - F; lia| clear - PC3a FE3a; lia| clear - AN4; unfold ZiStmtDU.ZI_TICKS in *; lia]).
      set (d4 := sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4) in *.
       
      assert (LR5 : librep m5 d4 (pws c3) LA3 LBL3).
      { eapply (LR_VM m5 d3 d4); [| reflexivity| reflexivity| reflexivity| reflexivity].
        eapply (LR_FRAME_S m3 m5 d3); [exact LR3| | eapply arena_chain_blocks_of; exact CH3].
        intros a Ha. eapply (lib_frame24SU F st LA3 LBL3 m3 m4 m5 HP3 AOK MU34); [| exact Ha].
        rewrite unsigned_lit in PR45 by (unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia). exact PR45. }
       
      assert (HP5' : RMalloc_iface.RHEAP st4 (ac_lb F ++ LA3 ++ LBL3) m5) by (rewrite app_assoc; exact HP5).
      assert (PR35 : USpPres.rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (A_closeXP.lupXH (ac_lo F) (ac_sp F) (fun _ => False)) m3 m5).
      { eapply USpPres.rpres_trans.
        - eapply (USpPres.rpres_of_munch st (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m3 m4);
            [exact HP3| exact MU34| exact WM34| | exact CE| clear - AL CE IHI; lia].
          constructor; [left; intros a Ha; left; left; left; cbn [fst snd] in Ha; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *;
                        clear - ALO Ha; lia| constructor].
        - eapply USpPres.rpres_weaken; [rewrite unsigned_lit in PR45 by (unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia); exact PR45| apply Z.le_refl| intros bk Hbk; rewrite <- app_assoc; exact Hbk|].
          intros a Xa. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa.
          destruct Xa as [Xa|Xa]; [left; left; left; unfold ZiStmtDU.ZSTRM_SIZE', SU_DS_SAVES_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *;
                                   clear - ALO Xa; lia| right; exact Xa]. }
      rewrite unsigned_lit in ST5 by (unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia).
      assert (STK5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
      { assert (KS0 : stk psegsUS m5 (ac_sp F - SU_DS_FRAME) ((ac_sp F - SU_DS_FRAME) + 80))
          by (replace ((ac_sp F - SU_DS_FRAME) + 80) with ((ac_sp F - SU_DS_FRAME) + Z.of_nat (cells_size [CB 80 lb0])) by (clear - F; cbn; lia); exact (stk_of_rw_cells _ _ _ _ L05)).
        assert (KS1 : stk psegsUS m5 ((ac_sp F - SU_DS_FRAME) + 80) ((ac_sp F - SU_DS_FRAME) + 128))
          by (replace ((ac_sp F - SU_DS_FRAME) + 128) with ((ac_sp F - SU_DS_FRAME) + 80 + Z.of_nat (cells_size [CB 48 lb1])) by (clear - F; cbn; lia); exact (stk_of_rw_cells _ _ _ _ L15)).
        assert (KS2 : stk psegsUS m5 ((ac_sp F - SU_DS_FRAME) + 128) ((ac_sp F - SU_DS_FRAME) + 240))
          by (replace ((ac_sp F - SU_DS_FRAME) + 240) with ((ac_sp F - SU_DS_FRAME) + 128 + Z.of_nat (cells_size ZiStmtDU.fresh_zstream_cells')) by (clear - F; cbn; lia);
              exact (stk_of_rw_cells _ _ _ _ ZF5)).
        assert (KS3 : stk psegsUS m5 ((ac_sp F - SU_DS_FRAME) + 240) ((ac_sp F - SU_DS_FRAME) + 248))
          by (replace ((ac_sp F - SU_DS_FRAME) + 248) with ((ac_sp F - SU_DS_FRAME) + 240 + Z.of_nat (cells_size [CB 8 lb3])) by (clear - F; cbn; lia); exact (stk_of_rw_cells _ _ _ _ L35)).
        assert (KS4 : stk psegsUS m5 ((ac_sp F - SU_DS_FRAME) + 248) (ac_sp F)).
        { pose proof (stk_of_rw_cells _ _ _ _ SAV5) as KK. rewrite SVS in KK. unfold SU_DS_SAVES_OFF in KK.
          replace (ac_sp F - SU_DS_FRAME + 248 + 104) with (ac_sp F) in KK by (unfold SU_DS_FRAME; clear - F; lia). exact KK. }
        eapply stk_merge; [exact ST5| | flia FB].
        eapply stk_merge; [exact KS0| | clear - F; unfold SU_DS_FRAME; lia].
        eapply stk_merge; [exact KS1| | clear - F; unfold SU_DS_FRAME; lia].
        eapply stk_merge; [exact KS2| | clear - F; unfold SU_DS_FRAME; lia].
        eapply stk_merge; [exact KS3| exact KS4| clear - F; unfold SU_DS_FRAME; lia]. }
      assert (MC5 : MemInvSUc librep hp F d4 st4 m5 c3).
      { eapply (A_closeXP.minvc_close_hookX librep hp F d3 d4 st st4 m3 m5 (fun _ => False) c3 c3 LA3 LBL3 LBL3 LBL3 (ac_sp F - SU_DS_FRAME));
          try first [assumption | reflexivity | exact (di_wf _ DI4) | exact REL3 | exact PR35 | exact STK5 | (intros a [])].
         
        all: lazymatch goal with |- _ /\ _ => split; [assumption| exact ASTR3] | _ => idtac end.
      }
       
      assert (PRA5 : presSU F (winArmSU F) m m5).
      { eapply presSU_trans24.
        - exact PRA2.
        - eapply presSU_trans24; [eapply presSU_weaken24; [intros a W; left; exact W| exact PR23]|].
          exact (A_closeXP.presSU_supdX F st LA3 LBL3 LBL3 (fun _ => False) m3 m5 HP3 AOK PR35 (fun a H => match H with end)). }
       
      pose proof (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ MF1 MF2 ltac:(clear - F; lia) ltac:(clear - F; lia)) MF23 ltac:(clear - F; lia) ltac:(clear - F; lia)) MF34 ltac:(clear - F; lia) ltac:(clear - F; lia)) as MF04.
      pose proof (mf_pc _ _ _ MF34) as PC4a. pose proof (mf_fe _ _ _ MF34) as FE4a.
       
      rewrite (ret_pc_even SU_IB_RET_INIT) by (unfold SU_IB_RET_INIT; vm_compute; first [split; congruence| reflexivity]).
      subst gp tp.
      match goal with |- context [znote _ _ ?l] => change l with (ib_init_line wb rc0) end.
      pose proof WBR0 as WBR.
      assert (INR : 0 <= zlength inb < 2 ^ 32) by (change (Z.of_N (stage_consts_r2.scr_cap 0)) with 8192 in INL; clear - INL; unfold zlength in *; lia).
      assert (PREV : flag_val c1 P = 0 \/ flag_val c1 P = 1) by (first [rewrite <- KFV | change c1 with c1; rewrite <- KFV]; destruct kf; cbn; auto).
      assert (DIN : 0 <= A1 + 16 < 2 ^ 64) by (clear - B11 B12 B13 B14 B15 AH; lia).
      assert (PC4 : d_pc d4 <= d_fe d4) by (clear - PC4a FE4a; lia).
      assert (OB4 : d_out_bytes d4 + 239 < 2 ^ 63)
        by (unfold d4; cbn [d_out_bytes sd_alloc_n sd_blocks]; rewrite E3OB, E2OB; clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
      eapply (inf_back_failSU librep hp LR_FRAME LR_VM NOTE TW F d d4 st4 m m5 c3 sv lb0 lb3 lb1 ZiStmtDU.fresh_zstream_cells' (0 + 0 + 0 + 1));
        [ exact AOK | exact MC5 | exact MI5 | exact SPC5 | exact SAV5 | exact LSV | exact L05 | exact L15 | exact ZF5 | reflexivity | exact L35
        | exact RCR | exact RNZ | exact WBR | exact INR | exact PREV | exact DIN | exact MF04 | clear - F; lia
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - F; lia | exact PC4 | exact OB4 | exact PRA5 | exact FRM4 ]. }
     
    destruct PP4 as (RZ & PERM4 & WS4 & WN4 & SN4 & S & j1 & j2 & GR4 & ZS5 & BR5).
    subst rc0. cbn [Z_OK Z.eqb negb].
    eapply (implMD_run_bind tget (fun d0 => (d_t d0, d0))); [intros st0; reflexivity|]. cbn [fst snd].
     
    pose proof BR5 as (_ & WB5 & _).
    rewrite (zib_libDUSU.inf_blks_back ist WB5) in PERM4. apply Permutation_sym, Permutation_length_1_inv in PERM4.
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
    rewrite unsigned_lit in PR45, ST5 by (unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia).
     
    pose proof SCR3 as (_ & _ & _ & _ & LA03 & q1 & q2 & q3 & q4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA3 & SCS3 & _ & _ & _).
    rewrite <- sc_in_addr24 in SCS3.
    assert (INW3 : In (q4, B4', 32784) (ac_lb F ++ LA3 ++ LBL3))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    assert (INI3 : In (q1, B1', 8208) (ac_lb F ++ LA3 ++ LBL3))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INW3) as (W31 & W32 & W33 & W34 & W35).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INI3) as (I31 & I32 & I33 & I34 & I35).
    cbn [blk_addr blk_size fst snd] in W31, W32, W33, W34, W35, I31, I32, I33, I34, I35.
    destruct (rw_cells_4C8_24SU psegsUS m3 AddrUS.d_sc_in _ _ _ _ SCS3) as [SC31 SC34].
    destruct (rw_cells_4C8_24SU psegsUS m3 AddrUS.d_sc_in _ _ _ _ SC3) as [SP31 SP34].
    assert (EB1 : B1' + 16 = A1 + 16)
      by (eapply C8Lit24SU.rw_cells_C8_lit_eq24SU; [exact SC31| exact SP31| clear - I31 I34 B11 B14 AH; lia| clear - I31 I34 B11 B14 AH; lia]).
    assert (EB4 : B4' + 16 = A4 + 16)
      by (eapply C8Lit24SU.rw_cells_C8_lit_eq24SU; [exact SC34| exact SP34| clear - W31 W34 B41 B44 AH; lia| clear - W31 W34 B41 B44 AH; lia]).
    assert (EB1' : B1' = A1) by (clear - EB1; lia). assert (EB4' : B4' = A4) by (clear - EB4; lia). subst B1' B4'.
     
    destruct (LR_WIN_GET m3 d3 (pws c3) LA3 LBL3 LA03 q4 A4 _ _ _ LR3 ELA3) as (WIN3 & WINL4 & WINB4).
    change (Z.of_N SC_WIN) with zib_libDUSU.WIN_U in WIN3.
    set (WCs := [CB (Z.to_nat zib_libDUSU.WIN_U) (to_bytes (arr_slice (zt_win (d_t d3)) 0 zib_libDUSU.WIN_U))]) in *.
    assert (WSZ : Z.of_nat (cells_size WCs) = 32768) by (subst WCs; cbn [cells_size csize]; rewrite Nat.add_0_r; reflexivity).
    assert (WIN4 : rw_cells psegsUS m4 (A4 + 16) WCs)
      by (eapply rw_cells_transport; [exact WIN3| exact MU34| exact WM34| rewrite WSZ; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO W31 W34; lia]).
    assert (WIN5 : rw_cells psegsUS m5 (A4 + 16) WCs).
    { eapply USpPres.rpres_rw_cells; [exact PR45| exact WIN4| right; right; exists (q4, A4, 32784); split; [rewrite <- app_assoc; exact INW3| rewrite WSZ; cbn; clear - F; lia]|].
      intros a Ha Xa. rewrite WSZ in Ha. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa.
      destruct Xa as [Xa|Xa]; [unfold ZiStmtDU.ZSTRM_SIZE', SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - Ha Xa W31 W34 CE ALO AL AH; lia|].
      pose proof (A_closeXP.hook_X_img a Xa) as (HI1 & HI2). clear - Ha HI2 W31 W34 W35. lia. }
    change (Z.of_N (stage_consts_r2.scr_cap 0)) with 8192 in INL.
    assert (BYT4 : bytes_at psegsUS m4 (A1 + 16) (to_bytes inb))
      by (eapply bytes_at_transport; [exact BYT3| exact MU34| rewrite to_bytes_length; unfold zlength in *; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO I31 I34 INL; lia]).
    assert (BYT5 : bytes_at psegsUS m5 (A1 + 16) (to_bytes inb)).
    { eapply USpPres.rpres_bytes_at; [exact PR45| exact BYT4| right; right; exists (q1, A1, 8208); rewrite to_bytes_length; unfold zlength in *;
                                       cbn [blk_addr blk_size fst snd]; split; [rewrite <- app_assoc; exact INI3| clear - INL; lia]|].
      intros a Ha Xa. rewrite to_bytes_length in Ha. unfold zlength in *. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa.
      destruct Xa as [Xa|Xa]; [unfold ZiStmtDU.ZSTRM_SIZE', SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - Ha Xa I31 I34 CE ALO AL AH INL; lia|].
      pose proof (A_closeXP.hook_X_img a Xa) as (HI1 & HI2). clear - Ha HI2 I31 I34 I35 INL. lia. }
     
    set (oc0 := {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}) in *.
    set (bytes := if kf then inb else []).
    assert (ERES : (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) false inb (true, inb) oc0 (zlength inb)
                    else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) true [] (false, inb) oc0 (zlength inb))
                   = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb))).
    { subst bytes. unfold zib_libDUSU.ib_in_n. destruct kf; cbn [negb fst snd]; f_equal; unfold zlength in *; cbn [length Z.of_nat]; clear - F; lia. }
    rewrite ERES.
    set (res := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDUSU.ib_in_n bytes (kf, inb))) in *.
    apply implMD_modify_bind. cbv beta.
    set (d5 := sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res))) in *.
     
    assert (LJ1 : length j1 = 56%nat).
    { pose proof ZS5 as [[WFc _] _]. unfold zib_libDUSU.zstrm_back_cells in WFc. cbn [cells_wf cell_wf] in WFc. destruct WFc as [X _]. exact X. }
    pose proof WBR0 as WBR.
    assert (INR : 0 <= zlength inb < 2 ^ 32) by (clear - INL; unfold zlength in *; lia).
    assert (PREV : flag_val c1 P = 0 \/ flag_val c1 P = 1) by (first [rewrite <- KFV | change c1 with c1; rewrite <- KFV]; destruct kf; cbn; auto).
    assert (DIN : 0 <= A1 + 16 < 2 ^ 64) by (clear - B11 B12 B13 B14 B15 AH; lia).
    rewrite (ret_pc_even SU_IB_RET_INIT) by (unfold SU_IB_RET_INIT; vm_compute; first [split; congruence| reflexivity]).
    subst gp tp.
    apply implM_prefix'.
    eapply (sw_init_ret _ (ac_sp F - SU_DS_FRAME) wb (zlength inb) (flag_val c1 P) 0 (A1 + 16) (A4 + 16) S _ _ lb1 j1 j2 m5 FR4 fc4);
      [ unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia | unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia | exact INR | exact PREV | clear - F; lia | clear - WBR; lia | exact DIN | exact LJ1 | exact MI5 | exact SPC5
      | intros E; exfalso; exact (E eq_refl) | intros _; exact L15 | intros _; exact ZS5 | ].
    intros _ m6 MI6 MU56 WM56 CTX6 ZST6 SPC6.
     
    assert (AP0 : forall b, In b (ac_lb F ++ LA3 ++ LBL3) -> blk_addr b + blk_size b <= blk_addr blk0 \/ blk_addr blk0 + blk_size blk0 <= blk_addr b).
    { intros b0 Hb0. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5.
      apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP5 (L3SUB b0 Hb0) IN0).
      intros E. subst LB5. rewrite map_app in ND5. cbn [map] in ND5. apply NoDup_remove_2 in ND5.
      apply ND5. rewrite <- E, <- map_app. apply in_map. rewrite <- app_assoc. exact Hb0. }
    assert (HP6 : RMalloc_iface.RHEAP st4 LB5 m6).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP5| exact MU56| exact WM56|].
      constructor; [left; cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor; [left; cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]]. }
    assert (AUX6 : RMallocTree.rauxv_ok m6 (ac_ab F)).
    { eapply RMallocTree.rauxv_ok_frame; [exact AUX5| exact MU56| exact WM56|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor; [cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]]. }
    assert (ERR6 := ltac:(eapply rw_cells_transport; [exact ERR5| exact MU56| exact WM56| unfold RERRNO; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]) : rw_cells psegsUS m6 RERRNO _).
    assert (ST6L : stk psegsUS m6 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      by (eapply stk_transport_disjoint; [exact ST5| exact MU56| exact WM56| cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]).
    assert (WIN6 : rw_cells psegsUS m6 (A4 + 16) WCs)
      by (eapply rw_cells_transport; [exact WIN5| exact MU56| exact WM56| rewrite WSZ; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO W31 W34; lia]).
    assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V5| exact MU56| exact WM56| rewrite vcells_size; unfold VSIZE; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]. }
    assert (BYT6 : bytes_at psegsUS m6 (A1 + 16) (to_bytes inb))
      by (eapply bytes_at_transport; [exact BYT5| exact MU56| rewrite to_bytes_length; unfold zlength in *; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO I31 I34 INL; lia]).
    assert (BR6 : zib_libDUSU.brep_infU m6 L5 S (A4 + 16) ist).
    { apply (proj1 (zib_libDUSU.zib_laws _ ZIB) m5 m6 L5 S (A4 + 16) ist BR5).
      intros a (bq & blkq & Hbq & Hlq & Rq). rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]].
      rewrite L5I in Hlq. injection Hlq as <-.
      apply (munch_pt24SU _ _ _ _ MU56); [clear - Rq R01 R04 AH; lia| cbn [outside fst snd];
        unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; split; [clear - Rq R04 CE ALO AL AH; lia| split; [clear - Rq R04 CE ALO AL AH; lia| exact I]]]. }
     
    assert (UR4 : prelro_cells0 m4).
    { eapply (PA_fr_lib.prelro_cells0_frame m3 m4 _ (ac_lo F) (ac_sp F)); [exact UR3| exact MU34| | ].
      - unfold wbelow. repeat (apply Forall_cons; [cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO; lia|]). apply Forall_nil.
      - assert (IH2 := IHI). unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO IH2; lia. }
    assert (URR : AddrUS.seg2_lo <= RDriver_iface.PRELRO_LO /\ RDriver_iface.PRELRO_HI <= AddrUS.img_hi /\ (RDriver_iface.PRELRO_HI <= RLIBC \/ RCTX + 928 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= RERRNO \/ RERRNO + 4 <= RDriver_iface.PRELRO_LO) /\ (RDriver_iface.PRELRO_HI <= RSSP_GUARD \/ RSSP_GUARD + 8 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= RGOT_SSP \/ RGOT_SSP + 8 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= PAEF_BLOCK + 8 \/ PAEF_BLOCK + 12 <= RDriver_iface.PRELRO_LO)
                  /\ (RDriver_iface.PRELRO_HI <= AddrUS.d_fa_n \/ AddrUS.d_fa_n + AddrUS.dz_fa_n <= RDriver_iface.PRELRO_LO)).
    { split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [apply Z.leb_le; vm_compute; reflexivity|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]|]. split; [first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]| first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]]. }
    assert (UR5 : prelro_cells0 m5).
    { intros a Ha. destruct URR as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8).
      replace (wz a) with (wa a) by reflexivity.
      destruct (PR45 a ltac:(assert (IH2 := IHI); clear - Ha U1 U2 IH2; lia)) as [E _].
      - right; left. split; [clear - Ha U1 U2; lia|]. unfold RMalloc_iface.ralloc_static. clear - Ha U3 U4 U5 U6. lia.
      - intros Xa. unfold zib_libDUSU.zbiX, ZiStmtDU.ziiX in Xa. destruct Xa as [Xa|Xa].
        + unfold ZiStmtDU.ZSTRM_SIZE', SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. assert (IH2 := IHI). clear - Xa Ha U2 IH2 AL AH CE ALO. lia.
        + unfold HookU.hook_X in Xa. clear - Xa Ha U7 U8. lia.
      - rewrite E. exact (UR4 a Ha). }
    assert (UR6 : prelro_cells0 m6).
    { eapply (PA_fr_lib.prelro_cells0_frame m5 m6 _ (ac_lo F) (ac_sp F)); [exact UR5| exact MU56| | ].
      - unfold wbelow. repeat (apply Forall_cons; [cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO; lia|]). apply Forall_nil.
      - assert (IH2 := IHI). unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO IH2; lia. }
     
    assert (PRE6 : flag_val c1 P = if kf then 1 else 0)
      by (clear - KFV; first [rewrite <- KFV | change c1 with c1; rewrite <- KFV]; destruct kf; reflexivity).
    rewrite PRE6 in CTX6, ZST6.
    assert (CTX6' : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 80) (zib_libDUSU.ibctx_cells (A1 + 16) (kf, inb) oc0 (Z_to_bv 64 0)))
      by (clear - CTX6; destruct kf; exact CTX6).
    assert (ZST6' : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 128)
                      (zib_libDUSU.zstrm_back_in_cells (if kf then A1 + 16 else 0) (zlength bytes) (firstn 44 (skipn 4 (skipn 8 j1))) S j2))
      by (clear - ZST6; subst bytes; destruct kf; exact ZST6).
     
    assert (NZB : forall a, A1 + 16 <= a < A1 + 8208 -> ~ zib_libDUSU.zbX L5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (A4 + 16) ist a).
    { intros a Ha. pose proof (scr_last_sep _ (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ (q4, A4, 32784) HP3 ELA3 ltac:(apply in_or_app; right; left; reflexivity)) as SW.
      pose proof (AP0 _ INI3) as SI. cbn [blk_addr blk_size fst snd] in SW, SI.
      intros [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa.
        clear - Ha Xb I31 I34 CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia.
      - unfold zib_libDUSU.IBC_SIZE in Xa. clear - Ha Xa I31 I34 CE ALO AL AH. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia.
      - replace zib_libDUSU.WIN_U with 32768 in Xa by reflexivity. clear - Ha Xa SW. lia.
      - rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. clear - Ha Rq SI. lia. }
    assert (NZIN : forall a, A1 + 16 <= a < A1 + 16 + zlength inb -> ~ zib_libDUSU.zbX L5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (A4 + 16) ist a)
      by (intros a Ha; apply NZB; clear - Ha INL; lia).
    pose (errv6 := ltac:(match type of ERR6 with context [C4 ?e] => exact e end)).
     
    eapply evt_mono.
    { eapply (zib_libDUSU.zib_back _ ZIB) with (st := st4) (LB := LB5) (L := L5) (m := m6) (lo := ac_lo F) (ab := ac_ab F) (S := S)
          (w := A4 + 16) (pv := ac_sp F - SU_DS_FRAME + 128) (cp := ac_sp F - SU_DS_FRAME + 80) (inp := A1 + 16)
          (nin := if kf then A1 + 16 else 0) (j1 := firstn 44 (skipn 4 (skipn 8 j1))) (j2 := j2) (pad := Z_to_bv 64 0) (errv := errv6)
          (ist := ist) (win := zt_win (d_t d4)) (in_null := negb kf) (bytes := bytes) (ic := (kf, inb)) (oc := oc0).
       
      - exact BR6.
      - exact GR4.
      - intros bq blkq Hbq Hlq; rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq; destruct Hbq as [<-|[]]; rewrite L5I in Hlq; injection Hlq as <-; exact IN0.
      - exact HP6.
      - exact ERR6.
      - exact AUX6.
      - exact MI6.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; exact ST6L.
      - exact CE.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; unfold ZiStmtDU.ZI_STACK_U; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - exact AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; mod24 A16.
      - reflexivity.
      - reflexivity.
      - exact FRM4.
      - bnd24 AL AH CE ALO AAB AB47.
      - mod24 A16.
      - unfold ZiStmtDU.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDU.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - exact ZST6'.
      - subst bytes; destruct kf; cbn [negb]; split; intros HH; first [discriminate HH| reflexivity| exfalso; clear - HH I31; lia].
      - intros HH; subst bytes; destruct kf; [discriminate HH| reflexivity].
      - intros HH; destruct kf; [reflexivity| discriminate HH].
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; cbn [fst snd]; split; [exact BYT6| clear - I31 I34 AH INL; lia].
      - subst bytes; destruct kf; cbn [fst snd]; [clear - INR; lia| apply Z.ltb_lt; vm_compute; reflexivity].
      - subst bytes; destruct kf; [exact INB3| constructor].
      - unfold zib_libDUSU.ib_in_n; subst bytes; destruct kf; cbn [fst snd]; [clear - INL INR; lia| change (zlength (@nil Z)) with 0; clear - INL INR; lia].
      - cbn [snd]; clear - INL INR; lia.
      - exact WIN6.
      - clear - W31; lia.
      - replace zib_libDUSU.WIN_U with 32768 by reflexivity; clear - W34 AH; lia.
      - exists (q4, A4, 32784); split; [apply L3SUB; exact INW3| cbn [blk_addr blk_size fst snd]; replace zib_libDUSU.WIN_U with 32768 by reflexivity; clear - W31; lia].
      - exact WS4.
      - exact WINL4.
      - exact WINB4.
      - exact WN4.
      - exact SN4.
      - exact CTX6'.
      - bnd24 AL AH CE ALO AAB AB47.
      - mod24 A16.
      - unfold zib_libDUSU.IBC_SIZE; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold zib_libDUSU.IBC_SIZE; bnd24 AL AH CE ALO AAB AB47.
      - unfold zib_libDUSU.ibctx_ok; cbn [fst snd]; split; [clear - INR; lia|]; split; [exact INB3|]; subst oc0;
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
      - right; unfold zib_libDUSU.IBC_SIZE; clear - CE; lia.
      - right; replace zib_libDUSU.WIN_U with 32768 by reflexivity; clear - W34 CE ALO AL AH; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia.
      - right; replace zib_libDUSU.WIN_U with 32768 by reflexivity; clear - W34 CE ALO AL AH; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia.
      - intros a (bq & blkq & Hbq & Hlq & Rq); rewrite (zib_libDUSU.inf_blks_back ist WB5) in Hbq; destruct Hbq as [<-|[]]; rewrite L5I in Hlq;
          injection Hlq as <-; pose proof (AP0 _ INW3) as APW; cbn [blk_addr blk_size fst snd] in APW;
          split; [intros Xa; assert (Xb : ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 128 + 112) by exact Xa;
                  clear - Rq Xb R01 R04 CE ALO AL AH; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia|];
          split; [unfold zib_libDUSU.IBC_SIZE; clear - Rq R01 R04 CE ALO AL AH; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia|];
          replace zib_libDUSU.WIN_U with 32768 by reflexivity; clear - Rq APW; lia.
      - cbn [snd]; exact NZIN.
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; cbn [fst snd]; exact NZIN.
      - intros _; apply NZB; clear - I31; lia.
      - intros HH _; destruct kf; cbn [negb]; [apply NZB; clear - I31; lia| discriminate HH].
      - exact UR6. }
    exact (inf_back_coreSU_end F d st s5 s6 s7 s8 s9 s10 s11 sv m AOK c NB0 LSV LBL C6B IB1 IB2 IB3 GZ lb0 lb3 RM1 RM2 RM3 b d1 EU1 UB1 MF1 BR K1P PC1 kf d2 EFL KFV MF2 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO A1 A4 WBR0 EWB PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 PKC PLOc B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 IMG m2 DST2 PRA2 inb d3 m3 c3 MF23 DI3 INL INB3 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 SYS3 SB3 GZ3 ASTR3 m4 MU34 WM34 LBR3 SCH3 AN3 CF3 IDS3 ist z1 st4 FR4 m5 i0 p0 n0 blk0 n4 EN4 AN4 NBI EP0 EN0 HP5 CB5 SO5 AEF5 PR45 RCR EI0 WS4 WN4 SN4 S j1 j2 IHI V5 SVS L05 L35 SAV5 SCI SCH E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE PC3a FE3a WB5 I0F L5I SZ0 ES0 R01 R02 R03 R04 R05 L3SUB LA03 q1 q2 q3 q4 B2' B3' INW3 ELA3 W32 W31 W33 W35 W34 I32 I31 I33 I35 I34 EB1 EB4 WINL4 WINB4 ERES LJ1 WBR INR PREV DIN m6 MU56 WM56 AP0 URR PRE6 NZB NZIN).
  Qed.

  Theorem inf_back_coreSU : arm_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 24%N.
  Proof using LR_FA_READY LR_FRAME LR_FRAME_S LR_LBL_REL LR_VM LR_WIN_GET LR_WIN_SET NOTE STAGE TW Z24S ZIB.
    unfold arm_stmtSU.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SAV LOC EGP ETP FRM FCAP GZR.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTR0] | _ => idtac end.
     
    destruct (locals_split24 psegsUS m (ac_sp F - SU_DS_FRAME) loc LOC) as (lb0 & lb1 & lb2 & lb3 & L0 & L1 & L2 & L3).
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 24%N d) with (zstepS 24%N d).
    rewrite Z24S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_back.
    set (P := to_bytes (d_prog d)) in *.
     
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|].
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB1 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PS1. pose proof (prstep_dinv _ _ PS1 RM1 DI) as DI1. pose proof (prstep_mf _ _ PS1 RM1) as MF1.
    unfold choiceD. destruct (u8D d) as [b d1] eqn:EU1. cbn [fst snd N.eqb] in UB1, REL1, WF1, K1, DI1, MF1, PS1 |- *.
    fold P in UB1.
     
    assert (FOK : dsl_flag_spec_r2.flag_ok (set_pc c (u8_pc c))).
    { pose proof (vw_bits _ WF) as WB. pose proof (vw_nbits _ WF) as WNB.
      pose proof REL as RX. unfold vm_rel in RX.
      repeat match type of RX with _ /\ _ => let A := fresh "RX" in destruct RX as [A RX] end.
      unfold dsl_flag_spec_r2.flag_ok, set_pc. cbn. lia. }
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
    assert (PB : u8ro psegsUS m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
    assert (PLOc : mv_prog c + mv_prog_len c <= ac_lo F) by (clear - E1 E2 PTOP CE; unfold zlength in *; lia).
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
    assert (IMG : AddrUS.img_hi <= ac_lo F).
    { assert (IH : AddrUS.img_hi < 2^40) by (vm_compute; reflexivity). clear - AL CE IH. unfold ATOP in *. lia. }
     
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST ltac:(clear - ALO CE AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia))
      as [STlo SThi].
    apply implM_prefix'.
    unfold wz. rewrite <- SU_IB_ENTRY_arm.
    eapply (a24_headSU _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) (ac_lo F) (A1 + 16) (A4 + 16) c P m
              (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (A3 + 16)) FR fc);
      [ exact V| exact PB| exact MEMI| exact PRE| exact FOK| exact STlo
      | clear - ALO; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia
      | unfold SU_V_OFF, SU_DS_FRAME; lia
      | exact PLOc| flia FB| flia FB| exact SPC| exact IMG|].
    intros m2 VA2 PB2 MI2 MU02 WM02 STlo2 SC2.
    apply evt_done.
     
    set (c2 := dsl_flag_spec_r2.flag_vmc c1 P) in *.
    assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STlo2| eapply stk_transport_disjoint; [exact SThi| exact MU02| exact WM02| cbn; unfold SU_V_OFF, SU_DS_FRAME in *; lia]
        | clear - ALO; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]. }
    assert (DST2 : d_steps d2 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame (0 + 0) d d2 (mf_trans _ _ _ _ _ MF1 MF2 ltac:(clear - F; lia) ltac:(clear - F; lia))
                                ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (EHV2 : mv_h c2 = mv_h c /\ mv_arena c2 = mv_arena c /\ pws c2 = pws c)
      by (subst c2 c1; unfold dsl_flag_spec_r2.flag_vmc, pws; cbn; repeat split; reflexivity).
    destruct EHV2 as (EHV2 & EAR2 & PWS2).
    assert (MC2 : MemInvSUc librep hp F d2 st m2 c2).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d2 st m m2 _ c c2 LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact C6B| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK
                  | exact MU02| exact WM02| exact MI2| exact ST2| exact VA2| exact REL2| exact WF2| exact GZ
                  | (split; [exact GZ| exact ASTR0])    
                  | exact DST2
                  | exact E2A| exact E2H| exact E2T| exact E2B| exact E2P| exact E2C| exact E2S| exact E2N| exact EAR2| exact EHV2].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
     
    assert (PRA2 : presSU F (winArmSU F) m m2).
    { eapply (PA_minv.presSU_arm F st LA LBL m m2 _ []); [exact HP| exact AOK| exact MU02| exact WM02| | intros iv []].
      apply PA_minv.wpres_cons_V; [flia FB| flia FB|].
      apply PA_minv.wpres_cons_V; [flia FB| flia FB|].
      apply PA_minv.wpres_cons_stk; [flia FB| flia FB|].
      apply PA_minv.wpres_nil. }
     
    destruct (rw_cells_4C8_24SU psegsUS m2 AddrUS.d_sc_in _ _ _ _ SC2) as [SP21 SP24].
    rewrite sc_in_addr24 in SP21.
    replace (PDSL_STATICS + 8) with (PDSL_STATICS + 8 + 8 * Z.of_nat 0) in SP21 by (cbn; clear - F; lia).
    eapply implMD_bind.
    { eapply (STAGE F d2 st m2 c2 (ac_sp F - SU_DS_FRAME) (A1 + 16) 0%nat K_ZBUF FR fc);
        [ exact AOK | exact MC2 | exact DI2 | flia FB | exact SP21 | flia FB | right; reflexivity
        | flia FB | flia FB
        | unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
    destruct PO3 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q28 & q29 & q30 & q31 & m3 & c3 & -> & Est3 & MC3 & EH3 & EA3
                     & K23 & MF23 & DI3 & INL & INB3 & BYT3 & MU23 & WM23 & PR23).
    subst st3.
    unfold wz in *.
    rewrite (ret_pc_even SU_IB_RET_STAGE) by (unfold SU_IB_RET_STAGE; vm_compute; first [split; congruence| reflexivity]).
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & C6B3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
    lazymatch type of GZ3 with _ /\ _ => destruct GZ3 as [GZ3 ASTR3] | _ => idtac end.
    pose proof (LR_FA_READY m3 d3 (pws c3) LA3 LBL3 LR3) as FAR3. rewrite <- fa_ready_addr24 in FAR3.
    assert (L23 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [CB 112 lb2]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact L2| exact MU02| exact WM02|]| exact MU23| exact WM23|];
        cbn; flia FB. }
    assert (SC3 : rw_cells psegsUS m3 AddrUS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rw_cells_transport; [exact SC2| exact MU23| exact WM23|].
      assert (SCB : AddrUS.d_sc_in + 32 <= AddrUS.img_hi) by (vm_compute; congruence).
      cbn; flia2 FB SCB. }
     
    rewrite EWB.
    apply implM_prefix'.
    eapply (sw_stage_ret _ (ac_sp F - SU_DS_FRAME) wb (zlength inb) (A1 + 16) (A4 + 16) _ _ lb2 m3 FR fc);
      [ | | | | exact MEMI3| exact L23| exact FAR3| exact SC3|].
    1-2: unfold SU_DS_FRAME, ARM_STACK_SU, SU_V_OFF, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia.
    1: change (Z.of_N (stage_consts_r2.scr_cap 0)) with 8192 in INL; clear - INL; unfold zlength in *; lia.
    1: clear - WBR0; lia.
    intros m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4.
    apply evt_done.
     
    assert (HP4 : RMalloc_iface.RHEAP st ((ac_lb F ++ LA3) ++ LBL3) m4).
    { rewrite <- app_assoc. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU34| exact WM34|].
      constructor; [left; cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]. }
    assert (AUX4 : RMallocTree.rauxv_ok m4 (ac_ab F)).
    { eapply RMallocTree.rauxv_ok_frame; [exact AUX3| exact MU34| exact WM34|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia| constructor]. }
    assert (ERR4 := ltac:(eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34| unfold RERRNO; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia])
             : rw_cells psegsUS m4 RERRNO _).
    assert (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d3).
    { destruct AEF3 as (AR & NC & EL & (rest & RL & EXT)). unfold aef_cells.
      split; [eapply rw_cells_transport; [exact AR| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]|].
      exists rest. split; [exact RL|]. eapply rw_cells_transport; [exact EXT| exact MU34| exact WM34|].
      cbn [disjoint_from cells_size csize]; rewrite ?Nat.add_0_r; change (Z.of_nat 4096) with 4096.
      unfold PAEF_EXT; cbn [fst snd]; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia. }
     
    assert (ST4L : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME)).
    { destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST3 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia)) as [SL _].
      eapply stk_transport_disjoint; [exact SL| exact MU34| exact WM34| cbn; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, SU_V_OFF in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia]. }
    pose proof (LR_LBL_REL m3 d3 (pws c3) LA3 LBL3 LR3) as LBR3.
    pose proof (vw_sched32 _ WF3) as SCH3. pose proof (vw_alloc_n _ WF3) as AN3. pose proof (vw_cfg _ WF3) as CF3.
    pose proof (di_ids _ DI3) as IDS3.
     
    eapply implMD_bind.
    { eapply (zib_libDUSU.zib_init _ ZIB) with (LB := ac_lb F ++ LA3) (LBL := LBL3) (lo := ac_lo F) (ab := ac_ab F).
       
      - exact HP4.
      - exact C6B3.
      - exact LBR3.
      - exact AEF4.
      - exact ERR4.
      - exact AUX4.
      - exact MI4.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; exact ST4L.
      - exact CE.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; unfold ZiStmtDU.ZI_STACK_U; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - exact AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; mod24 A16.
      - exact ETP.
      - vm_compute; reflexivity.
      - exact FRM.
      - exact SCH3.
      - clear - AN3; lia.
      - clear - K23 E2N RM2. destruct K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & _).
        rewrite E3N, E2N. unfold ZiStmtDU.ZI_TICKS, ARM_TICKS_MAX in *. lia.
      - exact CF3.
      - exact IDS3.
      - exact ZF4.
      - mod24 A16.
      - bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDU.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - rewrite unsigned_lit by bnd24 AL AH CE ALO AAB AB47; bnd24 AL AH CE ALO AAB AB47.
      - unfold ZiStmtDU.ZSTRM_SIZE'; bnd24 AL AH CE ALO AAB AB47.
      - clear - B41 B44 AH. lia.
      - exact WBR0.
    }
    exact (inf_back_coreSU_mid F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SAV LOC EGP ETP FRM GZR LA LBL V REL WF CH SCR HP C6B LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ lb0 lb1 lb2 lb3 L0 L1 L2 L3 RM1 RM2 RM3 b d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 FOK BR K1P PC1 kf d2 EFL KFV REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 WBR0 EWB WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest A16 CE ALO AAB AB47 INB PKC PB PLOc IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 IMG STlo SThi m2 VA2 PB2 MI2 MU02 WM02 STlo2 SC2 ST2 DST2 EHV2 EAR2 PWS2 MC2 PRA2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 C6B3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 GZ3 ASTR3 FAR3 L23 SC3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4L LBR3 SCH3 AN3 CF3 IDS3).
  Qed.


   
  Theorem SU_A24_proof : SU_A24.SU_A24_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK24S BKK24S LR_FA_READY LR_FRAME LR_FRAME_S LR_LBL_REL LR_VM LR_WIN_GET LR_WIN_SET NOTE STAGE TW Z24S ZIB.
    exact (SU_A24_of_core inf_back_coreSU).
  Qed.
End Arm24SU.
