(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitCellU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitBadU ZdInitRawHzU ZdInitRawZcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
Definition bad_post_zc (j0 j1 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv : Z) (ms' : machine_state) : Prop :=
  exists (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' : word),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m1 (seg_rom psegsUS)
    /\ mem_inv psegsUS m1 /\ stk psegsUS m1 lo (bv_unsigned sp) /\ rw_cells psegsUS m1 pv (zs_msg0_hz AddrUS.f_zcalloc AddrUS.f_zcfree j0 j1)
    /\ munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1 /\ wmono psegsUS m m1.

Ltac bad_exit_zc :=
  eapply evt_cut; [eapply ZdInitRawU.init2_ret; [eassumption| lia| unfold ZdInitRawU.di_frame; eassumption]|];
  let ms := fresh "ms" in let E := fresh "E" in let STx := fresh "STx" in
  intros ms (E & STx); subst ms; apply evt_done; unfold bad_post_zc;
  do 11 eexists; split; [reflexivity|];
  split; [eassumption|]; split; [exact STx|]; split; [eassumption|]; split; eassumption.


Ltac seg0b_go_zc :=
  eapply init2_seg0b_bad; [lia| lia| lia| first [left; reflexivity| right; reflexivity]| lia| intros ? ?; bad_exit_zc].

 
Lemma init2_bad_zc : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z) (j0 j1 : list byte),
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsUS m pv (zs_zc j0 j1) -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> AddrUS.img_hi <= lo ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = true ->
  evt psegsUS (bad_post_zc j0 j1 m F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrUS.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_deflateInit2_) fc None m (seg_rom psegsUS)).
Proof.
  intros until j1. intros MI ST LOSP ZS PV0 PVH PV8 PVS PVI IMG LR WR MR SR DB.
  pose proof (di_bad_cases _ _ _ _ DB) as DBC. clear DB.
  unfold zs_zc in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  carve_frame 80%nat ST.
   
  do 11 zstep.
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
   
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
   
  zstep. zstep. zstep. br_t B5. try clear B5.
   
  zstep. zstep. zstep. zstep. zstep. zstep. br_f B6. try clear B6.
   
  zstep. zstep. zstep.
   
  zstep. zstep.
  unfold di_level, di_wrap, di_wb in DBC.
  destruct (Z.eq_dec level (-1)) as [L1|L1].
  -  
    br_f B7. try clear B7. zstep. zstep.
    rewrite (proj2 (Z.eqb_eq level Z_DEFAULT_COMPRESSION) L1) in DBC. cbv beta iota in DBC.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    +  
      br_f B8. try clear B8. zstep. zstep.
      destruct (Z_lt_le_dec wb (-15)) as [W15|W15]; [br_t B9; bad_exit_zc|].
      br_f B9. try clear B9.
       
      zstep. zstep. rewrite ZdInitRawU.negw_small by lia. zstep. zstep. zstep.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in DBC. cbv beta iota in DBC.
      destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
      2-3: br_f B10; zstep; bad_exit_zc.
      br_t B10. try clear B10. seg0b_go_zc.
    + br_t B8. try clear B8.
       
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      *  
        br_f B9. try clear B9.
        zstep. try rewrite (Z.mod_small wb 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_f B10; zstep; bad_exit_zc.
        br_t B10. try clear B10. seg0b_go_zc.
      *  
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_t B10; bad_exit_zc.
        br_f B10. try clear B10. seg0b_go_zc.
  - br_t B7. try clear B7.
    rewrite (proj2 (Z.eqb_neq level Z_DEFAULT_COMPRESSION) L1) in DBC. cbv beta iota in DBC.
     
    zstep.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + br_t B8. try clear B8. zstep. zstep.
      destruct (Z_lt_le_dec wb (-15)) as [W15|W15]; [br_t B9; bad_exit_zc|].
      br_f B9. try clear B9.
      zstep. zstep. rewrite ZdInitRawU.negw_small by lia. zstep. zstep. zstep.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in DBC. cbv beta iota in DBC.
      destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
      2-3: br_f B10; zstep; bad_exit_zc.
      br_t B10. try clear B10. seg0b_go_zc.
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. try rewrite (Z.mod_small wb 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_f B10; zstep; bad_exit_zc.
        br_t B10. try clear B10. seg0b_go_zc.
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_t B10; bad_exit_zc.
        br_f B10. try clear B10. seg0b_go_zc.
Qed.
