(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWRA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_MN_SHORT : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x1b8).
Definition A_MN_OVER : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x1d4).
Definition A_MN_HRUN : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x120).
Definition A_MN_FREE : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x1f4).
Definition A_MN_TR_RA' : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x174).
Definition A_MN_CNT_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x184).
Definition A_MN_TAI : Z := Eval vm_compute in (AddrAUS.f_target_alloc_init).
Definition A_MN_TRUN : Z := AddrAUS.f_target_run.
Definition A_MN_FWRITE_TR : Z := AddrAUS.f___interceptor_trampoline_fwrite.

Section Segs.
  Variables (RNG : footprint) (Q : machine_state -> Prop) (usp : Z) (gp tp : word) (F : bvmap 5 word) (fc : bv 32).
  Hypothesis USP : HIGHMEM_LO <= usp - 128 /\ usp + 192 <= 2 ^ 47.
  Local Notation SP := (wz (usp + -128)).

   
  Lemma A_mn_hshort : forall (len : Z) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= len <= 5 ->
    rw_cells psegsAUS m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegsAUS m A_STDERR_CONST [C8 (wz RSTDERR)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_FREE) SP gp tp t0 t1 t2 s0 s1 (wz A_MSG_SHORT) (wz 31) (wz 1) (wz RSTDERR) a4 a5 a6 a7
                              s2 (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_FWRITE_TR) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_CL_RA) fc None m (seg_rom psegsAUS)).
  Proof using .
    intros until m. intros HL GOT SC RIMG K.
    unfold A_MN_CL_RA, A_MN_FREE, A_MN_FWRITE_TR, A_GOT_STDERR, A_STDERR_CONST, A_MSG_SHORT in *.
    zstep. zstep. brz. do 9 zstep. exact K.
  Qed.

   
  Lemma A_mn_hover : forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    rw_cells psegsAUS m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegsAUS m A_STDERR_CONST [C8 (wz RSTDERR)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_FREE) SP gp tp t0 t1 t2 s0 s1 (wz A_MSG_OVER) (wz 31) (wz 1) (wz RSTDERR) a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_FWRITE_TR) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_OVER) fc None m (seg_rom psegsAUS)).
  Proof using .
    intros until m. intros GOT SC RIMG K.
    unfold A_MN_OVER, A_MN_FREE, A_MN_FWRITE_TR, A_GOT_STDERR, A_STDERR_CONST, A_MSG_OVER in *.
    do 8 zstep. exact K.
  Qed.

   
  Lemma A_mn_hfree : forall (A : Z) (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_EPI) SP gp tp t0 t1 t2 s0 (wz A) (wz A) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_FREE) fc None m (seg_rom psegsAUS)).
  Proof using .
    intros until m. intros K.
    unfold A_MN_FREE, A_MN_EPI, A_mnPcA.AMAIN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM in *.
    do 2 zstep. exact K.
  Qed.

   
  Lemma A_mn_hcfg : forall (A len L : Z) (d0 d1 : byte) (rest : list byte)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    6 <= len -> 0 <= A -> A + len <= 2 ^ 47 -> L = Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767 ->
    bytes_at psegsAUS m A (d0 :: d1 :: rest) -> rng RNG A 2 ->
    (len < 6 + L -> forall a0' a1' : word,
       evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0' a1' a2 a3 a4 a5 a6 a7
                                 (wz L) (wz len) s4 (wz (DriverByteFacts.sx8 (bv_unsigned d1))) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (wz A_MN_OVER) fc None m (seg_rom psegsAUS))) ->
    (6 + L <= len -> forall a0' a1' : word,
       evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0' a1' a2 a3 a4 a5 a6 a7
                                 (wz L) (wz len) s4 (wz (DriverByteFacts.sx8 (bv_unsigned d1))) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (wz A_MN_HRUN) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_CL_RA) fc None m (seg_rom psegsAUS)).
  Proof using .
    intros until m. intros HL HA HAL EL BLK RA KO KR.
    unfold A_MN_CL_RA, A_MN_OVER, A_MN_HRUN in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range d0) as Rd0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range d1) as Rd1.
    zstep. zstep. brz.
    pose proof (u8ro_read psegsAUS m _ _ 1 d1 (wa (A + 1)) BLK eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read psegsAUS m _ _ 0 d0 (wa (A + 0)) BLK eq_refl ltac:(lia) eq_refl) as R0.
    zstep. clear R0. cbv beta.
    zstep. zstep. zstep.
    replace (bv_unsigned (sxb d1)) with ((DriverByteFacts.sx8 (bv_unsigned d1)) mod 2^64)
      by (unfold sxb; rewrite Z_to_bv_unsigned, DriverByteFacts.signed_byte; reflexivity).
    rewrite (DriverByteFacts.cfg15_Z _ _ Rd0 Rd1). rewrite <- EL.
    assert (RL : 0 <= L < 32768) by (rewrite EL, DriverByteFacts.land15_mod; apply Z.mod_pos_bound; lia).
    replace (sxb d1) with (Z_to_bv 64 (DriverByteFacts.sx8 (bv_unsigned d1)))
      by (unfold sxb; rewrite DriverByteFacts.signed_byte; reflexivity).
    zstep. zstep. brz.
    - apply KO; [lia].
    - apply KR; [lia].
  Qed.

  

  Lemma A_mn_hrun : forall (A len L lo : Z) (q0 q1 q2 q3 : byte) (rest' pad : list byte) (ob oa : byte) (obits on : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= A -> 0 <= L -> 6 + L <= len -> A + len <= 2 ^ 47 -> length pad = 3%nat ->
    bytes_at psegsAUS m (A + 2 + L) (q0 :: q1 :: q2 :: q3 :: rest') -> rng RNG (A + 2 + L) 4 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (usp + -128 - lo) ->
    stk psegsAUS m lo (usp + -128) -> lo <= usp - 128 - 16 -> AddrAUS.img_hi <= lo -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m PAEF_BLOCK [C1 ob; CB 3 pad; C4 obits; C4 on] ->
    rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 oa] ->
    (forall (m' : word -> option byte) (a4' : word),
       rw_cells psegsAUS m' PAEF_BLOCK
         [C1 (Z_to_bv 8 1); CB 3 pad;
          C4 (wz (bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216));
          C4 (wz 0)] ->
       rw_cells psegsAUS m' AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)] ->
       munch [(usp + -144, usp + -128); (PAEF_BLOCK, PAEF_BLOCK + 12);
              (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (usp + -128) ->
       evtF psegsAUS RNG Q (MS (mkR (wz A_MN_TR_RA') SP gp tp t0 t1 t2 (wz (A + 2)) (wz A)
                                 (wz (A + 2)) (wz L) (wz (A + 6 + L)) (wz (len - 6 - L)) a4' a5 a6 a7
                                 (wz L) (wz (A + 6 + L)) (wz (len - 6 - L)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (wz A_MN_TRUN) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              (wz L) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_HRUN) fc None m (seg_rom psegsAUS)).
  Proof using USP.
    intros until m. intros HA HL HLEN HAL HPAD QB RQ RIMG RSTK ST LO LOI MI PBK DSL K.
    destruct USP as [U0 U1]. unfold HIGHMEM_LO in U0.
    unfold A_MN_HRUN, A_MN_TR_RA', A_MN_TRUN in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range q0) as Rq0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range q1) as Rq1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range q2) as Rq2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range q3) as Rq3.
    assert (SH1 : 0 <= Z.shiftl (bv_unsigned q1) 8 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH2 : 0 <= Z.shiftl (bv_unsigned q2) 16 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH3 : 0 <= Z.shiftl (bv_unsigned q3) 24 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    remember (bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216) as BM eqn:EBM.
    unfold PAEF_BLOCK in PBK |- *.
    pose proof (munch_refl [(usp + -128 - 16, usp + -128); (AddrAUS.d_tramp_armed, AddrAUS.d_tramp_armed + 12);
                            (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    zstep. zstep.
    pose proof (u8ro_read psegsAUS m _ _ 1 q1 (wa (A + 2 + L + 1)) QB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read psegsAUS m _ _ 0 q0 (wa (A + 2 + L)) QB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
    zstep. clear R0. cbv beta.
    pose proof (u8ro_read psegsAUS m _ _ 2 q2 (wa (A + 2 + L + 2)) QB eq_refl ltac:(lia) eq_refl) as R2.
    zstep. clear R2. cbv beta.
    pose proof (u8ro_read psegsAUS m _ _ 3 q3 (wa (A + 2 + L + 3)) QB eq_refl ltac:(lia) eq_refl) as R3.
    zstep. clear R3. cbv beta.
    do 9 zstep.
     
    zstep. zstep. carve_frame 16%nat ST. zstep. zstep.
     
    do 7 zstep.
     
    do 4 zstep. zstep. release_frame FR ST (usp + -128). zstep.
     
    do 5 zstep.
    replace (wz (A + 2 + L + 4)) with (wz (A + 6 + L)) by (f_equal; lia).
    replace (wz (len - L + -6)) with (wz (len - 6 - L)) by (f_equal; lia).
    assert (BL : 0 <= BM < 2 ^ 32) by (subst BM; lia).
    eapply K; [| eassumption| eassumption| eassumption| eassumption| eassumption].
    refine (Stdio_pure.rw_cells_C4_eq psegsAUS _ _ [C1 (Z_to_bv 8 1); CB 3 pad] _ (wz BM) [C4 (wz 0)] _ PBK).
    rewrite (unsigned_lit BM) by lia. rewrite (Z.mod_small BM) by lia.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
    rewrite (DriverByteFacts.bm_low32 _ _ _ _ Rq0 Rq1 Rq2 Rq3). exact (eq_sym EBM).
  Qed.

   
  Lemma A_mn_dtail_nc : forall (c1 status : Z)
      (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= c1 < 128 -> 0 <= status < 2 ^ 31 ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 (wz status) s1 (wz status) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 (wz c1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_FREE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 (wz c1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_TR_RA') fc None m (seg_rom psegsAUS)).
  Proof using .
    intros until m. intros HC HS K. unfold A_MN_TR_RA', A_MN_FREE in *.
    zstep. brz. zstep. zstep. exact K.
  Qed.

   
  Lemma A_mn_dtail_c : forall (c1 n : Z) (bits : word)
      (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    128 <= c1 < 256 -> 0 <= n < 2 ^ 31 ->
    rw_cells psegsAUS m (PAEF_BLOCK + 4) [C4 bits; C4 (wz n)] -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall a0' a1' : word,
       evtF psegsAUS RNG Q (MS (mkR (wz A_MN_CNT_RA) SP gp tp t0 t1 t2 (wz (if n <? 251 then n else 251)) s1 a0' a1' a2 a3 a4 a5 a6 a7
                                 s2 s3 s4 (wz (c1 - 256)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (wz A_MN_FREE) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 (wz (c1 - 256)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_TR_RA') fc None m (seg_rom psegsAUS)).
  Proof using .
    intros until m. intros HC HN NC RIMG K. unfold A_MN_TR_RA', A_MN_FREE, PAEF_BLOCK in *.
    assert (E5 : wz (c1 - 256) = wz (c1 - 256 + 2 ^ 64)).
    { rewrite <- (Z_to_bv_mod64 (c1 - 256)), <- (Z_to_bv_mod64 (c1 - 256 + 2 ^ 64)). f_equal.
      Z.div_mod_to_equations. lia. }
    rewrite E5 in K |- *.
    match type of NC with rw_cells _ _ ?Ad _ => replace Ad with AddrAUS.d_tramp_bits32%Z in NC by reflexivity end.
    zstep. brz.
     
    zstep. zstep. zstep. zstep.
    replace (sx32 (Z_to_bv 64 n)) with (Z_to_bv 64 n : word)
      by (unfold sx32; f_equal; rewrite unsigned_lit by lia; rewrite swrap32_id by lia; reflexivity).
    zstep.
     
    zstep. zstep. zstep. brz.
    - assert (E : (n <? 251) = true) by (apply Z.ltb_lt; lia). rewrite E in K. apply K.
    - zstep. zstep. assert (E : (n <? 251) = false) by (apply Z.ltb_ge; lia). rewrite E in K. apply K.
  Qed.
End Segs.
