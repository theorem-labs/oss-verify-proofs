(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Abbreviation mem := (word -> option byte).

 
Local Ltac beq_dec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = false)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_neq; lia)
            | assert (K : bv_eqb x y = true)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_eq; lia) ];
      rewrite K; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = false)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_neq; lia)
            | assert (K : bv_eqb x y = true)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_eq; lia) ];
      rewrite K; cbv iota; cbn [negb]; clear K
  end.

 
Lemma gzvu2_land7_aligned : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzVprintfWalkUa2S.

Lemma gzv_to_error_machineU : gzv_to_error_machineU_stmt.
Proof.
  unfold gzv_to_error_machineU_stmt.
  intros until P. intros Ha0 Hp P8 Hp2 Hc L1 L2 L3 L4 RM RE RA ST LO0 LOSP SPHI SP16 PSP MI HM Hcond HP.
  unfold gz_s32 in RM, RE, RA. unfold GZ_WRITE in HM.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. carve_frame 48%nat ST.
  zstep. zstep. zstep. zstep. zstep.
  zstep.
  zstep. beq_dec.
   
  zstep.
  zstep. rewrite (gzvu2_land7_aligned (bv_unsigned a0) ltac:(lia) P8).
  zstep. beq_dec.
   
  zstep. zstep. zstep. zstep.
  beq_dec.
   
  zstep. zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | exact FR | exact Hc].
  - beq_dec.
    zstep. zstep.
    destruct Hcond as [Hc0 | HA]; [exfalso; exact (N0 Hc0) |].
    beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | exact FR | exact Hc].
Qed.

Lemma gzv_after_error_machineU : gzv_after_error_machineU_stmt.
Proof.
  unfold gzv_after_error_machineU_stmt.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 SZ SZ31 HZ HNZ.
  unfold gz_u32 in SZ.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 100))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 100))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. rewrite (sx32_small (gz_size g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_size g) 0) as [E0 | N0].
  - beq_dec. zstep. zstep. apply evt_done. apply HZ. exact E0.
  - beq_dec. apply evt_done. apply HNZ. exact N0.
Qed.

Lemma gzv_after_m1_machineU : gzv_after_m1_machineU_stmt.
Proof.
  unfold gzv_after_m1_machineU_stmt.
  intros k next sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m r P
    HK Ha0 Hr HM1 HN1.
  destruct HK as [[-> ->] | [-> ->]].
  - replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 116))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 116))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [E1 | N1].
    + beq_dec. apply evt_done. apply HM1. exact E1.
    + beq_dec. apply evt_done. apply HN1. exact N1.
  - replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 140))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 140))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [E1 | N1].
    + beq_dec. apply evt_done. apply HM1. exact E1.
    + beq_dec. apply evt_done. apply HN1. exact N1.
Qed.

Lemma gzv_skip_test_machineU : gzv_skip_test_machineU_stmt.
Proof.
  unfold gzv_skip_test_machineU_stmt.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 SK HZ HNZ.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep.
  zstep.
  destruct (Z.eq_dec (gz_skip g) 0) as [E0 | N0].
  - beq_dec. apply evt_done. apply HNZ. exact E0.
  - beq_dec. zstep. zstep. apply evt_done. apply HZ. exact N0.
Qed.

Lemma gzv_ret_err_machineU : gzv_ret_err_machineU_stmt.
Proof.
  unfold gzv_ret_err_machineU_stmt.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE FR ST LO0 LOSP SPHI PSP MI HP.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  apply HP. exact ST.
Qed.

Lemma gzv_epilogue_machineU : gzv_epilogue_machineU_stmt.
Proof.
  unfold gzv_epilogue_machineU_stmt.
  intros until P. intros FR ST LO0 LOSP SPHI MI HP.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  apply HP. exact ST.
Qed.
