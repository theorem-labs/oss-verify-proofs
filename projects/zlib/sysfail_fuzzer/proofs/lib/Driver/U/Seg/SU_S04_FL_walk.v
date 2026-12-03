(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_DISPATCH, SU_JOIN, SU_DRET, SU_DENTRY, SU_VH_OFF, SU_VH_END in *.

 
Definition inc_stepsSU (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma inc_stepsSU_wf : forall v, vmc_wf v -> mv_steps v + 1 < 2^64 -> vmc_wf (inc_stepsSU v).
Proof. intros v WF B. pose proof (wf_steps v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption. unfold zu64. lia. Qed.

 
Definition acct_vmcSU (op rc : Z) (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v)
      (if rc =? 0 then mv_n_ok v + 1 else mv_n_ok v)
      (if rc =? 1 then mv_n_liberr v + 1 else mv_n_liberr v)
      (if (rc =? 0) || (rc =? 1) then mv_n_skip v else mv_n_skip v + 1)
      (if rc =? 1 then 1 else mv_saw_liberr v)
      rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (DslBytes.fnv_fold (mv_digest v) [op; rc]) (mv_rng v)
      (mv_arena v) (mv_live v) (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

 
Lemma fnv2_SU : forall h op rc,
  Z_to_bv 64 (Z.lxor (Z.land (Z.lxor h op * 1099511628211) 18446744073709551615) rc * 1099511628211)
  = Z_to_bv 64 (DslBytes.fnv_fold h [op; rc]).
Proof.
  intros h op rc. unfold DslBytes.fnv_fold, DslBytes.fnv_step, DslBytes.m64, DslBytes.ones64, DslBytes.fnv_prime. cbn [fold_left].
  rewrite (Z.mul_comm (Z.lxor h op)).
  change 18446744073709551615 with (Z.ones 64).
  rewrite (Z.land_ones (1099511628211 * Z.lxor (Z.land (1099511628211 * Z.lxor h op) (Z.ones 64)) rc)) by lia.
  rewrite Z_to_bv_mod64. f_equal. lia.
Qed.

 
Lemma op_mod59_SU : forall raw, 0 <= raw < 256 ->
  Z.land (Z.land (bv_swrap 32 (raw - Z.land (Z.shiftr (Z.land (Z.land raw 255 * 139) 18446744073709551615) 13 * 59)
                                         18446744073709551615)) 18446744073709551615) 255 = raw mod 59.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land (Z.land (bv_swrap 32 (r - Z.land (Z.shiftr (Z.land (Z.land r 255 * 139) 18446744073709551615) 13 * 59)
                                         18446744073709551615)) 18446744073709551615) 255 =? r mod 59) ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

 
Lemma tr_DCSU : forall (Q : machine_state -> Prop) (SPF rep raw : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> 0 <= raw < 256 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v ->
  mv_steps v + 1 < 2^64 -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (y12 : word),
     VAT psegsUS m' (SPF + 432) (inc_stepsSU v) -> munch [(SPF + 512, SPF + 520)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_DRET) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 (raw mod 59)) y12
                              (Z_to_bv 64 59) x14 x15 x16 x17 (Z_to_bv 64 (raw mod 59)) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DENTRY) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_DISPATCH) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RB V WF SB MI K. unfold SU_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 512, SPF + 520)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (wf_steps v WF) as R1. unfold zu64 in R1.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (op_mod59_SU raw RB).
  eapply K; [unfold inc_stepsSU; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

 
Lemma tr_ACSU : forall (Q : machine_state -> Prop) (SPF rep rcv op : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> 0 <= rcv <= 2 -> 0 <= op < 59 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v ->
  mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegsUS m' (SPF + 432) (acct_vmcSU op rcv v) -> munch [(SPF + 520, SPF + 552); (SPF + 592, SPF + 600)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 y10 y11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 op) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_JOIN) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 op) x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_DRET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RB OB V WF B1 B2 B3 MI K. unfold SU_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 520, SPF + 552); (SPF + 592, SPF + 600)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (wf_digest v WF) as R1. pose proof (wf_n_ok v WF) as R2. pose proof (wf_n_liberr v WF) as R3.
  pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  assert (RC : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
  vat_open V.
  destruct RC as [ E | [ E | E ] ]; subst rcv.
  - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite fnv2_SU in V.
    zstep. br_f Br. clear Br. zstep. br_f Br. clear Br.
    zstep. zstep. zstep. zstep.
    eapply K; [unfold acct_vmcSU; cbn [Z.eqb orb]; vat_close; exact V| exact MU| exact WM| exact MI].
  - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite fnv2_SU in V.
    zstep. br_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [unfold acct_vmcSU; cbn [Z.eqb orb]; vat_close; exact V| exact MU| exact WM| exact MI].
  - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite fnv2_SU in V.
    zstep. br_f Br. clear Br. zstep. br_t Br. clear Br.
    zstep. zstep. zstep. zstep.
    eapply K; [unfold acct_vmcSU; cbn [Z.eqb orb]; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.
