(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import H_frame_hdr2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold slregs, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS, S_LOOP_HEAD, S_UNREACHED, S_VOP_HEAD,
  S_DISPATCH in *.

 
Definition S03L_HDR_RA : Z := (addr! (AddrPS.f_target_run + 0x3a8)).

 
Definition l0_vmcS (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Lemma l0_wfS : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> mv_budget v + 1 < 2^64 -> vmc_wf (l0_vmcS v payload).
Proof.
  intros v payload WF LE B. pose proof (hdr_post_wf v payload WF LE) as W1. unfold l0_vmcS.
  pose proof (wf_budget _ W1) as R. cbn in R. unfold zu64 in R.
  destruct W1; split; cbn in *; try assumption; unfold zu64, zu32 in *; lia.
Qed.

 
Definition lh_fpS (SPF : Z) : list (Z * Z) := [(SPF + 496, SPF + 520); (SPF + 552, SPF + 560); (SPF + 1060, SPF + 1064)].

 
Lemma tr_LHS : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 ->
  VAT psegsS m (SPF + 480) v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> hdr_pre (SPF + 480) v payload ->
  mv_budget v <= mv_step_max v ->
   
  (mv_step_max v <= mv_budget v ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v))
                              x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_UNREACHED) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v ->
     hdr_raw (mv_prog_len v) payload (mv_pc v) = 255 ->
     VAT psegsS m' (SPF + 480) (l0_vmcS v payload) -> u8ro psegsS m' (mv_prog v) payload ->
     munch (lh_fpS SPF) m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S03L_HDR_RA) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1))
                              y12 y13 y14 y15 y16 y17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_VOP_HEAD) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v ->
     hdr_raw (mv_prog_len v) payload (mv_pc v) <> 255 ->
     VAT psegsS m' (SPF + 480) (l0_vmcS v payload) -> u8ro psegsS m' (mv_prog v) payload ->
     munch (lh_fpS SPF) m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S03L_HDR_RA) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v)))
                              (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DISPATCH) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_LOOP_HEAD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE BUD K1 K2 K3. unf. unfold S03L_HDR_RA, S_TR_FRAME in *.
  pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (munch_refl (lh_fpS SPF) m) as MU. pose proof (wmono_refl psegsS m) as WM. unfold lh_fpS in MU.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.leb_spec (mv_step_max v) (mv_budget v)) as [BGE|BLT].
  { br_t Br. clear Br. apply K1. exact BGE. }
  br_f Br. clear Br.
   
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx (SPF + 480) v) by (vat_close; exact V) end. clear V.
  call (P_dsl_frame_hdr_spec (SPF + 480) v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. try clear PB. rename PC into V. rename POST into PB. rename MI0 into MI.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
  vat_open V. unfold hdr_post_vmc in V. vmcbn_in V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (hdr_raw (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
  - br_f Br. clear Br. rewrite E255.
    eapply K2; [exact BLT| exact E255| unfold l0_vmcS, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    eapply K3; [exact BLT| exact N255| unfold l0_vmcS, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
Qed.
