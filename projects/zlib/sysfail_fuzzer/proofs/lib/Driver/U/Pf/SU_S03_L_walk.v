(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_frame_hdr_spec_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_LOOP_HEAD, SU_UNREACHED, SU_VOP_HEAD, SU_DISPATCH, SU_VH_OFF, SU_VH_END in *.

 
Lemma hbyte_rangeSU : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte_r2 pl payload pc) < 256 /\ pc <= snd (hbyte_r2 pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte_r2. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma frame_hdr_fun_boundsSU : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw_r2 pl payload pc0 < 256 /\ pc0 <= hdr_pc_r2 pl payload pc0 <= hdr_fe_r2 pl payload pc0 /\ hdr_fe_r2 pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2.
  pose proof (hbyte_rangeSU pl payload pc0 H0) as [R1 P1].
  destruct (hbyte_r2 pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_rangeSU pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte_r2 pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_rangeSU pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte_r2 pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_rangeSU pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte_r2 pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

 
Definition l0_vmcSU (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc_r2 v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

 
Definition lh_fpSU (SPF : Z) : list (Z * Z) := [(SPF + 448, SPF + 472); (SPF - 32, SPF); (SPF + 504, SPF + 512); (SPF + 1012, SPF + 1016)].

 
Lemma tr_LXSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m ->
  mv_step_max v <= mv_budget v ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v)) x12 x13 x14 x15 x16 x17
                       x20 x25 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_UNREACHED) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_LOOP_HEAD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI EXH K. unfold SU_TR_FRAME in SPB. unf.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
   
  zstep. zstep. zstep. br_t Br. clear Br.
  exact K.
Qed.



Section WalkH.
  Hypothesis dsl_frame_hdr_spec_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.dsl_frame_hdr_spec_r2_stmt.

  Lemma tr_LHSU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 ->
    VAT psegsUS m (SPF + 432) v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> fetch_pre_r2 (SPF + 432) v payload ->
    stk psegsUS m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    mv_budget v < mv_step_max v ->
     
    (forall (m' : word -> option byte) (y12 y13 : word), hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = 255 ->
       VAT psegsUS m' (SPF + 432) (l0_vmcSU v payload) -> u8ro psegsUS m' (mv_prog v) payload -> stk psegsUS m' lo SPF ->
       munch (lh_fpSU SPF) m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x250))) x3 x4 x5 x6 x7 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1))
                            y12 y13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 SU_VOP_HEAD) fc None m' (seg_rom psegsUS))) ->
     
    (forall (m' : word -> option byte) (y12 y13 : word), hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) <> 255 ->
       VAT psegsUS m' (SPF + 432) (l0_vmcSU v payload) -> u8ro psegsUS m' (mv_prog v) payload -> stk psegsUS m' lo SPF ->
       munch (lh_fpSU SPF) m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x250))) x3 x4 x5 x6 x7
                            (Z_to_bv 64 (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 (mv_budget v + 1))
                            y12 y13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 SU_DISPATCH) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_LOOP_HEAD) fc None m (seg_rom psegsUS)).
  Proof using dsl_frame_hdr_spec_r2.
    intros until x31. intros SP0 SPB V PB MI PRE ST LO32 PLO BLT K2 K3.
    unfold SU_TR_FRAME in SPB. unf.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (munch_refl (lh_fpSU SPF) m) as MU. pose proof (wmono_refl psegsUS m) as WM. unfold lh_fpSU in MU.
    pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
    unfold zu64 in R1, R2, R3, R4.
    vat_open V.
     
    zstep. zstep. zstep. br_f Br. clear Br.
     
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsUS mx (SPF + 432) v) by (vat_close; exact V) end. clear V.
    call (dsl_frame_hdr_spec_r2 SPF (SPF + 432) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| exact PLO|].
    clear V1. try clear PB. rename PC into V. rename PC0 into PB. rename POST into ST. rename MI0 into MI.
    pose proof (frame_hdr_fun_boundsSU (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    vat_open V. unfold hdr_post_vmc_r2 in V. vmcbn_in V.
     
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
    - br_f Br. clear Br. rewrite E255.
      eapply K2; [exact E255| unfold l0_vmcSU, hdr_post_vmc_r2; vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
    - br_t Br. clear Br.
      eapply K3; [exact N255| unfold l0_vmcSU, hdr_post_vmc_r2; vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
  Qed.
End WalkH.
