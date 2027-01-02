(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_head.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Definition VOP_short_vmcSAU (v : vmc) : vmc :=
  match v with
  | VMC prog len pc off fe cfg cfglen reps terse maxsteps budget steps ok liberr skip saw last
        chk fail _ base outb outw digest seed arena live h bits tail scratch =>
    VMC prog len pc off fe cfg cfglen reps terse maxsteps budget steps ok liberr skip saw last
        (chk + 1) (fail + 1) 1 base outb outw digest seed arena live h bits tail scratch
  end.

Section NoteWalk.
  Context {rc : runConstT}.

  Definition VOP_short_note_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB fmt : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= SP -> SP + 216 <= 2^64 ->
    (V + VSIZE <= SP + 208 \/ SP + 216 <= V) ->
    mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
    VAT psegsAUS m V v -> vmc_wf v -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (SP + 208) [C8 (wz fmt)] -> rng RNG V VSIZE -> rng RNG (SP + 208) 8 ->
    (forall m', VAT psegsAUS m' V (VOP_short_vmcSAU v) -> munch [(V + 120, V + 140)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (SP + 208) [C8 (wz fmt)] ->
       ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (wz SAU_V_SHORT_RET) x5 x6 x7 (wz V) (wz fmt) x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz AddrAUS.f_dsl_vnote) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_V_SHORT) fc None m (seg_rom psegsAUS)).

  Definition VOP_allocs_call_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (wz (addr! (AddrAUS.f_target_run + 0x6a4))) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz AddrAUS.f_tramp_alloc_count) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz (addr! (AddrAUS.f_target_run + 0x6a0))) fc None m (seg_rom psegsAUS)).

  Definition VOP_allocs_note_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB fmt an : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= SP -> SP + 96 <= 2^64 -> 0 <= an < 2^31 ->
    VAT psegsAUS m V v -> vmc_wf v -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (SP + 88) [C8 (wz fmt)] -> rng RNG V VSIZE -> rng RNG (SP + 88) 8 ->
    (forall y12 : word, bv_unsigned y12 mod 2^32 = (an - mv_alloc_base v) mod 2^32 ->
       ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (wz SAU_V_ALLOCS_RET) x5 x6 x7 (wz V) (wz fmt) y12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz AddrAUS.f_dsl_vnote) fc None m (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz an) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz (addr! (AddrAUS.f_target_run + 0x6a4))) fc None m (seg_rom psegsAUS)).
  Lemma VOP_short_noteSAU : VOP_short_note_stmtSAU.
  Proof.
    unfold VOP_short_note_stmtSAU. intros until x31. intros VI VB S0 SB SEP B1 B2 V0 WF MI SLF RV RS K.
    unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 120, V + 140)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (wf_n_chk v WF) as R3. pose proof (wf_n_fail v WF) as R4. unfold zu64 in R3, R4.
    unfold SAU_V_SHORT. vat_open V0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold SAU_V_SHORT_RET in K. eapply K; [|eassumption|eassumption|eassumption|eassumption].
    destruct v. cbn [VOP_short_vmcSAU]. vat_close; eassumption.
  Qed.

  Lemma VOP_allocs_callSAU : VOP_allocs_call_stmtSAU.
  Proof.
    unfold VOP_allocs_call_stmtSAU. intros until x31. intro K. unfold lregs0SAU in *. zstep. exact K.
  Qed.

Local Lemma swrap32_mod32_noteSAU : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
  replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
  apply Z_mod_plus_full.
Qed.
Local Lemma mod64_mod32_noteSAU : forall z, (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. intros z. symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia|]. exists (2^32). reflexivity. Qed.
Local Lemma subw_mod32_noteSAU : forall n ab, bv_unsigned (Z_to_bv 64 (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab))))) mod 2^32 = (n - ab) mod 2^32.
Proof.
  intros n ab. unfold sx32. rewrite !unsigned_lit_wrap. rewrite mod64_mod32_noteSAU, swrap32_mod32_noteSAU.
  rewrite Zminus_mod. rewrite mod64_mod32_noteSAU, swrap32_mod32_noteSAU, mod64_mod32_noteSAU. rewrite <- Zminus_mod. reflexivity.
Qed.

  Lemma VOP_allocs_noteSAU : VOP_allocs_note_stmtSAU.
  Proof.
    unfold VOP_allocs_note_stmtSAU. intros until x31. intros VI VB S0 SB AN V0 WF MI SLF RV RS K.
    unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1. vat_open V0.
    zstep. zstep. zstep. zstep. zstep.
    unfold SAU_V_ALLOCS_RET in K. eapply K. apply subw_mod32_noteSAU.
  Qed.
End NoteWalk.
