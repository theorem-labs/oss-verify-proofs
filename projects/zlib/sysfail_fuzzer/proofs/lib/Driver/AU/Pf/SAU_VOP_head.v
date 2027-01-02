(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition SAU_V_SHORT : Z := (addr! (AddrAUS.f_target_run + 0x4c4)).
Definition SAU_V_U8_RET : Z := (addr! (AddrAUS.f_target_run + 0x560)).
Definition SAU_V_SHORT_RET : Z := (addr! (AddrAUS.f_target_run + 0x4ec)).
Definition SAU_V_ALLOCS_RET : Z := (addr! (AddrAUS.f_target_run + 0x6b8)).

Section Head.
  Context {rc : runConstT}.

  Definition VOP_nonempty_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> mv_frame_end v <> mv_pc v ->
    VAT psegsAUS m V v -> vmc_wf v -> rng RNG V VSIZE ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (wz SAU_V_U8_RET) x5 x6 x7 (wz V) (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_VOP_HEAD) fc None m (seg_rom psegsAUS)).

  Definition VOP_empty_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> mv_frame_end v = mv_pc v ->
    VAT psegsAUS m V v -> vmc_wf v -> rng RNG V VSIZE ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz (mv_pc v)) (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_V_SHORT) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_VOP_HEAD) fc None m (seg_rom psegsAUS)).

  Definition VOP_short_join_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) 
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_JOIN) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_V_SHORT_RET) fc None m (seg_rom psegsAUS)).

  Definition VOP_allocs_join_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) 
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_JOIN) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (wz SAU_V_ALLOCS_RET) fc None m (seg_rom psegsAUS)).
  Lemma VOP_nonemptySAU : VOP_nonempty_stmtSAU.
  Proof.
    unfold VOP_nonempty_stmtSAU. intros until x31. intros VI VB NE V0 WF RV K.
    unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
    unfold zu64 in R1, R2. unfold SAU_VOP_HEAD. vat_open V0.
    zstep. zstep. zstep. brF_t Br. clear Br.
    zstep. zstep. unfold SAU_V_U8_RET in K. exact K.
  Qed.
  Lemma VOP_emptySAU : VOP_empty_stmtSAU.
  Proof.
    unfold VOP_empty_stmtSAU. intros until x31. intros VI VB EQ V0 WF RV K.
    unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
    unfold zu64 in R1, R2. unfold SAU_VOP_HEAD. vat_open V0.
    zstep. zstep. zstep. rewrite EQ. brF_f Br. clear Br.
    unfold SAU_V_SHORT in K. rewrite EQ in K. exact K.
  Qed.
  Lemma VOP_short_joinSAU : VOP_short_join_stmtSAU.
  Proof.
    unfold VOP_short_join_stmtSAU. intros until x31. intros K.
    unfold lregs0SAU in *. unfold SAU_V_SHORT_RET. zstep.
    apply ExecF.evtF_done. unfold SAU_JOIN in K. exact K.
  Qed.
  Lemma VOP_allocs_joinSAU : VOP_allocs_join_stmtSAU.
  Proof.
    unfold VOP_allocs_join_stmtSAU. intros until x31. intros K.
    unfold lregs0SAU in *. unfold SAU_V_ALLOCS_RET. zstep.
    apply ExecF.evtF_done. unfold SAU_JOIN in K. exact K.
  Qed.
End Head.
