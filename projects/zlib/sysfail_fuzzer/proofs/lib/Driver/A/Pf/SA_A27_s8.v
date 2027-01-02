(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s2_stmt SA_A27_s7_stmt SA_A27_s8_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S8Pf.
  Context {rc : runConstT}.

   
  Lemma sa27s8_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

  Lemma sa27_s8 : sa27_s8_stmt.
  Proof.
    unfold sa27_s8_stmt.
    intros Q RNG SP S1 vA C nn m F fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 CR NR MI C40 HS1 S1T FS K.
    pose proof (rw_cells_bound _ _ _ _ C40) as C40B. cbn [cells_size csize Nat.add] in C40B.
    unfold SA27_RET_NOTE.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply sa27s8_evtF_eq; [exact K| reflexivity].
  Qed.

  Lemma sa27_s9 : sa27_s9_stmt.
  Proof.
    unfold sa27_s9_stmt.
    intros Q RNG SP S1 vA C nn kind m F fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x25 x26 x27 x28 x29
      x30 x31 K.
    unfold SA27_RET_REP.
    zstep. zstep. zstep. zstep. zstep.
    eapply sa27s8_evtF_eq; [exact K| reflexivity].
  Qed.

  Lemma sa27_s10 : sa27_s10_stmt.
  Proof.
    unfold sa27_s10_stmt.
    intros Q RNG m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
      x29 x30 x31 K.
    unfold SA27_RET_HPUT.
    zstep.
    eapply sa27s8_evtF_eq; [exact K| reflexivity].
  Qed.
End SA27S8Pf.
