(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s5_stmt SA_A27_s6_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S6Pf.
  Context {rc : runConstT}.

   
  Lemma sa27s6_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

  Lemma sa27_s6 : sa27_s6_stmt.
  Proof.
    unfold sa27_s6_stmt.
    intros Q RNG SP S1 md mk m F fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28
      x29 x30 x31 MD MKR MI C56 HS1 S1T FS K2 K1 K0.
    pose proof (rw_cells_bound _ _ _ _ C56) as C56B. cbn [cells_size csize Nat.add] in C56B.
    unfold SA27_RET_CPY.
    zstep. zstep.
    destruct (Z.eq_dec md 2) as [M2|MN2].
    - subst md. if_true.
      eapply sa27s6_evtF_eq; [exact (K2 eq_refl)| reflexivity].
    - brF_f B0. clear B0.
      zstep. zstep.
      destruct (Z.eq_dec md 0) as [M0|MN0].
      + subst md. if_false.
        eapply sa27s6_evtF_eq; [exact (K0 eq_refl)| reflexivity].
      + assert (M1 : md = 1) by lia. subst md. if_true.
        eapply sa27s6_evtF_eq; [exact (K1 eq_refl)| reflexivity].
  Qed.
End SA27S6Pf.
