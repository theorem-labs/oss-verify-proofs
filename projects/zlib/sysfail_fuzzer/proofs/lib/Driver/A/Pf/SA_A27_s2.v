(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s1_stmt SA_A27_s2_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S2Pf.
  Context {rc : runConstT}.

   
  Lemma sa27s2_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

  Lemma sa27_s2 : sa27_s2_stmt.
  Proof.
    unfold sa27_s2_stmt.
    intros Q RNG SP S1 vA fl pv sn m F fc w48 w64 x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x27
      x28 x29 x30 x31 PV SN MI C48 C64 C112 HS1 S1T FS K0 K1 K2.
     
    pose proof (munch_refl [(S1 + 64, S1 + 72)] m) as MU1.
    pose proof (munch_refl [(S1 + 48, S1 + 56); (S1 + 64, S1 + 72)] m) as MU2.
    pose proof (wmono_refl psegsAS m) as WM.
    unfold SA27_RET_HGET.
    zstep. zstep.
    destruct (Z.eqb_spec pv 0) as [P0|PN].
    -  
      brF_f B0. zstep.
      eapply sa27s2_evtF_eq; [apply (K0 P0)| reflexivity].
    -  
      brF_t B0. zstep. zstep. zstep.
      destruct (Z.eqb_spec sn 0) as [S0|SN0].
      +  
        brF_f B1. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply sa27s2_evtF_eq; [eapply (K1 PN S0 mm); eassumption| reflexivity] end.
      +  
        brF_t B1. clear MU1.
        zstep. zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply sa27s2_evtF_eq; [eapply (K2 PN SN0 mm); eassumption| reflexivity] end.
  Qed.
End SA27S2Pf.
