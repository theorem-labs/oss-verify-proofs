(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGUE HookRawUE HookRawUEProof HookGUEFa HookGUEProof HookRawUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.
Open Scope Z_scope.

Section ZiInflFaPfUE.
  Context {rc : runConstT}.

  Lemma zalloc_hook_granted_gE_fa : HookGUEFa.zalloc_hook_granted_gE_fa_stmt.
  Proof using.
    intros G. unfold HookGUE.zalloc_hook_granted_gE. intros until errv. intros PRE HI HS HN HB BRK.
    eapply implM_mono; [exact (G dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB BRK)|].
    intros [q|] st' ms' K; [|exact I].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec.evt_mono; [exact K|].
    intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                 & A & EMS & BRK' & F0 & HP & SO & HC & BODY & AEF & MI & STK & ERR & AUX & RP).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', A.
    split; [exact EMS|]. split; [exact BRK'|]. split; [exact F0|]. split; [exact HP|]. split; [exact SO|].
    split; [intros _; exact HC|]. split; [exact BODY|].
    split; [exact AEF|]. split; [exact MI|]. split; [exact STK|]. split; [exact ERR|]. split; [exact AUX| exact RP].
  Qed.

  Theorem zalloc_hook_granted_gE_fa_closed : HookGUE.zalloc_hook_granted_gE ZiStmtHkU.HI_FA.
  Proof using.
    exact (zalloc_hook_granted_gE_fa (HookRawUEProof.zalloc_hook_grantedE_ok RF_mallocE.rmalloc_spec_e)).
  Qed.

  Theorem zalloc_hook_denied_gE_fa_closed : HookGUE.zalloc_hook_denied_gE ZiStmtHkU.HI_FA (fun e => e).
  Proof using.
    exact (HookGUEProof.zalloc_hook_denied_gE_fa HookRawUProof.zalloc_hook_denied_ok).
  Qed.
End ZiInflFaPfUE.
