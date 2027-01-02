(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc k := (addr! (AddrAS.f_dsl_step + k)) (only parsing).
Definition vm11 (F:actxA) := wz ShadowA.SHB.
Section Calls.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (RNG : footprint) (fr : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
Variables ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
Local Notation regs ret x y z u v kind buf cnt pres :=
  (arm_regsSA F FB kind ret gp tp t0 t1 t2 x y z u v a5 a6 a7 buf cnt pres s9 s10 s11 t3 t4 t5 t6) (only parsing).
Local Notation atpc r p := (MS r fr (wz p) fc None m (seg_rom psegsAS)) (only parsing).
Local Notation start := (regs ra a0 a1 a2 a3 a4 s5 s6 s7 s8).
Local Notation filebuf := (wz AddrAS.d_sc_file).
Local Notation cap := (wz (Z.of_N DslZlibS.FILE_GET_MAX)).
Local Notation vm := (wz (V_A F)).

Lemma chosen_kind_to_get30SA : evtF psegsAS RNG
  (eq (atpc (regs (wz (pc 0x3684)) filebuf cap a2 a3 a4 s5 filebuf s7 s8) AddrAS.f_tramp_sysm_file_get))
  (atpc start (pc 0x3670)).
Proof. unfold arm_regsSA. do 5 zstep. apply evtF_done. reflexivity. Qed.

Lemma note_to_report30SA : s11=vm11 F -> evtF psegsAS RNG
  (eq (atpc (regs (wz (pc 0x36c8)) vm (wz AddrAS.d___str__83) (wz 0) s6 s7 s5 s6 s7 s8) AddrAS.f_dsl_report))
  (atpc start (pc 0x36ac)).
Proof. intros ->. unfold arm_regsSA,vm11. do 7 zstep. apply evtF_done. reflexivity. Qed.

Lemma report_to_keep_cap30SA : s11=vm11 F -> evtF psegsAS RNG
  (eq (atpc (regs (wz (pc 0x36d8)) vm s5 s7 a3 a4 s5 s6 s7 s8) AddrAS.f_keep_cap))
  (atpc start (pc 0x36c8)).
Proof. intros ->. unfold arm_regsSA,vm11. do 4 zstep. apply evtF_done. reflexivity. Qed.

Lemma keep_cap_to_exit30SA : evtF psegsAS RNG
  (eq (atpc (regs ra a0 a1 a2 a3 a4 (wz 0) s6 s7 s8) SA_DEPI))
  (atpc start (pc 0x36d8)).
Proof. unfold arm_regsSA, SA_DEPI. do 2 zstep. apply evtF_done. reflexivity. Qed.
End Calls.
