(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_walk.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition lookup_return : Z := addr! (AddrAUS.f_dsl_step + 0xc00).
Definition byte_return : Z := addr! (AddrAUS.f_dsl_step + 0xc0c).
Definition word_return : Z := addr! (AddrAUS.f_dsl_step + 0xc18).
Definition string_return : Z := addr! (AddrAUS.f_dsl_step + 0xc28).
Definition width_return : Z := addr! (AddrAUS.f_dsl_step + 0xc34).
Definition fill_return : Z := addr! (AddrAUS.f_dsl_step + 0xc80).
Definition class_start : Z := addr! (AddrAUS.f_dsl_step + 0xc9c).
Definition note_return : Z := addr! (AddrAUS.f_dsl_step + 0x3d94).

Section Walk.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : mem) (fr : bvmap 5 word) (fc : bv 32).
  Variables (F : actxA) (FB : Z).
  Variables (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word).
  Local Notation vm := (wz (V_A F)).
  Local Notation regs r5 link b0 b1 b2 r6 r7 r8 r9 r10 :=
    (arm_regsSAU F FB r5 link gp tp t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 r6 r7 r8 r9 r10 vm t3 t4 t5 t6).
  Local Notation at_pc rs pc := (evtF psegsAUS R Q (MS rs fr (wz pc) fc None m (seg_rom psegsAUS))).

  Lemma enter r5 :
    at_pc (regs r5 (wz lookup_return) vm (wz 5) (wz 0) s6 s7 s8 s9 s10) AddrAUS.f_dsl_hget ->
    at_pc (regs r5 ra a0 a1 a2 s6 s7 s8 s9 s10) (SAU_ARM_ENTRY 48).
  Proof.
    intros K. change (SAU_ARM_ENTRY 48) with (addr! (AddrAUS.f_dsl_step + 0xbf0)).
    unfold arm_regsSAU, lookup_return in *. do 4 zstep. exact K.
  Qed.

  Lemma read_class r5 :
    at_pc (regs r5 (wz byte_return) vm a1 a2 a0 s7 s8 s9 s10) AddrAUS.f_dsl_u8 ->
    at_pc (regs r5 ra a0 a1 a2 s6 s7 s8 s9 s10) lookup_return.
  Proof. intros K. unfold arm_regsSAU, byte_return, lookup_return in *. do 3 zstep. exact K. Qed.

  Lemma read_number r5 :
    at_pc (regs r5 (wz word_return) vm a1 a2 s6 s7 a0 s9 s10) AddrAUS.f_dsl_u32 ->
    at_pc (regs r5 ra a0 a1 a2 s6 s7 s8 s9 s10) byte_return.
  Proof. intros K. unfold arm_regsSAU, word_return, byte_return in *. do 3 zstep. exact K. Qed.

  Lemma read_string r5 :
    at_pc (regs r5 (wz string_return) vm (wz 255) a2 s6 s7 s8 a0 s10) AddrAUS.f_dsl_cstr ->
    at_pc (regs r5 ra a0 a1 a2 s6 s7 s8 s9 s10) word_return.
  Proof. intros K. unfold arm_regsSAU, string_return, word_return in *. do 4 zstep. exact K. Qed.

  Lemma read_width r5 :
    at_pc (regs r5 (wz width_return) vm a1 a2 s6 s7 s8 s9 a0) AddrAUS.f_dsl_u16 ->
    at_pc (regs r5 ra a0 a1 a2 s6 s7 s8 s9 s10) string_return.
  Proof. intros K. unfold arm_regsSAU, width_return, string_return in *. do 3 zstep. exact K. Qed.

  Lemma leave r5 r :
    -2^31 <= r < 2^31 ->
    at_pc (regs (wz (if r <? 1 then 1 else 0)) ra a0 a1 a2 s6 s7 s8 (wz r) s10) SAU_DEPI ->
    at_pc (regs r5 ra a0 a1 a2 s6 s7 s8 (wz r) s10) note_return.
  Proof.
    intros bound K. unfold arm_regsSAU, SAU_DEPI, note_return in *. do 2 zstep.
    first [rewrite (SA_A48_walk.slti1_48B r bound) | rewrite (SA_A48_walk.slti1_48A r bound)].
    exact K.
  Qed.
End Walk.
