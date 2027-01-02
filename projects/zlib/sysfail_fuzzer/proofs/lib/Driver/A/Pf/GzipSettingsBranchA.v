(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A38_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition lookup_return : Z := addr! (AddrAS.f_dsl_step + 0x25f0).
Definition params_return : Z := addr! (AddrAS.f_dsl_step + 0x398c).
Definition note_return : Z := addr! (AddrAS.f_dsl_step + 0x39d0).
Definition choice_end : Z := addr! (AddrAS.f_dsl_step + 0x3970).

Section Walk.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : mem) (fr : bvmap 5 word) (fc : bv 32).
  Variable (F : actxA) (FB : Z).
  Variables (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word).
  Local Notation regs rc0 link b0 b1 b2 b3 r6 r7 r8 r9 r11 :=
    (arm_regsSA F FB rc0 link gp tp t0 t1 t2 b0 b1 b2 b3 a4 a5 a6 a7 r6 r7 r8 r9 s10 r11 t3 t4 t5 t6).
  Local Notation at_pc rs pc := (evtF psegsAS R Q (MS rs fr (wz pc) fc None m (seg_rom psegsAS))).
  Local Notation vm := (wz (V_A F)).

  Lemma enter rc0 :
    at_pc (regs rc0 (wz lookup_return) vm (wz 5) (wz 0) a3 s6 s7 s8 s9 s11) AddrAS.f_dsl_hget ->
    at_pc (regs rc0 ra a0 a1 a2 a3 s6 s7 s8 s9 s11) (SA_ARM_ENTRY 38).
  Proof.
    intros K. change (SA_ARM_ENTRY 38) with (addr! (AddrAS.f_dsl_step + 0x25e0)).
    unfold arm_regsSA, lookup_return in *. do 4 zstep. exact K.
  Qed.

  Lemma dispatch rc0 pv l st :
    0 <= pv < 2^64 -> 
    (pv = 0 -> at_pc (regs rc0 ra a0 a1 a2 a3 (wz pv) (wz l) (wz st) s9 s11) SA_DEPI) ->
    (pv <> 0 -> forall scratch,
      at_pc (regs (wz (FB+288)) (wz params_return) (wz pv) (wz l) (wz st) scratch
                   (wz pv) (wz l) (wz st) s9 s11) AddrAS.f_gzsetparams) ->
    at_pc (regs rc0 ra a0 a1 a2 a3 (wz pv) (wz l) (wz st) s9 s11) choice_end.
  Proof.
    intros bound  miss hit. unfold arm_regsSA, SA_DEPI, choice_end, params_return in *.
    zstep. destruct (Z.eq_dec pv 0) as [->|NZ].
    - brF_f B. zstep. apply (miss eq_refl).
    - brF_t B. do 5 zstep. exact (hit NZ _).
  Qed.

  Lemma exit rc0 r :
    -2^31 <= r < 2^31 ->
    at_pc (regs (wz (if r =? 0 then 0 else 1)) ra a0 a1 a2 a3 s6 s7 s8 (wz r) s11) SA_DEPI ->
    at_pc (regs rc0 ra a0 a1 a2 a3 s6 s7 s8 (wz r) s11) note_return.
  Proof.
    intros bound K. unfold arm_regsSA, SA_DEPI, note_return in *. do 2 zstep.
    change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones by lia. rewrite SU_A38_walk.snez_rc38 by exact bound. exact K.
  Qed.
End Walk.
