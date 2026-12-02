(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A38_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition lookup_return : Z := addr! (AddrAUS.f_dsl_step + 0x2a28).
Definition params_return : Z := addr! (AddrAUS.f_dsl_step + 0x2aac).
Definition note_return : Z := addr! (AddrAUS.f_dsl_step + 0x2af0).
Definition choice_end : Z := addr! (AddrAUS.f_dsl_step + 0x2a40).

Section Walk.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : mem) (fr : bvmap 5 word) (fc : bv 32).
  Variable (F : actxA) (FB : Z).
  Variables (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word).
  Local Notation regs rc0 link b0 b1 b2 b3 r6 r7 r8 r9 r11 :=
    (arm_regsSAU F FB rc0 link gp tp t0 t1 t2 b0 b1 b2 b3 a4 a5 a6 a7 r6 r7 r8 r9 s10 r11 t3 t4 t5 t6).
  Local Notation at_pc rs pc := (evtF psegsAUS R Q (MS rs fr (wz pc) fc None m (seg_rom psegsAUS))).
  Local Notation vm := (wz (V_A F)).

  Lemma enter rc0 :
    at_pc (regs rc0 (wz lookup_return) vm (wz 5) (wz 0) a3 s6 s7 s8 s9 vm) AddrAUS.f_dsl_hget ->
    at_pc (regs rc0 ra a0 a1 a2 a3 s6 s7 s8 s9 vm) (SAU_ARM_ENTRY 38).
  Proof.
    intros K. change (SAU_ARM_ENTRY 38) with (addr! (AddrAUS.f_dsl_step + 0x2a18)).
    unfold arm_regsSAU, lookup_return in *. do 4 zstep. exact K.
  Qed.

  Lemma dispatch rc0 pv l st :
    0 <= pv < 2^64 -> 0 <= l < 256 -> 0 <= st < 256 ->
    (pv = 0 -> at_pc (regs rc0 ra (wz st) a1 a2 a3 (wz pv) (wz l) s8 s9 vm) SAU_DEPI) ->
    (pv <> 0 -> forall scratch,
      at_pc (regs (wz (FB+288)) (wz params_return) (wz pv) (wz (l mod 14 - 2)) (wz (st mod 9 - 2)) scratch
                   (wz pv) (wz (l mod 14 - 2)) (wz (st mod 9 - 2)) s9 vm) AddrAUS.f_gzsetparams) ->
    at_pc (regs rc0 ra (wz st) a1 a2 a3 (wz pv) (wz l) s8 s9 vm) choice_end.
  Proof.
    intros bound LB SB miss hit. unfold arm_regsSAU, SAU_DEPI, choice_end, params_return in *.
    zstep. destruct (Z.eq_dec pv 0) as [->|NZ].
    - brF_f B. zstep. apply (miss eq_refl).
    - brF_t B. do 10 zstep. do 10 zstep. do 5 zstep.
      SU_A38_walk.byte_mod l 14 LB. SU_A38_walk.byte_mod st 9 SB. exact (hit NZ _).
  Qed.

  Lemma exit rc0 r :
    -2^31 <= r < 2^31 ->
    at_pc (regs (wz (if r =? 0 then 0 else 1)) ra a0 a1 a2 a3 s6 s7 s8 (wz r) vm) SAU_DEPI ->
    at_pc (regs rc0 ra a0 a1 a2 a3 s6 s7 s8 (wz r) vm) note_return.
  Proof.
    intros bound K. unfold arm_regsSAU, SAU_DEPI, note_return in *. do 3 zstep.
    change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones by lia. rewrite SU_A38_walk.snez_rc38 by exact bound. exact K.
  Qed.
End Walk.
