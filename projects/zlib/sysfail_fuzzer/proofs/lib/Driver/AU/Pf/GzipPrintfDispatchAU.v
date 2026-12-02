(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfRegisters GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfBranchesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module B := GzipPrintfBranchesAU.

Definition return_address (k : N) : Z :=
  match k with
  | 0%N | 1%N | 2%N | 3%N | 4%N => B.SA48_RET_PFA
  | 5%N => B.SA48_RET_PFB
  | _ => B.SA48_RET_PF
  end.

Section Dispatch.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : mem) (fr : bvmap 5 word) (fc : bv 32).
  Variables (F : actxA) (FB : Z) (k number width string : Z) (handle : word).
  Variables (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word).
  Local Notation regs link b0 b1 b2 b3 b4 r8 :=
    (arm_regsSAU F FB (wz k) link gp tp t0 t1 t2 b0 b1 b2 b3 b4 a5 a6 a7
      handle (wz width) r8 (wz number) (wz string) (wz (V_A F)) t3 t4 t5 t6).
  Local Notation at_pc rs pc := (evtF psegsAUS R Q (MS rs fr (wz pc) fc None m (seg_rom psegsAUS))).
  Local Notation class := (Z.to_N k).

  Theorem enter :
    0 <= k < 9 -> 0 <= number < 2^32 -> 0 <= FB < 2^47 -> mem_inv psegsAUS m ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall b2 b3 b4,
      GzipPrintfRegisters.registers class number string AddrAUS.d_sc_astr width b2 b3 b4 ->
      at_pc (regs (wz (return_address class)) handle (wz (GzipPrintfFormats.AU.address class))
                  b2 b3 b4 (wz (FB+128))) AddrAUS.f_gzprintf) ->
    at_pc (regs ra a0 a1 a2 a3 a4 s8) B.SA48_SW.
  Proof.
    intros bound nr fb mi img call. unfold arm_regsSAU in *.
    eapply B.sa48_sw; [exact bound|exact fb|exact mi|exact img|..].
    all: intros ->; intros.
    all: first [eapply B.sa48_f0 | eapply B.sa48_f1 | eapply B.sa48_f2
               | eapply B.sa48_f3 | eapply B.sa48_f4 | eapply B.sa48_f5
               | eapply B.sa48_f6 | eapply B.sa48_f7 | eapply B.sa48_f8].
    all: first [exact nr | apply call; repeat split; reflexivity].
  Qed.

  Lemma join :
    0 <= k < 9 ->
    at_pc (regs ra a0 a1 a2 a3 a4 s8) B.SA48_RET_PF ->
    at_pc (regs ra a0 a1 a2 a3 a4 s8) (return_address class).
  Proof.
    intros bound next. assert (cases : k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/
      k=5 \/ k=6 \/ k=7 \/ k=8) by lia.
    destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      first [exact next | apply B.sa48_j1; exact next | apply B.sa48_j2; exact next].
  Qed.
End Dispatch.
