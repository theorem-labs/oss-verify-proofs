(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst AddrEval Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A38_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfBranchesAU GzipPrintfErrorWalkAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module P := GzipPrintfPrefixAU.
Module D := GzipPrintfBranchesAU.

Section Prepare.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : mem) (fr : bvmap 5 word) (fc : bv 32).
  Variables (F : actxA) (FB : Z).
  Variables (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word).
  Variables (handle string number raw width : Z).
  Local Notation regs r5 link b0 b1 b2 r7 :=
    (arm_regsSAU F FB r5 link gp tp t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7
      (wz handle) r7 (wz raw) (wz number) (wz string) (wz (V_A F)) t3 t4 t5 t6).
  Local Notation at_pc mx rs pc := (evtF psegsAUS R Q (MS rs fr (wz pc) fc None mx (seg_rom psegsAUS))).
  Local Notation astr := AddrAUS.d_sc_astr.

  Lemma choose r5 r7 first :
    0 <= handle < 2^64 -> 0 <= string < 2^64 -> 0 <= width < 2^64 -> 0 <= first < 256 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m astr [C1 (Z_to_bv 8 first)] ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (handle = 0 \/ string = 0 -> at_pc m (regs r5 ra (wz width) a1 a2 r7) SAU_DEPI) ->
    (handle <> 0 -> string <> 0 -> first = 65 ->
      at_pc m (regs (wz astr) ra (wz first) (wz 65) a2 (wz (Z.min width 40000))) P.class_start) ->
    (handle <> 0 -> string <> 0 -> first <> 65 ->
      at_pc m (regs (wz astr) (wz P.fill_return) (wz astr) (wz 65) (wz 40000) (wz (Z.min width 40000))) AddrAUS.f___asan_memset) ->
    at_pc m (regs r5 ra (wz width) a1 a2 r7) P.width_return.
  Proof.
    intros HB SB WB CB MI CELL IMG skip ready fill.
    unfold arm_regsSAU, P.width_return, P.class_start, P.fill_return, SAU_DEPI in *.
    zstep. destruct (Z.eq_dec handle 0) as [->|live].
    - brF_f B. zstep. apply skip. auto.
    - brF_t B. zstep. destruct (Z.eq_dec string 0) as [->|found].
      + brF_f C. zstep. apply skip. auto.
      + brF_t C. do 4 zstep.
        match goal with |- context [bv_ltu (wz width) (wz ?k)] =>
          replace k with 40000 by (vm_compute; reflexivity) end.
        rewrite (SA_A48_walk.bv_ltu_lit48A width 40000) by lia.
        destruct (Z.ltb_spec width 40000) as [below|above]; cbn [negb].
        2: zstep.
        all: first [rewrite Z.min_l in ready, fill by lia | rewrite Z.min_r in ready, fill by lia].
        all: do 5 zstep; rewrite (SA_A48_walk.unsigned_lit8A first CB).
        all: destruct (Z.eq_dec first 65) as [->|other].
        1,3: brF_t E; exact (ready live found eq_refl).
        all: brF_f E; do 5 zstep; exact (fill live found other).
  Qed.

  Lemma terminate r7 old :
    mem_inv psegsAUS m -> rw_cells psegsAUS m (astr+40000) [C1 old] ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m', munch [(astr+40000,astr+40001)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      rw_cells psegsAUS m' (astr+40000) [C1 (Z_to_bv 8 0)] ->
      at_pc m' (regs (wz (astr+40960)) ra (wz 40960) a1 a2 r7) P.class_start) ->
    at_pc m (regs (wz astr) ra a0 a1 a2 r7) P.fill_return.
  Proof.
    intros MI cell img K. unfold arm_regsSAU, P.class_start, P.fill_return in *.
    change (astr+40000) with (addr! (astr+40000)) in cell, K.
    change (astr+40001) with (addr! (astr+40001)) in K.
    pose proof (munch_refl [(addr! (astr+40000),addr! (astr+40001))] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    do 3 zstep. brF_t B. do 3 zstep. eapply K; eassumption.
  Qed.

  Lemma select r5 r7 :
    0 <= raw < 256 ->
    (forall b0 b1, at_pc m (regs (wz (raw mod 9)) ra b0 b1 a2 r7) D.SA48_SW) ->
    at_pc m (regs r5 ra a0 a1 a2 r7) P.class_start.
  Proof.
    intros range K. unfold arm_regsSAU, P.class_start, D.SA48_SW in *.
    do 8 zstep. SU_A38_walk.byte_mod raw 9 range. apply K.
  Qed.
End Prepare.
