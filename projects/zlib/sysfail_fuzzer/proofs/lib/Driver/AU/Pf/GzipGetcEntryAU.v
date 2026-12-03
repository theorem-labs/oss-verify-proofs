(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation at_pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Prologue.
Context {rc : runConstT}.
Variables (R : footprint) (Q : machine_state -> Prop) (top lo : Z)
  (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
Variables ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
Local Notation regs sp := (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

Local Notation saved j := [C8 (wz 0); CB 8 j; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation frame := (top-96).
Local Notation base := (32 * (frame / 32)).

Lemma save : mem_inv image m -> stk image m lo top -> lo+96<=top -> top<=2^47 -> rng R frame 96 ->
  (forall m' j, munch [(frame,top)] m m' -> wmono image m m' -> mem_inv image m' ->
    stk image m' lo frame -> rw_cells image m' frame (saved j) ->
    evtF image R Q (MS (regs frame) F (at_pc 0x30) fc None m' (seg_rom image))) ->
  evtF image R Q (MS (regs top) F (at_pc 0) fc None m (seg_rom image)).
Proof.
  intros MI ST room upper stack next. pose proof (proj1 ST) as lower.
  pose proof (munch_refl [(frame,top)] m) as MU. pose proof (wmono_refl image m) as WM.
  zstep. carve_frame 96%nat ST. do 11 zstep. eapply next;eassumption.
Qed.

Lemma allocate : ATOP<=lo -> lo+112<=top -> top<=2^47 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> mem_inv image m ->
  ShadowA.shbase_ok image m -> StackA.uar_on image m ->
  rw_cells image m AddrAUS.a_gzgetc_1 [C8 (wz StackA.A_UAR)] ->
  evtF image R Q (MS (mkR (at_pc 0x64) (wz base) gp tp t0 t1 t2 (wz top) (wz base)
    (wz 64) (wz ShadowA.A_SHVAR) (wz 1) a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz ShadowA.SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
    F (wz AddrAUS.f___asan_stack_malloc_0) fc None m (seg_rom image)) ->
  evtF image R Q (MS (regs frame) F (at_pc 0x30) fc None m (seg_rom image)).
Proof.
  intros low room upper image_rng MI (SG & SB) UAR UG next. pose proof (@ATOP_lo rc).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in SG, SB. unfold StackA.uar_on, StackA.A_UAR in UAR.
  unfold StackA.A_UAR in UG. unfold ShadowA.A_SHVAR in next.
  do 2 zstep. rewrite ShadowKitA.land_m32 by lia.
  replace ((top-96)/32*32) with base by lia.
  do 9 zstep. replace (bv_eqb (sx32 (wz 1)) (wz 0)) with false by reflexivity.
  do 2 zstep. replace (top-96+96) with top by lia. exact next.
Qed.
End Prologue.
