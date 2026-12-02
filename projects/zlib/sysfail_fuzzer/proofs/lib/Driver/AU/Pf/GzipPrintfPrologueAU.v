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
Local Notation at_pc off := (wz (AddrAUS.f_gzprintf+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Prologue.
Context {rc : runConstT}.
Variables (R : footprint) (Q : machine_state -> Prop) (top lo : Z)
  (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
Variables ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
Local Notation regs sp := (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

Lemma save :
  mem_inv image m -> stk image m lo top -> lo+128 <= top -> top <= 2^47 ->
  rng R (top-128) 128 ->
  (forall m' before args,
     munch [(top-128,top)] m m' -> wmono image m m' -> mem_inv image m' -> stk image m' lo (top-128) ->
     rw_cells image m' (top-128) [C8 (wz 0); CB 24 before; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; CB 48 args] ->
     evtF image R Q (MS (regs (top-128)) F (at_pc 0x20) fc None m' (seg_rom image))) ->
  evtF image R Q (MS (regs top) F (wz AddrAUS.f_gzprintf) fc None m (seg_rom image)).
Proof.
  intros MI ST room upper stack next.
  pose proof (munch_refl [(top-128,top)] m) as MU. pose proof (wmono_refl image m) as WM.
  pose proof (proj1 ST) as lower.
  zstep. carve_frame 128%nat ST. do 7 zstep.
  eapply next; eassumption.
Qed.
Lemma to_allocator before pending :
  ATOP <= lo -> lo + 128 <= top -> top <= 2^47 -> top mod 32 = 0 ->
  rng R (top-128) 128 -> rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  mem_inv image m -> stk image m lo (top-128) ->
  rw_cells image m (top-128) [C8 (wz 0); CB 24 before; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; CB 48 pending] ->
  ShadowA.shbase_ok image m -> StackA.uar_on image m ->
  rw_cells image m AddrAUS.a___asan_stack_malloc_0_2 [C8 (wz StackA.A_UAR)] ->
  (forall m', munch [(top-128,top)] m m' -> wmono image m m' -> mem_inv image m' ->
     stk image m' lo (top-128) ->
     rw_cells image m' (top-128) [C8 (wz 0); CB 24 before; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra;
       C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
     evtF image R Q (MS (mkR (at_pc 0x70) (wz (top-128)) gp tp (wz ShadowA.A_SHVAR) (wz StackA.A_UAR) t2
       (wz (top-48)) (wz (top-128)) (wz 64) a1 a2 a3 a4 a5 (wz 1) a7 a1 (wz ShadowA.SHB) a0
       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f___asan_stack_malloc_0) fc None m' (seg_rom image))) ->
  evtF image R Q (MS (regs (top-128)) F (at_pc 0x20) fc None m (seg_rom image)).
Proof.
  intros floor room high align stack img MI ST FR (SG & SB) UAR UG next.
  pose proof (@ATOP_lo rc) as positive.
  pose proof (munch_refl [(top-128,top)] m) as MU. pose proof (wmono_refl image m) as WM.
  unfold ShadowA.A_SHGOT,ShadowA.A_SHVAR in SG,SB. unfold StackA.uar_on,StackA.A_UAR in UAR.
  unfold StackA.A_UAR in UG. unfold ShadowA.A_SHVAR,StackA.A_UAR in next.
  do 2 zstep.
  rewrite ShadowKitA.land_m32 by lia.
  replace ((top-128)/32*32) with (top-128) by (Z.div_mod_to_equations;lia).
  do 14 zstep.
  replace (bv_eqb (sx32 (wz 1)) (wz 0)) with false by reflexivity.
  do 4 zstep. replace (top-128+80) with (top-48) by lia.
  eapply next; eassumption.
Qed.
End Prologue.
