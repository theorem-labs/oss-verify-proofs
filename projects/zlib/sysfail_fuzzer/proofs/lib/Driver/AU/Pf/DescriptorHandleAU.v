(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Handle.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state->Prop) (m : word->option byte) (fr : bvmap 5 word) (fc : bv 32).
  Variables stack shadow : Z.
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  #[local] Abbreviation regs a0 src fd := (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz stack) a0 x11 x12 x13 x14 x15 x16 x17
    x18 (wz shadow) x20 src fd x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_dsl_step+ofs))).
  Local Notation ev M P reg := (evtF psegsAUS R Q (MS reg fr P fc None M (seg_rom psegsAUS))).

  Lemma returned ptr fd :
    0<=ptr<2^64 -> -2^31<=fd<2^31 -> 0<=stack -> stack+120<2^47 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    rw_cells psegsAUS m (stack+112) [C4 (wz fd)] -> rng R (stack+112) 4 ->
    (ptr=0 -> ev m (pc 0x3a3c) (regs (wz 0) (wz 2) x22)) ->
    (ptr<>0 -> ev m (pc 0x3190) (regs (wz ptr) (wz 0) (wz fd))) ->
    ev m (pc 0x800) (regs (wz ptr) (wz 0) x22).
  Proof.
    intros range signed low high img word location absent found.
    zstep. destruct (Z.eq_dec ptr 0) as [->|ne].
    - brF_f missing.
      do 2 zstep. exact (absent eq_refl).
    - brF_t hit.
      zstep. rewrite (sx32_small fd signed). do 1 zstep. exact (found ne).
  Qed.
End Handle.
