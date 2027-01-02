(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Route.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : word -> option byte) (fr : bvmap 5 word) (fc : bv 32).
  Variable stack : Z.
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  #[local] Abbreviation regs ra a0 a1 a2 a5 src fd := (mkR ra x2 x3 x4 x5 x6 x7 x8 (wz stack) a0 a1 a2 x13 x14 a5 x16 x17
    x18 x19 x20 src fd x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_dsl_step+ofs))).
  Local Notation ev M P reg := (evtF psegsAS R Q (MS reg fr P fc None M (seg_rom psegsAS))).
  #[local] Abbreviation image := (rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).

  Lemma select src : 0<=src<4 -> image ->
    (src=0 -> ev m (pc 0x2c30) (regs x1 x10 (wz src) x12 (wz 1) x21 x22)) ->
    (src=1 -> ev m (pc 0x868) (regs x1 x10 (wz src) x12 (wz 1) x21 x22)) ->
    (src=2 -> ev m (pc 0x4ed0) (regs x1 x10 (wz src) x12 (wz 2) (wz 2) (wz (-1)))) ->
    (src=3 -> ev m (pc 0x455c) (regs x1 x10 (wz src) x12 (wz 2) x21 x22)) ->
    ev m (pc 0x858) (regs x1 x10 (wz src) x12 (wz 1) x21 x22).
  Proof.
    intros range img zero one two three.
    assert (cases : src=0 \/ src=1 \/ src=2 \/ src=3) by lia.
    destruct cases as [E | [E | [E | E]]]; subst src.
    - zstep. brF_t le_one. zstep. brF_f nonzero. zstep. exact (zero eq_refl).
    - zstep. brF_t le_one. zstep. brF_t nonzero. exact (one eq_refl).
    - zstep. brF_f le_one. do 3 zstep. brF_f different. do 3 zstep. exact (two eq_refl).
    - zstep. brF_f le_one. do 3 zstep. brF_t different. exact (three eq_refl).
  Qed.

  Lemma handle_lookup sold : 0<=stack -> stack+120<2^47 -> image ->
    mem_inv psegsAS m -> rw_cells psegsAS m (stack+112) [C8 sold] -> rng R (stack+112) 8 ->
    (forall m', rw_cells psegsAS m' (stack+112) [C8 (wz 0)] -> munch [(stack+112,stack+120)] m m' ->
      wmono psegsAS m m' -> mem_inv psegsAS m' ->
      ev m' (wz AddrAS.f_dsl_hget) (regs (pc 0x2c44) x20 (wz 6) (wz (stack+112)) x15 x21 x22)) ->
    ev m (pc 0x2c30) (regs x1 x10 x11 x12 x15 x21 x22).
  Proof.
    intros low high img inv old cell handle.
    pose proof (munch_refl [(stack+112,stack+120)] m) as writes.
    pose proof (wmono_refl psegsAS m) as mono.
    do 5 zstep. eapply handle;eassumption.
  Qed.
End Route.
