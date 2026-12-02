(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
  #[local] Abbreviation regs ra a0 a1 a2 src fd := (mkR ra x2 x3 x4 x5 x6 x7 x8 (wz stack) a0 a1 a2 x13 x14 x15 x16 x17
    x18 x19 x20 src fd x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_dsl_step+ofs))).
  Local Notation ev M P reg := (evtF psegsAUS R Q (MS reg fr P fc None M (seg_rom psegsAUS))).
  #[local] Abbreviation image := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma read_source : image ->
    ev m (wz AddrAUS.f_dsl_u8) (regs (pc 0x7cc) x27 x11 x12 x21 x22) ->
    ev m (pc 0x7c4) (regs x1 x10 x11 x12 x21 x22).
  Proof. intros img next. do 2 zstep. exact next. Qed.

  Lemma source_index b : 0<=b<256 -> image ->
    ev m (pc 0x7d4) (regs x1 (wz 1) x11 x12 (wz (b mod 4)) x22) ->
    ev m (pc 0x7cc) (regs x1 (wz b) x11 x12 x21 x22).
  Proof.
    intros byte img next. do 2 zstep.
    change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact next.
  Qed.

  Lemma select src sold :
    0<=src<4 -> 0<=stack -> stack+120<2^47 -> image ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (stack+112) [C8 sold] -> rng R (stack+112) 8 ->
    (src=0 -> forall m', rw_cells psegsAUS m' (stack+112) [C8 (wz 0)] -> munch [(stack+112,stack+120)] m m' ->
      wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      ev m' (wz AddrAUS.f_dsl_hget) (regs (pc 0x800) x27 (wz 6) (wz (stack+112)) (wz src) x22)) ->
    (src=1 -> ev m (wz AddrAUS.f_dsl_u8) (regs (pc 0x3168) x27 x11 x12 (wz src) x22)) ->
    (src=2 -> ev m (pc 0x3190) (regs x1 (wz 2) x11 x12 (wz src) (wz (-1)))) ->
    (src=3 -> ev m (wz AddrAUS.f_dsl_u8) (regs (pc 0x3188) x27 x11 x12 (wz src) x22)) ->
    ev m (pc 0x7dc) (regs x1 (wz 1) x11 x12 (wz src) x22).
  Proof.
    intros range low high img inv old cell handle one two three.
    assert (cases : src=0 \/ src=1 \/ src=2 \/ src=3) by lia.
    destruct cases as [E | [E | [E | E]]]; subst src.
    - zstep. brF_t le_one. zstep. brF_t fd.
      pose proof (munch_refl [(stack+112,stack+120)] m) as writes.
      pose proof (wmono_refl psegsAUS m) as mono.
      do 5 zstep. eapply (handle eq_refl);eassumption.
    - zstep. brF_t le_one. zstep. brF_f fd. do 3 zstep. exact (one eq_refl).
    - zstep. brF_f le_one. do 3 zstep. brF_f second. do 2 zstep. exact (two eq_refl).
    - zstep. brF_f le_one. do 3 zstep. brF_t second. do 2 zstep. exact (three eq_refl).
  Qed.
End Route.
