(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Mode.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (m:word -> option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables fb shadow stack:Z.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_dsl_step+ofs))).
  #[local] Abbreviation regs ra a0 a1 a2 s8 := (mkR ra x2 x3 x4 x5 x6 x7 x8 (wz stack)
    a0 a1 a2 x13 x14 x15 x16 x17 (wz fb) (wz shadow) x20 x21 x22 x23 s8 x25 x26 x27 x28 x29 x30 x31).
  #[local] Abbreviation cells z := [C1 (Z_to_bv 8 z); C1 (Z_to_bv 8 z)].

  Lemma enable_mode_buffer (exhausted : bool) :
    0<=shadow -> shadow+102<2^47 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (shadow+100) (cells (-8)) -> rng R (shadow+100) 2 ->
    (forall m', rw_cells psegsAS m' (shadow+100) (cells 0) -> munch [(shadow+100,shadow+102)] m m' ->
      wmono psegsAS m m' -> mem_inv psegsAS m' ->
      ev m' (if exhausted then pc (0x2c28+8) else pc (0x850+8)) (regs x1 x10 x11 x12 x24)) ->
    ev m (if exhausted then pc 0x2c28 else pc 0x850) (regs x1 x10 x11 x12 x24).
  Proof.
    intros lo hi inv old range K.
    pose proof (munch_refl [(shadow+100,shadow+102)] m) as mu. pose proof (wmono_refl psegsAS m) as wm.
    destruct exhausted; do 2 zstep; eapply K;eassumption.
  Qed.

  Lemma call :
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    ev m (wz AddrAS.f_build_mode)
      (regs (pc 0x4ee4) x20 (wz (fb+800)) (wz (stack+104)) (wz (fb+800))) ->
    ev m (pc 0x4ed0) (regs x1 x10 x11 x12 x24).
  Proof. intros image K. do 5 zstep. exact K. Qed.

  Lemma open_call :
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    ev m (wz AddrAS.f_gzdopen)
      (regs (pc 0x4ef0) x22 (wz (fb+800)) x12 (wz (fb+800))) ->
    ev m (pc 0x4ee4) (regs x1 x10 x11 x12 (wz (fb+800))).
  Proof. intros image K. do 3 zstep. exact K. Qed.
End Mode.
