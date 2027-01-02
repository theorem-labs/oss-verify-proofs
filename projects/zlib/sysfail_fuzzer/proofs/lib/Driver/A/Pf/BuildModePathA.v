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
  Variables fb shadow stack path:Z.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_dsl_step+ofs))).
  #[local] Abbreviation regs ra a0 a1 a2 s6 s7 := (mkR ra x2 x3 x4 x5 x6 x7 x8 (wz stack)
    a0 a1 a2 x13 x14 x15 x16 x17 (wz fb) (wz shadow) x20 x21 s6 s7 x24 x25 x26 x27 x28 x29 x30 x31).
  #[local] Abbreviation cells z := [C1 (Z_to_bv 8 z); C1 (Z_to_bv 8 z)].

  Lemma call :
    0<path<2^47 -> 0<=shadow -> shadow+98<2^47 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (shadow+96) (cells (-8)) -> rng R (shadow+96) 2 ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m', rw_cells psegsAS m' (shadow+96) (cells 0) -> munch [(shadow+96,shadow+98)] m m' ->
      wmono psegsAS m m' -> mem_inv psegsAS m' ->
      ev m' (wz AddrAS.f_build_mode) (regs (pc 0x750) x20 (wz (fb+768)) (wz (stack+112)) (wz path) (wz (fb+768)))) ->
    ev m (pc 0x728) (regs x1 (wz path) x11 x12 x22 x23).
  Proof.
    intros pos lo hi inv old range image K.
    pose proof (munch_refl [(shadow+96,shadow+98)] m) as mu. pose proof (wmono_refl psegsAS m) as wm.
    do 3 zstep. brF_t B. do 6 zstep. eapply K;eassumption.
  Qed.

  Lemma open_call :
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    ev m (wz AddrAS.f_gzopen) (regs (pc 0x75c) (wz path) (wz (fb+768)) x12 (wz path) (wz (fb+768))) ->
    ev m (pc 0x750) (regs x1 x10 x11 x12 (wz path) (wz (fb+768))).
  Proof. intros image K. do 3 zstep. exact K. Qed.
End Mode.
