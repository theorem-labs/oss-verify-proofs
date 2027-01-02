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
Definition saved (junk:list byte) (registers:list word) := CB 8 junk :: map C8 registers.

Section Mode.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (sp lo:Z) (m:word -> option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_build_mode+ofs))).
  Local Notation regs stack := (mkR x1 (wz stack) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma enter :
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> lo+112<=sp -> sp<=2^47 -> sp mod 16=0 ->
    image_range -> rng R (sp-112) 112 ->
    (forall m' junk,munch [(sp-112,sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      stk psegsAUS m' lo (sp-112) -> rw_cells psegsAUS m' (sp-112) (saved junk [x27;x26;x25;x24;x23;x22;x21;x20;x19;x18;x9;x8;x1]) ->
      ev m' (pc 0x38) (regs (sp-112))) ->
    ev m (wz AddrAUS.f_build_mode) (regs sp).
  Proof.
    intros MI ST LO HI AL IMG RS K.
    pose proof (munch_refl [(sp-112,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (0<=lo) by (destruct ST as [? _];assumption).
    unfold saved in *;cbn [map] in *.
    zstep. carve_frame 112%nat ST. do 13 zstep. eapply K;eassumption.
  Qed.

  Lemma leave junk r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 :
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp-112) -> lo+112<=sp -> sp<=2^47 ->
    image_range -> rng R (sp-112) 112 ->
    rw_cells psegsAUS m (sp-112) (saved junk [r27;r26;r25;r24;r23;r22;r21;r20;r19;r18;r9;r8;r1]) ->
    (stk psegsAUS m lo sp -> ev m (ret_pc r1) (mkR r1 (wz sp) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 x28 x29 x30 x31)) ->
    ev m (pc 0x278) (regs (sp-112)).
  Proof.
    intros MI ST LO HI IMG RS FR K. unfold saved in FR;cbn [map] in FR.
    assert (0<=lo) by (destruct ST as [? _];assumption).
    replace (sp-112) with (sp + -112) in * by lia.
    do 14 zstep. release_frame FR ST sp. zstep. exact (K ST).
  Qed.
End Mode.
