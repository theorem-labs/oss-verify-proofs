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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_walk.
Section Choice.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (m:word -> option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  #[local] Abbreviation regs a0 a1 src fd := (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 x12 x13 x14 x15 x16 x17
    x18 x19 x20 src fd x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Local Notation ev ofs reg := (evtF psegsAUS R Q
    (MS reg F (wz (addr! (AddrAUS.f_dsl_step+ofs))) fc None m (seg_rom psegsAUS))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma source_one b :
    0 <= b < 256 -> image_range ->
    (forall a0 a1 fd, fd=wz (SU_A36_walk.fd_src1 b) -> ev 0x3190 (regs a0 a1 x21 fd)) ->
    ev 0x3168 (regs (wz b) x11 x21 x22).
  Proof.
    intros byte image K. do 6 zstep.
    eapply K. f_equal. unfold SU_A36_walk.fd_src1. SU_A36_walk.byte_eq b byte.
  Qed.

  Lemma source_three b :
    0 <= b < 256 -> image_range ->
    (forall fd, fd=wz (SU_A36_walk.fd_src3 b) -> ev 0x3190 (regs (wz b) x11 x21 fd)) ->
    ev 0x3188 (regs (wz b) x11 x21 x22).
  Proof.
    intros byte image K. do 2 zstep.
    eapply K. f_equal. unfold SU_A36_walk.fd_src3. SU_A36_walk.byte_eq b byte.
  Qed.
End Choice.
