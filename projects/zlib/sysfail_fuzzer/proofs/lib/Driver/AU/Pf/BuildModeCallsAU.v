(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Tac Image Arr Cells Frame Mem Step ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Calls.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables a mode rw:Z.
  #[local] Abbreviation pc off := (wz (addr! (AddrAUS.f_build_mode+off))).
  #[local] Abbreviation ev m p r := (evtF psegsAUS R Q (MS r F p fc None m (seg_rom psegsAUS))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  #[local] Abbreviation call_regs ret value p q base :=
    (mkR ret x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) value p q x13 x14 x15 x16 x17
       (wz a) (wz SHB) base x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).

  Lemma entry m :
    shbase_ok psegsAUS m -> image_range ->
    ev m (wz AddrAUS.f_dsl_u8) (call_regs (pc 0x54) (wz a) (wz A_SHVAR) (wz rw) x20) ->
    ev m (pc 0x38) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz a) (wz mode) (wz rw) x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros (got & global) image K. unfold A_SHGOT,A_SHVAR in *. do 7 zstep. exact K.
  Qed.

  Lemma second m c :
    0<=c<256 -> mem_inv psegsAUS m -> image_range ->
    (forall tmp1 tmp2,ev m (wz AddrAUS.f_dsl_u8) (call_regs (pc 0x78) (wz a) tmp1 tmp2 (wz (c mod 5)))) ->
    ev m (pc 0x54) (call_regs x1 (wz c) x11 x12 x20).
  Proof.
    intros val memory image K. do 7 zstep.
    match goal with |- context [wz (?a - ?b)] =>
      let f:=eval pattern c in (a-b =? c mod 5) in
      lazymatch f with ?p c => pose proof (byte_cases p ltac:(vm_compute;reflexivity) c val) as B end;
      cbv beta in B;apply Z.eqb_eq in B;rewrite B
    end. do 2 zstep. apply K.
  Qed.

  Lemma extra m :
    image_range ->
    ev m (wz AddrAUS.f_dsl_u8) (call_regs (pc 0x118) (wz a) x11 x12 x20) ->
    ev m (pc 0x110) (call_regs x1 x10 x11 x12 x20).
  Proof. intros image K. do 2 zstep. exact K. Qed.
End Calls.
