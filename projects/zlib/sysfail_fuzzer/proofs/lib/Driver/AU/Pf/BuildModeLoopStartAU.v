(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeBuffer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeTablesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation segs := psegsAUS.
Local Notation table := AddrAUS.d_build_mode__extra.
Local Notation entry j := (Prelim.znth ZArmsD.GZ_EXTRA j) (only parsing).
Section Loop.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables mode rw a:Z.
  Definition initial (b q:Z) := mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) (wz q) x11 x12 x13 x14 x15 x16 x17 (wz a) (wz SHB) x20 (wz b) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
  Definition branch (b q:Z) (u v:word) := mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) (wz q) u v x13 x14 x15 x16 x17 (wz a) (wz SHB) (wz (18446744073709551615-mode)) (wz b) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
  Definition stopped (b:Z) (u v:word) := mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) (wz 0) u v x13 x14 x15 x16 x17 (wz a) (wz SHB) (wz (18446744073709551615-mode)) (wz b) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
  Definition ready (b q:Z) (p u v:word) := mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) p v u x13 x14 x15 x16 x17 (wz a) (wz SHB) (wz (18446744073709551615-mode)) (wz (b+q)) (wz b) (wz 135) (wz 21) (wz table) (wz (b+q)) (wz (18446744073709551615-table)) x28 x29 x30 x31.
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (AddrAUS.f_build_mode+off)) fc None m (seg_rom segs))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma choose m b q :
    0<=b<=1 -> 0<=q<256 -> 0<=mode<2^47 -> mem_inv segs m -> image_range ->
    ((q mod 7)=0 -> forall u v,ev m 0x1a8 (stopped b u v)) ->
    (0<(q mod 7) -> forall u v,ev m 0xec (branch b (q mod 7) u v)) ->
    ev m 0xc8 (initial b q).
  Proof.
    intros base amount dest inv image stop more. unfold initial,stopped,branch in *.
    do 9 zstep.
    assert (mask:Z.land mode 18446744073709551615=mode) by
      (change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones,Z.mod_small by lia;reflexivity).
    rewrite ?mask,lxor_ones64 by lia.
    match goal with |- evtF _ _ _ (MS _ _ (if bv_eqb (wz ?res) _ then _ else _) _ _ _ _) =>
      let test:=eval pattern q in (res =? q mod 7) in
      lazymatch test with ?p q => pose proof (byte_cases p ltac:(vm_compute;reflexivity) q amount) as computed end;
      cbv beta in computed;apply Z.eqb_eq in computed;rewrite computed end.
    destruct (Z.eq_dec (q mod 7) 0) as [zero|nonzero].
    - rewrite zero. brF_t skip. apply stop;exact zero.
    - brF_f enter. apply more. pose proof (Z.mod_pos_bound q 7 ltac:(lia));lia.
  Qed.

  Lemma prepare m b q u v :
    0<=b<=1 -> 1<=q<=6 -> 0<=a<2^47 -> 0<=mode<2^47 -> image_range ->
    (forall p t w,ev m 0x110 (ready b q p t w)) ->
    ev m 0xec (branch b q u v).
  Proof.
    intros base amount vm dest image K. unfold branch,ready,shadow_of in *. do 9 zstep. change 4294967295 with (Z.ones 32). rewrite Z.land_ones,Z.mod_small by lia. apply K.
  Qed.
End Loop.
