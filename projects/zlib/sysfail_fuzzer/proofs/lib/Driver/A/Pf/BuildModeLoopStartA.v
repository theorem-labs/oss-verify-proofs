(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeBuffer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BuildModeTablesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation segs := psegsAS.
Local Notation table := AddrAS.d_build_mode__extra.
Local Notation entry j := (Prelim.znth ZArmsD.GZ_EXTRA j) (only parsing).
Section Loop.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables mode rw a:Z.
  Definition initial (b q:Z) := mkR x1 x2 x3 x4 (wz (shadow_of (a+16))) (wz (shadow_of (a+32))) x7 x8 x9 (wz (a+16)) (wz mode) (wz rw) (wz a) (wz (a+32)) (wz b) (wz (Z.shiftr a 3)) (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz q) x29 x30 x31.
  Definition branch (b q:Z) (u v:word) := mkR x1 x2 x3 x4 (wz (shadow_of (a+16))) (wz (shadow_of (a+32))) x7 x8 x9 (wz (a+16)) (wz mode) (wz rw) (wz a) (wz (a+32)) (wz b) (wz (Z.shiftr a 3)) (wz SHB) u v x20 x21 x22 x23 x24 x25 x26 x27 (wz q) x29 x30 x31.
  Definition stopped (b:Z) (u v:word) := mkR x1 x2 x3 x4 (wz (shadow_of (a+16))) (wz (shadow_of (a+32))) (wz b) x8 x9 (wz (a+16)) (wz mode) (wz rw) (wz a) (wz (a+32)) (wz b) (wz (Z.shiftr a 3)) (wz SHB) u v x20 x21 x22 x23 x24 x25 x26 x27 (wz 0) x29 x30 x31.
  Definition ready (b q:Z) (p u v:word) := mkR x1 x2 x3 x4 (wz (shadow_of (a+16))) (wz (shadow_of (a+32))) (wz (b+q)) (wz q) (wz table) (wz (a+16)) (wz mode) (wz rw) (wz a) (wz (a+32)) (wz (mode+b)) p (wz SHB) u v x20 x21 x22 x23 x24 x25 x26 x27 (wz (mode+b)) (wz (shadow_of a)) (wz 135) (wz 21).
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (AddrAS.f_build_mode+off)) fc None m (seg_rom segs))).
  #[local] Abbreviation image_range := (rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).

  Lemma choose m b q :
    0<=b<=1 -> 0<=q<=6 -> 0<=mode<2^47 -> mem_inv segs m -> image_range ->
    (q=0 -> forall u v,ev m 0x29c (stopped b u v)) ->
    (0<q -> forall u v,ev m 0x14c (branch b q u v)) ->
    ev m (if b=?0 then 0x148 else 0x294) (initial b q).
  Proof.
    intros base amount dest inv image stop more. unfold initial,stopped,branch in *.
    destruct (Z.eqb_spec b 0);zstep;destruct (Z.eq_dec q 0) as [->|nonzero].
    - brF_t skip. zstep. apply stop;reflexivity.
    - brF_f enter. apply more;lia.
    - brF_f skip. zstep. apply stop;reflexivity.
    - brF_t enter. apply more;lia.
  Qed.

  Lemma prepare m b q u v :
    0<=b<=1 -> 1<=q<=6 -> 0<=a<2^47 -> 0<=mode<2^47 -> image_range ->
    (forall p t w,ev m 0x170 (ready b q p t w)) ->
    ev m 0x14c (branch b q u v).
  Proof.
    intros base amount vm dest image K. unfold branch,ready,shadow_of in *. do 9 zstep. replace (q+b-b) with q by lia. replace (q+b) with (b+q) by lia. replace (b+q + -b) with q by lia. apply K.
  Qed.
End Loop.
