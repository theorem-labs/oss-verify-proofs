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
Local Notation table := AddrAS.d_build_mode__base.
Local Notation entry j := (Prelim.znth ZArmsD.GZ_BASE j) (only parsing).
Section Base.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables mode rw nx j:Z.
  Definition regs (slot aux tmp count:word) := mkR x1 x2 x3 x4 x5 x6 aux x8 x9 x10 (wz mode) (wz rw) x13 x14 slot x16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz nx) tmp count x31.
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (addr! (AddrAS.f_build_mode+off))) fc None m (seg_rom segs))).
  #[local] Abbreviation image_range := (rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).

  Lemma select m :
    0<=j<5 -> 0<table<2^47 -> image_range -> rng R (shadow_of (table+j)) 1 ->
    (exists k,ov_read_bytes segs m (wz (shadow_of (table+j))) 1=Some [Z_to_bv 8 k] /\ addr_ok (table+j) k) ->
    (j=3 -> forall a b k:word, ev m 0x148 (regs (wz 0) a b k)) ->
    (j<>3 -> forall a b k,ev m 0x278 (regs (wz (table+j)) a b k)) ->
    ev m 0x13c (regs x15 (wz j) x29 x30).
  Proof.
    intros bound pos image shade (k & check & valid) empty fill. unfold regs,shadow_of in *.
    do 2 zstep. destruct (Z.eq_dec j 3) as [->|different].
    - brF_f skip. zstep. apply empty;reflexivity.
    - brF_t present.
    do 6 zstep. destruct valid as [->|(small & allowed)];
      [zstep;if_false|rewrite ASegKitA.sxb_small by lia;zstep;brF_t partial;do 2 zstep;rewrite ASegKitA.lts_land7 by lia];
      apply fill;assumption.
  Qed.

  Lemma write m a b k old tail :
    0<=j<5 -> 0<table<2^47 -> 0<=mode<2^47 -> 0<=entry j<256 -> mem_inv segs m ->
    u8arr segs m mode (old::tail) -> rng R mode 1 -> rng R (shadow_of mode) 1 -> rng R (table+j) 1 -> image_range ->
    ov_read_bytes segs m (wz (shadow_of mode)) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes segs m (wz (table+j)) 1=Some [Z_to_bv 8 (entry j)] ->
    (forall m' a b k:_,u8arr segs m' mode (Z_to_bv 8 (entry j)::tail) -> munch [(mode,mode+1)] m m' ->
      wmono segs m m' -> mem_inv segs m' -> ev m' 0x294 (regs (wz 1) a b k)) ->
    ev m 0x278 (regs (wz (table+j)) a b k).
  Proof.
    intros bound pos dest val inv bytes data shade source image check read K.
    destruct (BuildModeBuffer.append segs m mode 0 (entry j) [] old tail inv bytes eq_refl val)
      as (ok & wrote & changed & mono & memory).
    cbn [app] in wrote. rewrite !Z.add_0_r in ok,wrote,changed,mono,memory.
    unfold shadow_of,regs in *. do 4 zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. if_false.
    do 2 zstep. eapply K;eassumption.
  Qed.
  Lemma run ctx m old tail :
    0<=j<5 -> 0<=mode<2^47 -> fpA ctx R -> glob_shzSA m -> mem_inv segs m -> image_range ->
    u8arr segs m mode (old::tail) -> rng R mode 1 -> rng R (shadow_of mode) 1 ->
    ov_read_bytes segs m (wz (shadow_of mode)) 1=Some [Z_to_bv 8 0] ->
    (forall m' a b k, u8arr segs m' mode ((if j=?3 then old else Z_to_bv 8 (entry j))::tail) ->
       munch [(mode,mode+1)] m m' -> wmono segs m m' -> mem_inv segs m' ->
       (j=3 -> ev m' 0x148 (regs (wz 0) a b k)) /\
       (j<>3 -> ev m' 0x294 (regs (wz 1) a b k))) ->
    ev m 0x13c (regs x15 (wz j) x29 x30).
  Proof.
    intros bound dest frame globals inv image bytes data shade check K.
    destruct (BuildModeTablesA.lookup ctx R m false j bound frame globals inv)
      as (address & val & table_data & table_shade & table_byte & partial).
    eapply select;try eassumption;[vm_compute;intuition congruence| |].
    - intros eq a b k. rewrite eq in K. exact (proj1 (K m a b k bytes (munch_refl _ m) (wmono_refl segs m) inv) eq_refl).
    - intros diff a b k. eapply write;try eassumption;[vm_compute;intuition congruence|].
      intros m' aa bb kk changed writes mono memory.
      rewrite (proj2 (Z.eqb_neq _ _) diff) in K. apply (proj2 (K m' aa bb kk changed writes mono memory) diff).
  Qed.
End Base.
