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
Section Extra.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables mode rw n:Z.
  Definition regs (i:Z) (value scratch tmp:word) := mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) value scratch tmp x13 x14 x15 x16 x17 x18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) (wz i) (wz 135) (wz 21) (wz table) (wz n) (wz (18446744073709551615-table)) x28 x29 x30 x31.
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (addr! (AddrAUS.f_build_mode+off))) fc None m (seg_rom segs))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma reduce m i c scratch tmp :
    0<=c<256 -> image_range ->
    (forall a b,ev m 0x148 (regs i (wz (c mod 21)) a b)) ->
    ev m 0x118 (regs i (wz c) scratch tmp).
  Proof.
    intros byte image K. unfold regs in *. do 12 zstep.
    match goal with |- context [wz (Z.land ?t 255)] =>
      let test := eval pattern c in (Z.land t 255 =? c mod 21) in
      lazymatch test with ?f c =>
        pose proof (byte_cases f ltac:(vm_compute;reflexivity) c byte) as check;
        cbv beta in check;apply Z.eqb_eq in check;rewrite check
      end
    end. apply K.
  Qed.

  Lemma fetch m i j scratch tmp :
    0<=mode<2^47 -> 0<=i<n -> n<=7 -> 0<=j<21 ->
    (0<table<2^47) -> rng R (shadow_of (table+j)) 1 -> image_range ->
    (exists k,ov_read_bytes segs m (wz (shadow_of (table+j))) 1=Some [Z_to_bv 8 k] /\ addr_ok (table+j) k) ->
    (forall a b,ev m 0x164 (regs i (wz (table+j)) a b)) ->
    ev m 0x148 (regs i (wz j) scratch tmp).
  Proof.
    intros pos index size ix table_ok shade image (k & check & allowed) K.
    unfold shadow_of,regs in *. zstep. brF_f address_ok. zstep. brF_f dest_ok. do 4 zstep. destruct allowed as [->|(small & inside)].
    - zstep. if_false. apply K.
    - rewrite ASegKitA.sxb_small by lia. zstep. brF_t partial. do 2 zstep. rewrite ASegKitA.lts_land7 by lia. cbn [negb]. zstep. apply K.
  Qed.

  Lemma append m i j scratch tmp (pre:list byte) old tail :
    0<=i<n -> n<=7 -> 0<=mode<2^47 -> i=Z.of_nat (length pre) -> 0<=entry j<256 ->
    mem_inv segs m -> u8arr segs m mode (pre++old::tail) ->
    rng R (mode+i) 1 -> rng R (shadow_of (mode+i)) 1 -> rng R (table+j) 1 -> image_range ->
    ov_read_bytes segs m (wz (shadow_of (mode+i))) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes segs m (wz (table+j)) 1=Some [Z_to_bv 8 (entry j)] ->
    (forall m',u8arr segs m' mode (pre++Z_to_bv 8 (entry j)::tail) -> munch [(mode+i,mode+i+1)] m m' ->
      wmono segs m m' -> mem_inv segs m' ->
      ev m' 0x184 (regs (i+1) (wz (entry j)) (wz (mode+i)) (wz 0))) ->
    ev m 0x164 (regs i (wz (table+j)) scratch tmp).
  Proof.
    intros ix size pos offset val inv bytes data shade source image check read K.
    destruct (BuildModeBuffer.append segs m mode i (entry j) pre old tail inv bytes offset val)
      as (ok & wrote & changed & mono & memory).
    unfold shadow_of,regs in *. do 5 zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. if_false. zstep. zstep. eapply K;eassumption.
  Qed.

  Lemma next m i value scratch tmp :
    0<=i<n -> n<=7 -> image_range ->
    (i+1=n -> ev m 0x1a8 (regs (i+1) value scratch tmp)) ->
    (i+1<n -> ev m 0x110 (regs (i+1) value scratch tmp)) ->
    ev m 0x184 (regs (i+1) value scratch tmp).
  Proof.
    intros ix size image last more. unfold regs in *. zstep. destruct (Z.eq_dec (i+1) n).
    - brF_f stop. zstep. apply last;lia.
    - brF_t repeat_loop. apply more;lia.
  Qed.
  Lemma put ctx m i j scratch tmp (pre:list byte) old tail :
    0<=mode<2^47 -> 0<=i<n -> n<=7 -> 0<=j<21 -> i=Z.of_nat (length pre) ->
    fpA ctx R -> glob_shzSAU m -> mem_inv segs m -> image_range ->
    u8arr segs m mode (pre++old::tail) -> rng R (mode+i) 1 -> rng R (shadow_of (mode+i)) 1 ->
    ov_read_bytes segs m (wz (shadow_of (mode+i))) 1=Some [Z_to_bv 8 0] ->
    (forall m' t u,u8arr segs m' mode (pre++Z_to_bv 8 (entry j)::tail) ->
       munch [(mode+i,mode+i+1)] m m' -> wmono segs m m' -> mem_inv segs m' ->
       (i+1=n -> ev m' 0x1a8 (regs (i+1) (wz (entry j)) t u)) /\
       (i+1<n -> ev m' 0x110 (regs (i+1) (wz (entry j)) t u))) ->
    ev m 0x148 (regs i (wz j) scratch tmp).
  Proof.
    intros pos ix size bound len frame globals inv image bytes data shade check K.
    destruct (BuildModeTablesAU.lookup ctx R m true j bound frame globals inv)
      as (address & val & table_data & table_shade & table_byte & partial).
    eapply fetch;try eassumption;[vm_compute;intuition congruence|].
    intros a b. eapply append;try eassumption. intros m' contents writes mono valid.
    apply next;try assumption;apply (K m' _ _ contents writes mono valid).
  Qed.
End Extra.
