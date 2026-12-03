(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AImg to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AImg.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
Require Export OSSVerify.zlib.sysfail_fuzzer.images.Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
Ltac zify_pre_extra ::= atop_facts.    
Import ListNotations.
Open Scope Z_scope.

Definition asegs : list Segment := Asan.M.loaded_segments.
Definition a_init_pc : N := Asan.M.init_pc.
Definition a_phdrs : PhdrInfo := Asan.M.phdrs.

 
Definition a_ro_lo   : Z := AddrAS.seg0_lo.   Definition a_ro_hi   : Z := AddrAS.seg0_hi.
Definition a_text_lo : Z := AddrAS.seg1_lo.   Definition a_text_hi : Z := AddrAS.seg1_hi.
Definition a_rw1_lo  : Z := AddrAS.seg2_lo.   Definition a_rw1_hi  : Z := AddrAS.seg2_hi.
Definition a_rw2_lo  : Z := AddrAS.seg3_lo.   Definition a_rw2_hi  : Z := AddrAS.img_hi.

 
Definition asan_reserved : list (Z * Z) :=
  [(AddrAS.seg0_lo, addr! (AddrAS.seg0_hi - AddrAS.seg0_lo)); (AddrAS.seg1_lo, addr! (AddrAS.seg1_hi - AddrAS.seg1_lo));
   (AddrAS.seg2_lo, addr! (AddrAS.seg2_hi - AddrAS.seg2_lo)); (AddrAS.seg3_lo, addr! (AddrAS.seg3_hi - AddrAS.seg3_lo))].

Lemma reservedZ_asan : reservedZ asegs = asan_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_reserved_asan :
  segments_reserved asegs =
  [(Z_to_bv 64 AddrAS.seg0_lo, Z_to_bv 64 (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo)));
   (Z_to_bv 64 AddrAS.seg1_lo, Z_to_bv 64 (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)));
   (Z_to_bv 64 AddrAS.seg2_lo, Z_to_bv 64 (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo)));
   (Z_to_bv 64 AddrAS.seg3_lo, Z_to_bv 64 (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

 
Lemma reserved_top_asan : reserved_top (segments_reserved asegs) = AddrAS.img_hi.
Proof. vm_compute. reflexivity. Qed.

 
Lemma a_seg_flags :
  map (fun s => (Z.of_N (seg_base s), Z.of_N (seg_size s), seg_readable s, seg_writable s, seg_executable s)) asegs
  = [(AddrAS.seg0_lo, addr! (AddrAS.seg0_hi - AddrAS.seg0_lo), true, false, false);
     (AddrAS.seg1_lo, addr! (AddrAS.seg1_hi - AddrAS.seg1_lo), true, false, true);
     (AddrAS.seg2_lo, addr! (AddrAS.seg2_hi - AddrAS.seg2_lo), true, true, false);
     (AddrAS.seg3_lo, addr! (AddrAS.seg3_hi - AddrAS.seg3_lo), true, true, false)].
Proof. vm_compute. reflexivity. Qed.

 
Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment asegs z 1 =
    if (AddrAS.seg0_lo <=? z) && (z + 1 <=? AddrAS.seg0_hi) then Some Asan_segment_000
    else if (AddrAS.seg1_lo <=? z) && (z + 1 <=? AddrAS.seg1_hi) then Some Asan_segment_001
    else if (AddrAS.seg2_lo <=? z) && (z + 1 <=? AddrAS.seg2_hi) then Some Asan_segment_002
    else if (AddrAS.seg3_lo <=? z) && (z + 1 <=? AddrAS.img_hi) then Some Asan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

 
Lemma a_ro_addr : forall a : word,
  ro_addr asegs a = ((AddrAS.seg0_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrAS.seg2_lo))%bool.
Proof.
   
  intros a. unfold ro_addr. pose proof (bv_unsigned_in_range 64 a) as R.
  rewrite a_find_segment_1 by lia.
  set (z := bv_unsigned a) in *. clearbody z.
  assert (W0 : seg_writable Asan_segment_000 = false) by reflexivity.
  assert (W1 : seg_writable Asan_segment_001 = false) by reflexivity.
  assert (W2 : seg_writable Asan_segment_002 = true) by reflexivity.
  assert (W3 : seg_writable Asan_segment_003 = true) by reflexivity.
  destruct (Z_lt_le_dec z AddrAS.seg0_lo) as [C0|C0];
  [| destruct (Z_lt_le_dec z AddrAS.seg1_lo) as [C1|C1];
     [| destruct (Z_lt_le_dec z AddrAS.seg2_lo) as [C2|C2];
        [| destruct (Z_lt_le_dec z AddrAS.seg3_lo) as [C3|C3];
           [| destruct (Z_lt_le_dec z AddrAS.img_hi) as [C4|C4]]]]];
  repeat match goal with
    | |- context [?x <=? ?y] =>
        first [rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia]
    | |- context [?x <? ?y] =>
        first [rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia]
    end;
  cbn [andb]; rewrite ?W0, ?W1, ?W2, ?W3; reflexivity.
Qed.

 
 
 

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrAS.img_lo \/ AddrAS.img_hi <= z) ->
  find_segment asegs z n = None.
Proof.
  intros z n Hn Hz. unfold asegs, Asan.M.loaded_segments, Asan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Asan_segment_000)) with AddrAS.seg0_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_000)) with (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Asan_segment_001)) with AddrAS.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_001)) with (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Asan_segment_002)) with AddrAS.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_002)) with (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Asan_segment_003)) with AddrAS.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_003)) with (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrAS.seg0_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg0_lo + (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAS.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg1_lo + (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAS.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg2_lo + (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAS.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg3_lo + (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> ro_addr asegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> memory_read asegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> wview asegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> seg_rom asegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> mrd asegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 
Notation rng_aimg RNG := (rng RNG AddrAS.img_lo (addr! (AddrAS.img_hi - AddrAS.img_lo))).
