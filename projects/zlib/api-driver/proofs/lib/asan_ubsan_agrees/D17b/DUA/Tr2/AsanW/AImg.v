(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/AImg.v (                                                md5                                 ). Image layout from the r2 ELF program headers through AddrA (seg0..seg3, img_lo/img_hi; r2 RW1 is 0x2000 long, 11-15's 0x3000). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Export Tgt_checksum_fuzzer_dsl_asan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* [comment removed for export] *)
Ltac zify_pre_extra ::= atop_facts.   (* [comment removed for export] *)
Import ListNotations.
Open Scope Z_scope.

Definition asegs : list Segment := Tgt_checksum_fuzzer_dsl_asan.M.loaded_segments.
Definition a_init_pc : N := Tgt_checksum_fuzzer_dsl_asan.M.init_pc.
Definition a_phdrs : PhdrInfo := Tgt_checksum_fuzzer_dsl_asan.M.phdrs.

(* [comment removed for export] *)
Definition a_ro_lo   : Z := AddrA.seg0_lo.   Definition a_ro_hi   : Z := AddrA.seg0_hi.
Definition a_text_lo : Z := AddrA.seg1_lo.   Definition a_text_hi : Z := AddrA.seg1_hi.
Definition a_rw1_lo  : Z := AddrA.seg2_lo.   Definition a_rw1_hi  : Z := AddrA.seg2_hi.
Definition a_rw2_lo  : Z := AddrA.seg3_lo.   Definition a_rw2_hi  : Z := AddrA.img_hi.

(* [comment removed for export] *)
Definition asan_reserved : list (Z * Z) :=
  [(AddrA.seg0_lo, addr! (AddrA.seg0_hi - AddrA.seg0_lo)); (AddrA.seg1_lo, addr! (AddrA.seg1_hi - AddrA.seg1_lo));
   (AddrA.seg2_lo, addr! (AddrA.seg2_hi - AddrA.seg2_lo)); (AddrA.seg3_lo, addr! (AddrA.seg3_hi - AddrA.seg3_lo))].

Lemma reservedZ_asan : reservedZ asegs = asan_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_reserved_asan :
  segments_reserved asegs =
  [(Z_to_bv 64 AddrA.seg0_lo, Z_to_bv 64 (addr! (AddrA.seg0_hi - AddrA.seg0_lo)));
   (Z_to_bv 64 AddrA.seg1_lo, Z_to_bv 64 (addr! (AddrA.seg1_hi - AddrA.seg1_lo)));
   (Z_to_bv 64 AddrA.seg2_lo, Z_to_bv 64 (addr! (AddrA.seg2_hi - AddrA.seg2_lo)));
   (Z_to_bv 64 AddrA.seg3_lo, Z_to_bv 64 (addr! (AddrA.seg3_hi - AddrA.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma reserved_top_asan : reserved_top (segments_reserved asegs) = AddrA.img_hi.
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma a_seg_flags :
  map (fun s => (Z.of_N (seg_base s), Z.of_N (seg_size s), seg_readable s, seg_writable s, seg_executable s)) asegs
  = [(AddrA.seg0_lo, addr! (AddrA.seg0_hi - AddrA.seg0_lo), true, false, false);
     (AddrA.seg1_lo, addr! (AddrA.seg1_hi - AddrA.seg1_lo), true, false, true);
     (AddrA.seg2_lo, addr! (AddrA.seg2_hi - AddrA.seg2_lo), true, true, false);
     (AddrA.seg3_lo, addr! (AddrA.seg3_hi - AddrA.seg3_lo), true, true, false)].
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment asegs z 1 =
    if (AddrA.seg0_lo <=? z) && (z + 1 <=? AddrA.seg0_hi) then Some Tgt_checksum_fuzzer_dsl_asan_segment_000
    else if (AddrA.seg1_lo <=? z) && (z + 1 <=? AddrA.seg1_hi) then Some Tgt_checksum_fuzzer_dsl_asan_segment_001
    else if (AddrA.seg2_lo <=? z) && (z + 1 <=? AddrA.seg2_hi) then Some Tgt_checksum_fuzzer_dsl_asan_segment_002
    else if (AddrA.seg3_lo <=? z) && (z + 1 <=? AddrA.img_hi) then Some Tgt_checksum_fuzzer_dsl_asan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

(* [comment removed for export] *)
Lemma a_ro_addr : forall a : word,
  ro_addr asegs a = ((AddrA.seg0_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrA.seg2_lo))%bool.
Proof.
  (*     size gate: the 11-15 proof split all nine comparisons (512 cases, a cbn over the segment records in each:
     2.6 s); here six address intervals, each comparison decided by lia, the flags read once. *)
  intros a. unfold ro_addr. pose proof (bv_unsigned_in_range 64 a) as R.
  rewrite a_find_segment_1 by lia.
  set (z := bv_unsigned a) in *. clearbody z.
  assert (W0 : seg_writable Tgt_checksum_fuzzer_dsl_asan_segment_000 = false) by reflexivity.
  assert (W1 : seg_writable Tgt_checksum_fuzzer_dsl_asan_segment_001 = false) by reflexivity.
  assert (W2 : seg_writable Tgt_checksum_fuzzer_dsl_asan_segment_002 = true) by reflexivity.
  assert (W3 : seg_writable Tgt_checksum_fuzzer_dsl_asan_segment_003 = true) by reflexivity.
  destruct (Z_lt_le_dec z AddrA.seg0_lo) as [C0|C0];
  [| destruct (Z_lt_le_dec z AddrA.seg1_lo) as [C1|C1];
     [| destruct (Z_lt_le_dec z AddrA.seg2_lo) as [C2|C2];
        [| destruct (Z_lt_le_dec z AddrA.seg3_lo) as [C3|C3];
           [| destruct (Z_lt_le_dec z AddrA.img_hi) as [C4|C4]]]]];
  repeat match goal with
    | |- context [?x <=? ?y] =>
        first [rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia]
    | |- context [?x <? ?y] =>
        first [rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia]
    end;
  cbn [andb]; rewrite ?W0, ?W1, ?W2, ?W3; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrA.img_lo \/ AddrA.img_hi <= z) ->
  find_segment asegs z n = None.
Proof.
  intros z n Hn Hz. unfold asegs, Tgt_checksum_fuzzer_dsl_asan.M.loaded_segments, Tgt_checksum_fuzzer_dsl_asan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_000)) with AddrA.seg0_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_000)) with (addr! (AddrA.seg0_hi - AddrA.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_001)) with AddrA.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_001)) with (addr! (AddrA.seg1_hi - AddrA.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_002)) with AddrA.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_002)) with (addr! (AddrA.seg2_hi - AddrA.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_003)) with AddrA.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_003)) with (addr! (AddrA.seg3_hi - AddrA.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrA.seg0_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg0_lo + (addr! (AddrA.seg0_hi - AddrA.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrA.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg1_lo + (addr! (AddrA.seg1_hi - AddrA.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrA.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg2_lo + (addr! (AddrA.seg2_hi - AddrA.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrA.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg3_lo + (addr! (AddrA.seg3_hi - AddrA.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> ro_addr asegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> memory_read asegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> wview asegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> seg_rom asegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> mrd asegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* rng RNG lo len: the 11-15 len was the image length (its image top minus its image bottom); r2: img_hi - img_lo *)
Notation rng_aimg RNG := (rng RNG AddrA.img_lo (addr! (AddrA.img_hi - AddrA.img_lo))).
