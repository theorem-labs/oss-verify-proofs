(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                           ,                
   11-15 ASan+UBSan text D17b/Both/AsanW/AImg.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv).
   RETARGET r1 (           , by hand): the image is the r2 AU memimage Tgt_checksum_fuzzer_dsl_asan_ubsan (was
   Tgt_checksum_fuzzer_dsl_both); every segment bound is an AddrAU layout name (seg0_lo .. seg3_hi, img_lo, img_hi), as
   D17b/DUAU/DAUImg states the same facts for psegs. r2 AU segments (page-rounded): r-- [seg0_lo, seg0_hi), r-x
   [seg1_lo, seg1_hi), rw- [seg2_lo, seg2_hi) (RELRO: .init_array .. .got), rw- [seg3_lo, seg3_hi). Names and statement
   shapes as 11-15. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Export Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Ltac zify_pre_extra ::= atop_facts.
Import ListNotations.
Open Scope Z_scope.

Definition asegs : list Segment := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments.
Definition a_init_pc : N := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc.
Definition a_phdrs : PhdrInfo := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.phdrs.

(** the four loaded segments of the r2 AU image, page-rounded (AddrAU's layout rows) *)
Definition a_ro_lo   : Z := AddrAU.seg0_lo.   Definition a_ro_hi   : Z := AddrAU.seg0_hi.
Definition a_text_lo : Z := AddrAU.seg1_lo.   Definition a_text_hi : Z := AddrAU.seg1_hi.
Definition a_rw1_lo  : Z := AddrAU.seg2_lo.   Definition a_rw1_hi  : Z := AddrAU.seg2_hi.
Definition a_rw2_lo  : Z := AddrAU.seg3_lo.   Definition a_rw2_hi  : Z := AddrAU.seg3_hi.

(** [Run.segments_reserved] of the image, as Z pairs (base, size) *)
Definition asan_reserved : list (Z * Z) :=
  [(AddrAU.seg0_lo, (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo))); (AddrAU.seg1_lo, (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)));
   (AddrAU.seg2_lo, (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo))); (AddrAU.seg3_lo, (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)))].

Lemma reservedZ_asan : reservedZ asegs = asan_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_reserved_asan :
  segments_reserved asegs =
  [(Z_to_bv 64 AddrAU.seg0_lo, Z_to_bv 64 (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo))); (Z_to_bv 64 AddrAU.seg1_lo, Z_to_bv 64 (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)));
   (Z_to_bv 64 AddrAU.seg2_lo, Z_to_bv 64 (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo))); (Z_to_bv 64 AddrAU.seg3_lo, Z_to_bv 64 (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

Lemma reserved_top_asan : reserved_top (segments_reserved asegs) = AddrAU.img_hi.
Proof. vm_compute. reflexivity. Qed.

Lemma a_seg_flags :
  map (fun s => (Z.of_N (seg_base s), Z.of_N (seg_size s), seg_readable s, seg_writable s, seg_executable s)) asegs
  = [(AddrAU.seg0_lo, (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo)), true, false, false); (AddrAU.seg1_lo, (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)), true, false, true);
     (AddrAU.seg2_lo, (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo)), true, true, false); (AddrAU.seg3_lo, (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)), true, true, false)].
Proof. vm_compute. reflexivity. Qed.

Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment asegs z 1 =
    if (AddrAU.seg0_lo <=? z) && (z + 1 <=? AddrAU.seg0_hi) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000
    else if (AddrAU.seg1_lo <=? z) && (z + 1 <=? AddrAU.seg1_hi) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001
    else if (AddrAU.seg2_lo <=? z) && (z + 1 <=? AddrAU.seg2_hi) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002
    else if (AddrAU.seg3_lo <=? z) && (z + 1 <=? AddrAU.seg3_hi) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma a_ro_addr : forall a : word,
  ro_addr asegs a = ((AddrAU.seg0_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrAU.seg2_lo))%bool.
Proof.
  (* RETARGET r1: the 11-15 proof (a 512-case destruct, 2.07 s, over the     2 s gate) is replaced by DAUImg's built
     p_ro_addr: asegs and DAUImg.psegs are the same segment list, and AddrAU.seg0_lo = AddrAU.img_lo *)
  intros a. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.p_ro_addr a).
Qed.

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrAU.img_lo \/ AddrAU.img_hi <= z) ->
  find_segment asegs z n = None.
Proof.
  intros z n Hn Hz. unfold asegs, Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments, Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000)) with AddrAU.seg0_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000)) with (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001)) with AddrAU.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001)) with (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002)) with AddrAU.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002)) with (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003)) with AddrAU.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003)) with (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrAU.seg0_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg0_lo + (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAU.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg1_lo + (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAU.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg2_lo + (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAU.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg3_lo + (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> ro_addr asegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> memory_read asegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> wview asegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> seg_rom asegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> mrd asegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(** the image's address range as a footprint range [img_lo, img_hi) *)
Notation rng_aimg RNG := (rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo))).
