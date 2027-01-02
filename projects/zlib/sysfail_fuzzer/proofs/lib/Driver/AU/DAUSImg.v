(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
Require Export OSSVerify.zlib.sysfail_fuzzer.images.AsanUbsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegsAUS : list Segment := AsanUbsan.M.loaded_segments.
Definition p_init_pc : N := AsanUbsan.M.init_pc.
Definition p_phdrs : PhdrInfo := AsanUbsan.M.phdrs.

 
Definition p_ro_hi   : Z := AddrAUS.seg1_lo.
Definition p_text_hi : Z := AddrAUS.seg2_lo.
Definition p_rw1_hi  : Z := AddrAUS.seg3_lo.
Definition p_rw2_hi  : Z := AddrAUS.img_hi.

 
Lemma segments_reserved_plain :
  segments_reserved psegsAUS =
  [(Z_to_bv 64 AddrAUS.img_lo, Z_to_bv 64 (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo))); (Z_to_bv 64 AddrAUS.seg1_lo, Z_to_bv 64 (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)));
   (Z_to_bv 64 AddrAUS.seg2_lo, Z_to_bv 64 (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo))); (Z_to_bv 64 AddrAUS.seg3_lo, Z_to_bv 64 (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

 
Lemma reserved_top_plain : reserved_top (segments_reserved psegsAUS) = AddrAUS.img_hi.
Proof. vm_compute. reflexivity. Qed.

 
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegsAUS z 1 =
    if (AddrAUS.img_lo <=? z) && (z + 1 <=? AddrAUS.seg1_lo) then Some AsanUbsan_segment_000
    else if (AddrAUS.seg1_lo <=? z) && (z + 1 <=? AddrAUS.seg2_lo) then Some AsanUbsan_segment_001
    else if (AddrAUS.seg2_lo <=? z) && (z + 1 <=? AddrAUS.seg3_lo) then Some AsanUbsan_segment_002
    else if (AddrAUS.seg3_lo <=? z) && (z + 1 <=? AddrAUS.img_hi) then Some AsanUbsan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

 
 
Local Ltac bval :=
  repeat match goal with
         | |- context [?x <=? ?y] => first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]
         | |- context [?x <? ?y] => first [ rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia ]
         end.
Lemma p_ro_addr : forall a : word,
  ro_addr psegsAUS a = ((AddrAUS.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrAUS.seg2_lo))%bool.
Proof.
  intros a. unfold ro_addr. rewrite p_find_segment_1 by (pose proof (bv_unsigned_in_range 64 a); lia).
  pose proof (bv_unsigned_in_range 64 a) as R.
  assert (W : bv_unsigned a < AddrAUS.img_lo \/ (AddrAUS.img_lo <= bv_unsigned a < AddrAUS.seg1_lo)
              \/ (AddrAUS.seg1_lo <= bv_unsigned a < AddrAUS.seg2_lo) \/ (AddrAUS.seg2_lo <= bv_unsigned a < AddrAUS.seg3_lo)
              \/ (AddrAUS.seg3_lo <= bv_unsigned a < AddrAUS.img_hi) \/ AddrAUS.img_hi <= bv_unsigned a) by lia.
  destruct W as [W|[W|[W|[W|[W|W]]]]]; bval; cbn; reflexivity.
Qed.

 

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrAUS.img_lo \/ AddrAUS.img_hi <= z) ->
  find_segment psegsAUS z n = None.
Proof.
  intros z n Hn Hz. unfold psegsAUS, AsanUbsan.M.loaded_segments, AsanUbsan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base AsanUbsan_segment_000)) with AddrAUS.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_000)) with (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base AsanUbsan_segment_001)) with AddrAUS.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_001)) with (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base AsanUbsan_segment_002)) with AddrAUS.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_002)) with (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base AsanUbsan_segment_003)) with AddrAUS.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_003)) with (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrAUS.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.img_lo + (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAUS.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg1_lo + (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAUS.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg2_lo + (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAUS.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg3_lo + (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> ro_addr psegsAUS x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> memory_read psegsAUS x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> wview psegsAUS m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> seg_rom psegsAUS x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> mrd psegsAUS m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

 
Definition RPAGE_SIZE : Z := (addr! (AddrAUS.d___libc + 0x30)).     
Definition PREAD_STAGE : Z := AddrAUS.d_read_stage.
Definition RAUXV_CELL : Z := (addr! (AddrAUS.d___libc + 0x8)).     
Definition rmmap_entry : Z := AddrAUS.f_mmap.
Definition rmunmap_entry : Z := AddrAUS.f_munmap.
Definition rmprotect_entry : Z := AddrAUS.f_mprotect.



Definition PAEF_BLOCK : Z := AddrAUS.d_aef_armed.
Definition PAEF_EXT : Z := AddrAUS.d_aef_ext.
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrAUS.d_dsl_alloc_armed.
Definition paef_arm_entry : Z := AddrAUS.f_aef_alloc_arm.
Definition paef_extend_entry : Z := AddrAUS.f_aef_alloc_extend.
Definition paef_deny_entry : Z := AddrAUS.f_aef_alloc_deny.
Definition paef_count_entry : Z := AddrAUS.f_aef_alloc_count.
Definition paef_raw_malloc_entry : Z := AddrAUS.f_aef_alloc_raw_malloc.
Definition paef_malloc_entry : Z := AddrAUS.f_aef_malloc.
Definition ptarget_alloc_init_entry : Z := AddrAUS.f_target_alloc_init.
Definition ptarget_alloc_count_entry : Z := AddrAUS.f_target_alloc_count.
Definition ptarget_run_entry : Z := AddrAUS.f_target_run.

 
Definition usegs : list Segment := psegsAUS.
Definition u_init_pc : N := p_init_pc.
Definition u_phdrs : PhdrInfo := p_phdrs.
Definition UREAD_STAGE : Z := PREAD_STAGE.
Lemma segments_reserved_asan :
  segments_reserved usegs =
  [(Z_to_bv 64 AddrAUS.img_lo, Z_to_bv 64 (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo))); (Z_to_bv 64 AddrAUS.seg1_lo, Z_to_bv 64 (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)));
   (Z_to_bv 64 AddrAUS.seg2_lo, Z_to_bv 64 (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo))); (Z_to_bv 64 AddrAUS.seg3_lo, Z_to_bv 64 (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)))].
Proof. exact segments_reserved_plain. Qed.
Lemma reserved_top_asan : reserved_top (segments_reserved usegs) = AddrAUS.img_hi.
Proof. exact reserved_top_plain. Qed.
