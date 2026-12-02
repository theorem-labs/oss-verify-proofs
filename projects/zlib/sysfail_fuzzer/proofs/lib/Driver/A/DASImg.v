(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
Require Export OSSVerify.zlib.sysfail_fuzzer.images.Asan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegsAS : list Segment := Asan.M.loaded_segments.
Definition p_init_pc : N := Asan.M.init_pc.
Definition p_phdrs : PhdrInfo := Asan.M.phdrs.

 
Definition p_ro_hi   : Z := AddrAS.seg1_lo.
Definition p_text_hi : Z := AddrAS.seg2_lo.
Definition p_rw1_hi  : Z := AddrAS.seg3_lo.
Definition p_rw2_hi  : Z := AddrAS.img_hi.

 
Lemma segments_reserved_plain :
  segments_reserved psegsAS =
  [(Z_to_bv 64 AddrAS.img_lo, Z_to_bv 64 (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo))); (Z_to_bv 64 AddrAS.seg1_lo, Z_to_bv 64 (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)));
   (Z_to_bv 64 AddrAS.seg2_lo, Z_to_bv 64 (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo))); (Z_to_bv 64 AddrAS.seg3_lo, Z_to_bv 64 (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

 
Lemma reserved_top_plain : reserved_top (segments_reserved psegsAS) = AddrAS.img_hi.
Proof. vm_compute. reflexivity. Qed.

 
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegsAS z 1 =
    if (AddrAS.img_lo <=? z) && (z + 1 <=? AddrAS.seg1_lo) then Some Asan_segment_000
    else if (AddrAS.seg1_lo <=? z) && (z + 1 <=? AddrAS.seg2_lo) then Some Asan_segment_001
    else if (AddrAS.seg2_lo <=? z) && (z + 1 <=? AddrAS.seg3_lo) then Some Asan_segment_002
    else if (AddrAS.seg3_lo <=? z) && (z + 1 <=? AddrAS.img_hi) then Some Asan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

 
 
Local Ltac bval :=
  repeat match goal with
         | |- context [?x <=? ?y] => first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]
         | |- context [?x <? ?y] => first [ rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia ]
         end.
Lemma p_ro_addr : forall a : word,
  ro_addr psegsAS a = ((AddrAS.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrAS.seg2_lo))%bool.
Proof.
  intros a. unfold ro_addr. rewrite p_find_segment_1 by (pose proof (bv_unsigned_in_range 64 a); lia).
  pose proof (bv_unsigned_in_range 64 a) as R.
  assert (W : bv_unsigned a < AddrAS.img_lo \/ (AddrAS.img_lo <= bv_unsigned a < AddrAS.seg1_lo)
              \/ (AddrAS.seg1_lo <= bv_unsigned a < AddrAS.seg2_lo) \/ (AddrAS.seg2_lo <= bv_unsigned a < AddrAS.seg3_lo)
              \/ (AddrAS.seg3_lo <= bv_unsigned a < AddrAS.img_hi) \/ AddrAS.img_hi <= bv_unsigned a) by lia.
  destruct W as [W|[W|[W|[W|[W|W]]]]]; bval; cbn; reflexivity.
Qed.

 

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrAS.img_lo \/ AddrAS.img_hi <= z) ->
  find_segment psegsAS z n = None.
Proof.
  intros z n Hn Hz. unfold psegsAS, Asan.M.loaded_segments, Asan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Asan_segment_000)) with AddrAS.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_000)) with (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Asan_segment_001)) with AddrAS.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_001)) with (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Asan_segment_002)) with AddrAS.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_002)) with (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Asan_segment_003)) with AddrAS.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Asan_segment_003)) with (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrAS.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.img_lo + (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAS.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg1_lo + (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAS.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg2_lo + (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAS.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrAS.seg3_lo + (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> ro_addr psegsAS x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> memory_read psegsAS x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> wview psegsAS m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> seg_rom psegsAS x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAS.img_lo \/ AddrAS.img_hi <= bv_unsigned x)%Z -> mrd psegsAS m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

 
Definition RPAGE_SIZE : Z := (addr! (AddrAS.d___libc + 0x30)).     
Definition PREAD_STAGE : Z := AddrAS.d_read_stage.
Definition RAUXV_CELL : Z := (addr! (AddrAS.d___libc + 0x8)).     
Definition rmmap_entry : Z := AddrAS.f_mmap.
Definition rmunmap_entry : Z := AddrAS.f_munmap.
Definition rmprotect_entry : Z := AddrAS.f_mprotect.



Definition PAEF_BLOCK : Z := AddrAS.d_aef_armed.
Definition PAEF_EXT : Z := AddrAS.d_aef_ext.
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrAS.d_dsl_alloc_armed.
Definition paef_arm_entry : Z := AddrAS.f_aef_alloc_arm.
Definition paef_extend_entry : Z := AddrAS.f_aef_alloc_extend.
Definition paef_deny_entry : Z := AddrAS.f_aef_alloc_deny.
Definition paef_count_entry : Z := AddrAS.f_aef_alloc_count.
Definition paef_raw_malloc_entry : Z := AddrAS.f_aef_alloc_raw_malloc.
Definition paef_malloc_entry : Z := AddrAS.f_aef_malloc.
Definition ptarget_alloc_init_entry : Z := AddrAS.f_target_alloc_init.
Definition ptarget_alloc_count_entry : Z := AddrAS.f_target_alloc_count.
Definition ptarget_run_entry : Z := AddrAS.f_target_run.

 
Definition usegs : list Segment := psegsAS.
Definition u_init_pc : N := p_init_pc.
Definition u_phdrs : PhdrInfo := p_phdrs.
Definition UREAD_STAGE : Z := PREAD_STAGE.
Lemma segments_reserved_asan :
  segments_reserved usegs =
  [(Z_to_bv 64 AddrAS.img_lo, Z_to_bv 64 (addr! (AddrAS.seg0_hi - AddrAS.seg0_lo))); (Z_to_bv 64 AddrAS.seg1_lo, Z_to_bv 64 (addr! (AddrAS.seg1_hi - AddrAS.seg1_lo)));
   (Z_to_bv 64 AddrAS.seg2_lo, Z_to_bv 64 (addr! (AddrAS.seg2_hi - AddrAS.seg2_lo))); (Z_to_bv 64 AddrAS.seg3_lo, Z_to_bv 64 (addr! (AddrAS.seg3_hi - AddrAS.seg3_lo)))].
Proof. exact segments_reserved_plain. Qed.
Lemma reserved_top_asan : reserved_top (segments_reserved usegs) = AddrAS.img_hi.
Proof. exact reserved_top_plain. Qed.
