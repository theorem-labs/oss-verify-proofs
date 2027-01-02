(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate DPImg to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Inputs Require Export Src_zlib_checksum_fuzzer_dsl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegs : list Segment := Src_zlib_checksum_fuzzer_dsl.M.loaded_segments.
Definition p_init_pc : N := Src_zlib_checksum_fuzzer_dsl.M.init_pc.
Definition p_phdrs : PhdrInfo := Src_zlib_checksum_fuzzer_dsl.M.phdrs.

 
  Definition p_ro_hi   : Z := AddrP.seg1_lo.
  Definition p_text_hi : Z := AddrP.seg2_lo.
  Definition p_rw1_hi  : Z := AddrP.seg3_lo.
  Definition p_rw2_hi  : Z := AddrP.img_hi.



 
 

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 AddrP.img_lo, Z_to_bv 64 (addr! (AddrP.seg0_hi - AddrP.seg0_lo))); (Z_to_bv 64 AddrP.seg1_lo, Z_to_bv 64 (addr! (AddrP.seg1_hi - AddrP.seg1_lo)));
   (Z_to_bv 64 AddrP.seg2_lo, Z_to_bv 64 (addr! (AddrP.seg2_hi - AddrP.seg2_lo))); (Z_to_bv 64 AddrP.seg3_lo, Z_to_bv 64 (addr! (AddrP.seg3_hi - AddrP.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.



Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = AddrP.img_hi.
Proof. vm_compute. reflexivity. Qed.

 
 

 
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (AddrP.img_lo <=? z) && (z + 1 <=? AddrP.seg1_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_000
    else if (AddrP.seg1_lo <=? z) && (z + 1 <=? AddrP.seg2_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_001
    else if (AddrP.seg2_lo <=? z) && (z + 1 <=? AddrP.seg3_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_002
    else if (AddrP.seg3_lo <=? z) && (z + 1 <=? AddrP.img_hi) then Some Src_zlib_checksum_fuzzer_dsl_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

 
Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((AddrP.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrP.seg2_lo))%bool.
Proof.
  intros a. unfold ro_addr. rewrite p_find_segment_1 by (pose proof (bv_unsigned_in_range 64 a); lia).
  pose proof (bv_unsigned_in_range 64 a) as R.
  destruct (Z.leb_spec0 AddrP.img_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrP.seg1_lo);
  destruct (Z.leb_spec0 AddrP.seg1_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrP.seg2_lo);
  destruct (Z.leb_spec0 AddrP.seg2_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrP.seg3_lo);
  destruct (Z.leb_spec0 AddrP.seg3_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrP.img_hi);
  destruct (Z.ltb_spec0 (bv_unsigned a) AddrP.seg2_lo); cbn; try reflexivity; lia.
Qed.

 
 
 

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrP.img_lo \/ AddrP.img_hi <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, Src_zlib_checksum_fuzzer_dsl.M.loaded_segments, Src_zlib_checksum_fuzzer_dsl_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_000)) with AddrP.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_000)) with (addr! (AddrP.seg0_hi - AddrP.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_001)) with AddrP.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_001)) with (addr! (AddrP.seg1_hi - AddrP.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_002)) with AddrP.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_002)) with (addr! (AddrP.seg2_hi - AddrP.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_003)) with AddrP.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_003)) with (addr! (AddrP.seg3_hi - AddrP.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrP.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.img_lo + (addr! (AddrP.seg0_hi - AddrP.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrP.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.seg1_lo + (addr! (AddrP.seg1_hi - AddrP.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrP.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.seg2_lo + (addr! (AddrP.seg2_hi - AddrP.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrP.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.seg3_lo + (addr! (AddrP.seg3_hi - AddrP.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.



Definition RPAGE_SIZE : Z := (addr! (AddrP.d___libc + 0x30)).     
Definition PREAD_STAGE : Z := AddrP.d_read_stage.    
Definition RAUXV_CELL : Z := (addr! (AddrP.d___libc + 0x8)).     
Definition rmmap_entry : Z := AddrP.f_mmap.
Definition rmunmap_entry : Z := AddrP.f_munmap.
Definition rmprotect_entry : Z := AddrP.f_mprotect.



Definition PAEF_BLOCK : Z := AddrP.d_aef_armed.     
Definition PAEF_EXT : Z := AddrP.d_aef_ext.       
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrP.d_dsl_alloc_armed.   
Definition paef_arm_entry : Z := AddrP.f_aef_alloc_arm.          
Definition paef_extend_entry : Z := AddrP.f_aef_alloc_extend.       
Definition paef_deny_entry : Z := AddrP.f_aef_alloc_deny.         
Definition paef_count_entry : Z := AddrP.f_aef_alloc_count.        
Definition paef_raw_malloc_entry : Z := AddrP.f_aef_alloc_raw_malloc.   
Definition paef_malloc_entry : Z := AddrP.f_aef_malloc.       
Definition ptarget_alloc_init_entry : Z := AddrP.f_target_alloc_init.    
Definition ptarget_alloc_count_entry : Z := AddrP.f_target_alloc_count.   
Definition ptarget_run_entry : Z := AddrP.f_target_run.
