(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
Require Export OSSVerify.zlib.sysfail_fuzzer.images.Plain.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegsS : list Segment := Plain.M.loaded_segments.
Definition p_init_pc : N := Plain.M.init_pc.
Definition p_phdrs : PhdrInfo := Plain.M.phdrs.

 
Definition p_ro_hi   : Z := AddrPS.seg1_lo.
Definition p_text_hi : Z := AddrPS.seg2_lo.
Definition p_rw1_hi  : Z := AddrPS.seg3_lo.
Definition p_rw2_hi  : Z := AddrPS.img_hi.

 
Lemma segments_reserved_plain :
  segments_reserved psegsS =
  [(Z_to_bv 64 AddrPS.img_lo, Z_to_bv 64 (addr! (AddrPS.seg0_hi - AddrPS.seg0_lo))); (Z_to_bv 64 AddrPS.seg1_lo, Z_to_bv 64 (addr! (AddrPS.seg1_hi - AddrPS.seg1_lo)));
   (Z_to_bv 64 AddrPS.seg2_lo, Z_to_bv 64 (addr! (AddrPS.seg2_hi - AddrPS.seg2_lo))); (Z_to_bv 64 AddrPS.seg3_lo, Z_to_bv 64 (addr! (AddrPS.seg3_hi - AddrPS.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

 
Lemma reserved_top_plain : reserved_top (segments_reserved psegsS) = AddrPS.img_hi.
Proof. vm_compute. reflexivity. Qed.

 
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegsS z 1 =
    if (AddrPS.img_lo <=? z) && (z + 1 <=? AddrPS.seg1_lo) then Some Plain_segment_000
    else if (AddrPS.seg1_lo <=? z) && (z + 1 <=? AddrPS.seg2_lo) then Some Plain_segment_001
    else if (AddrPS.seg2_lo <=? z) && (z + 1 <=? AddrPS.seg3_lo) then Some Plain_segment_002
    else if (AddrPS.seg3_lo <=? z) && (z + 1 <=? AddrPS.img_hi) then Some Plain_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

 


Local Ltac bval :=
  repeat match goal with
         | |- context [?x <=? ?y] => first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]
         | |- context [?x <? ?y] => first [ rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia ]
         end.
Lemma p_ro_addr : forall a : word,
  ro_addr psegsS a = ((AddrPS.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrPS.seg2_lo))%bool.
Proof.
  intros a. unfold ro_addr. rewrite p_find_segment_1 by (pose proof (bv_unsigned_in_range 64 a); lia).
  pose proof (bv_unsigned_in_range 64 a) as R.
  assert (W : bv_unsigned a < AddrPS.img_lo \/ (AddrPS.img_lo <= bv_unsigned a < AddrPS.seg1_lo)
              \/ (AddrPS.seg1_lo <= bv_unsigned a < AddrPS.seg2_lo) \/ (AddrPS.seg2_lo <= bv_unsigned a < AddrPS.seg3_lo)
              \/ (AddrPS.seg3_lo <= bv_unsigned a < AddrPS.img_hi) \/ AddrPS.img_hi <= bv_unsigned a) by lia.
  destruct W as [W|[W|[W|[W|[W|W]]]]]; bval; cbn; reflexivity.
Qed.

 

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrPS.img_lo \/ AddrPS.img_hi <= z) ->
  find_segment psegsS z n = None.
Proof.
  intros z n Hn Hz. unfold psegsS, Plain.M.loaded_segments, Plain_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Plain_segment_000)) with AddrPS.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Plain_segment_000)) with (addr! (AddrPS.seg0_hi - AddrPS.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Plain_segment_001)) with AddrPS.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Plain_segment_001)) with (addr! (AddrPS.seg1_hi - AddrPS.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Plain_segment_002)) with AddrPS.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Plain_segment_002)) with (addr! (AddrPS.seg2_hi - AddrPS.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Plain_segment_003)) with AddrPS.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Plain_segment_003)) with (addr! (AddrPS.seg3_hi - AddrPS.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrPS.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrPS.img_lo + (addr! (AddrPS.seg0_hi - AddrPS.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrPS.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrPS.seg1_lo + (addr! (AddrPS.seg1_hi - AddrPS.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrPS.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrPS.seg2_lo + (addr! (AddrPS.seg2_hi - AddrPS.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrPS.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrPS.seg3_lo + (addr! (AddrPS.seg3_hi - AddrPS.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrPS.img_lo \/ AddrPS.img_hi <= bv_unsigned x)%Z -> ro_addr psegsS x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrPS.img_lo \/ AddrPS.img_hi <= bv_unsigned x)%Z -> memory_read psegsS x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrPS.img_lo \/ AddrPS.img_hi <= bv_unsigned x)%Z -> wview psegsS m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrPS.img_lo \/ AddrPS.img_hi <= bv_unsigned x)%Z -> seg_rom psegsS x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrPS.img_lo \/ AddrPS.img_hi <= bv_unsigned x)%Z -> mrd psegsS m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.



Definition RPAGE_SIZE : Z := (addr! (AddrPS.d___libc + 0x30)).     
Definition PREAD_STAGE : Z := AddrPS.d_read_stage.
Definition RAUXV_CELL : Z := (addr! (AddrPS.d___libc + 0x8)).     
Definition rmmap_entry : Z := AddrPS.f_mmap.
Definition rmunmap_entry : Z := AddrPS.f_munmap.
Definition rmprotect_entry : Z := AddrPS.f_mprotect.



Definition PAEF_BLOCK : Z := AddrPS.d_aef_armed.
Definition PAEF_EXT : Z := AddrPS.d_aef_ext.
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrPS.d_dsl_alloc_armed.
Definition paef_arm_entry : Z := AddrPS.f_aef_alloc_arm.
Definition paef_extend_entry : Z := AddrPS.f_aef_alloc_extend.
Definition paef_deny_entry : Z := AddrPS.f_aef_alloc_deny.
Definition paef_count_entry : Z := AddrPS.f_aef_alloc_count.
Definition paef_raw_malloc_entry : Z := AddrPS.f_aef_alloc_raw_malloc.
Definition paef_malloc_entry : Z := AddrPS.f_aef_malloc.
Definition ptarget_alloc_init_entry : Z := AddrPS.f_target_alloc_init.
Definition ptarget_alloc_count_entry : Z := AddrPS.f_target_alloc_count.
Definition ptarget_run_entry : Z := AddrPS.f_target_run.
