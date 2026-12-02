(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]

















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Export Src_zlib_checksum_fuzzer_dsl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegs : list Segment := Src_zlib_checksum_fuzzer_dsl.M.loaded_segments.
Definition p_init_pc : N := Src_zlib_checksum_fuzzer_dsl.M.init_pc.
Definition p_phdrs : PhdrInfo := Src_zlib_checksum_fuzzer_dsl.M.phdrs.

(** Segment windows (Z literals). *)
(* unused in this slice, removed at assembly: p_ro_lo *) Definition p_ro_hi   : Z := AddrP.seg1_lo.
(* unused in this slice, removed at assembly: p_text_lo *) Definition p_text_hi : Z := AddrP.seg2_lo.
(* unused in this slice, removed at assembly: p_rw1_lo *) Definition p_rw1_hi  : Z := AddrP.seg3_lo.
(* unused in this slice, removed at assembly: p_rw2_lo *) Definition p_rw2_hi  : Z := AddrP.img_hi.

(** [Run.segments_reserved] of the image, as Z pairs (base, size): the
    address space the kernel already used at execve (what brk/mmap placement
    must avoid). *)
(* unused in this slice, removed at assembly: plain_reserved *)
(* unused in this slice, removed at assembly: reservedZ_plain *)

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 AddrP.img_lo, Z_to_bv 64 (addr! (AddrP.seg0_hi - AddrP.seg0_lo))); (Z_to_bv 64 AddrP.seg1_lo, Z_to_bv 64 (addr! (AddrP.seg1_hi - AddrP.seg1_lo)));
   (Z_to_bv 64 AddrP.seg2_lo, Z_to_bv 64 (addr! (AddrP.seg2_hi - AddrP.seg2_lo))); (Z_to_bv 64 AddrP.seg3_lo, Z_to_bv 64 (addr! (AddrP.seg3_hi - AddrP.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

(** The top of the reservations ([Run.valid_brk]'s lower bound for the
    initial break). *)
Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = AddrP.img_hi.
Proof. vm_compute. reflexivity. Qed.

(** Permission flags of the four segments, computed once. *)
(* unused in this slice, removed at assembly: p_seg_flags *)

(** [find_segment] on this image, by address window (size-1       ). *)
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (AddrP.img_lo <=? z) && (z + 1 <=? AddrP.seg1_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_000
    else if (AddrP.seg1_lo <=? z) && (z + 1 <=? AddrP.seg2_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_001
    else if (AddrP.seg2_lo <=? z) && (z + 1 <=? AddrP.seg3_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_002
    else if (AddrP.seg3_lo <=? z) && (z + 1 <=? AddrP.img_hi) then Some Src_zlib_checksum_fuzzer_dsl_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

(** Read-only addresses (for [mem_inv]/[ro_addr]): the r-- and r-x segments. *)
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

(* ================================================================= *)
(** ** Image-range lemmas (names kept for relocation-compatibility) *)
(* ================================================================= *)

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

(** Shared data addresses / entries used by several walk families (names as
    in cjson's RMallocRep; the malloc layer (Plain/PMallocRep) re-uses
    these, it must not re-define them). *)
Definition RPAGE_SIZE : Z := (addr! (AddrP.d___libc + 0x30)).    (* __libc.page_size *)
Definition PREAD_STAGE : Z := AddrP.d_read_stage.   (* [comment removed for export] *)
Definition RAUXV_CELL : Z := (addr! (AddrP.d___libc + 0x8)).    (* __libc.auxv *)
Definition rmmap_entry : Z := AddrP.f_mmap.
Definition rmunmap_entry : Z := AddrP.f_munmap.
Definition rmprotect_entry : Z := AddrP.f_mprotect.

(** DSL-tier objects with NO flush counterpart (located from the code:                 sec 1;                , src/dsl.h, targets/zlib-checksum_fuzzer/dsl.c).
               's statics are ONE 24-byte block + the 4,096-byte extension copy right below it; dsl.c's statics are one 88-byte block right below that. *)
Definition PAEF_BLOCK : Z := AddrP.d_allocinj_armed.    (* +0           (byte), +4            (u32), +8       (u32), +16             (u64); written by                       / _extend         / _deny        , read by _count         *)
Definition PAEF_EXT : Z := AddrP.d_allocinj_ext.      (*        [4096] (                 ): the schedule bits 32.. = config[2..], copied by                 's memcpy *)
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrP.d_dsl_alloc_armed.  (* dsl.c statics block, 88 bytes: +0 armed byte stored by target_alloc_init        , +8 sc_in, +16 sc_out, +24 sc_dict, +32 sc_win, +40 ihdr[48] (SPINE_DESIGN 2.1) *)
Definition paef_arm_entry : Z := AddrP.f_allocinj_alloc_arm.         (*              , 7 insns *)
Definition paef_extend_entry : Z := AddrP.f_allocinj_alloc_extend.      (*                 , 22 insns (calls memcpy        ) *)
Definition paef_deny_entry : Z := AddrP.f_allocinj_alloc_deny.        (*               , 25 insns (        inlined) *)
Definition paef_count_entry : Z := AddrP.f_allocinj_alloc_count.       (*                , 3 insns *)
Definition paef_raw_malloc_entry : Z := AddrP.f_allocinj_alloc_raw_malloc.  (*                      = `j malloc` (the 1-word malloc thunk         -> __libc_malloc_impl        ) *)
Definition paef_malloc_entry : Z := AddrP.f_allocinj_malloc.      (*           , 19 insns: deny tick; denied -> errno := ENOMEM, 0; else tail-call malloc (zlib's zcalloc         calls it) *)
Definition ptarget_alloc_init_entry : Z := AddrP.f_target_alloc_init.   (* dsl.h target_alloc_init, 9 insns:              (bitmap); PDSL_STATICS+0 := 1 *)
Definition ptarget_alloc_count_entry : Z := AddrP.f_target_alloc_count.                             
Definition ptarget_run_entry : Z := AddrP.f_target_run.          (* [comment removed for export] *)
