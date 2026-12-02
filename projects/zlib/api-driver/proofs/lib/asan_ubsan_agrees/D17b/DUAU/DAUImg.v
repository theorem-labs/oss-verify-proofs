(* RELOCATED Tgt_checksum_fuzzer_dsl_asan_ubsan -> Tgt_checksum_fuzzer_dsl_asan_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]

















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrAU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Export Tgt_checksum_fuzzer_dsl_asan_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegs : list Segment := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments.
Definition p_init_pc : N := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc.
Definition p_phdrs : PhdrInfo := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.phdrs.

(** Segment windows (Z literals). *)
(* unused in this slice, removed at assembly: p_ro_lo *) Definition p_ro_hi   : Z := AddrAU.seg1_lo.
(* unused in this slice, removed at assembly: p_text_lo *) Definition p_text_hi : Z := AddrAU.seg2_lo.
(* unused in this slice, removed at assembly: p_rw1_lo *) Definition p_rw1_hi  : Z := AddrAU.seg3_lo.
(* unused in this slice, removed at assembly: p_rw2_lo *) Definition p_rw2_hi  : Z := AddrAU.img_hi.

(** [Run.segments_reserved] of the image, as Z pairs (base, size): the
    address space the kernel already used at execve (what brk/mmap placement
    must avoid). *)
(* unused in this slice, removed at assembly: plain_reserved *)
(* unused in this slice, removed at assembly: reservedZ_plain *)

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 AddrAU.img_lo, Z_to_bv 64 (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo))); (Z_to_bv 64 AddrAU.seg1_lo, Z_to_bv 64 (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)));
   (Z_to_bv 64 AddrAU.seg2_lo, Z_to_bv 64 (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo))); (Z_to_bv 64 AddrAU.seg3_lo, Z_to_bv 64 (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

(** The top of the reservations ([Run.valid_brk]'s lower bound for the
    initial break). *)
Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = AddrAU.img_hi.
Proof. vm_compute. reflexivity. Qed.

(** Permission flags of the four segments, computed once. *)
(* unused in this slice, removed at assembly: p_seg_flags *)

(** [find_segment] on this image, by address window (size-1       ). *)
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (AddrAU.img_lo <=? z) && (z + 1 <=? AddrAU.seg1_lo) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000
    else if (AddrAU.seg1_lo <=? z) && (z + 1 <=? AddrAU.seg2_lo) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001
    else if (AddrAU.seg2_lo <=? z) && (z + 1 <=? AddrAU.seg3_lo) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002
    else if (AddrAU.seg3_lo <=? z) && (z + 1 <=? AddrAU.img_hi) then Some Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

(** Read-only addresses (for [mem_inv]/[ro_addr]): the r-- and r-x segments. *)
Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((AddrAU.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrAU.seg2_lo))%bool.
Proof.
  intros a. unfold ro_addr. rewrite p_find_segment_1 by (pose proof (bv_unsigned_in_range 64 a); lia).
  pose proof (bv_unsigned_in_range 64 a) as R.
  destruct (Z.leb_spec0 AddrAU.img_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrAU.seg1_lo);
  destruct (Z.leb_spec0 AddrAU.seg1_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrAU.seg2_lo);
  destruct (Z.leb_spec0 AddrAU.seg2_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrAU.seg3_lo);
  destruct (Z.leb_spec0 AddrAU.seg3_lo (bv_unsigned a)); destruct (Z.leb_spec0 (bv_unsigned a + 1) AddrAU.img_hi);
  destruct (Z.ltb_spec0 (bv_unsigned a) AddrAU.seg2_lo); cbn; try reflexivity; lia.
Qed.

(* ================================================================= *)
(** ** Image-range lemmas (names kept for relocation-compatibility) *)
(* ================================================================= *)

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrAU.img_lo \/ AddrAU.img_hi <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments, Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000)) with AddrAU.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000)) with (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001)) with AddrAU.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001)) with (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002)) with AddrAU.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002)) with (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003)) with AddrAU.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003)) with (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrAU.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.img_lo + (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAU.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg1_lo + (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAU.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg2_lo + (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAU.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrAU.seg3_lo + (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAU.img_lo \/ AddrAU.img_hi <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

(** Shared data addresses / entries used by several walk families (names as
    in cjson's RMallocRep; the malloc layer (Plain/PMallocRep) re-uses
    these, it must not re-define them). *)
Definition RPAGE_SIZE : Z := (addr! (AddrAU.d___libc + 0x30)).    (* __libc.page_size *)
Definition PREAD_STAGE : Z := AddrAU.d_read_stage.   (* [comment removed for export] *)
Definition RAUXV_CELL : Z := (addr! (AddrAU.d___libc + 0x8)).    (* __libc.auxv *)
Definition rmmap_entry : Z := AddrAU.f_mmap.
Definition rmunmap_entry : Z := AddrAU.f_munmap.
Definition rmprotect_entry : Z := AddrAU.f_mprotect.

(** DSL-tier objects with NO flush counterpart (located from the code; = the P objects + 0x2340, law dpu: .data/.bss section-rigid;                 sec 1). *)
Definition PAEF_BLOCK : Z := AddrAU.d_tramp_armed.    (* +0           (byte), +4            (u32), +8       (u32), +16             (u64);                       / _extend         / _deny         / _count         *)
Definition PAEF_EXT : Z := AddrAU.d_tramp_ext.                         
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrAU.d_dsl_alloc_armed.  (* dsl.c statics block, 88 bytes (su m0002: +0 dsl_alloc_armed byte (target_alloc_init        ), +4 fa_ready byte, +8 sc_in, +16 sc_out, +24 sc_dict, +32 sc_win, +40 ihdr[48]) *)
Definition paef_arm_entry : Z := AddrAU.f_tramp_alloc_arm.
Definition paef_extend_entry : Z := AddrAU.f_tramp_alloc_extend.      (* calls memcpy         *)
Definition paef_deny_entry : Z := AddrAU.f_tramp_alloc_deny.
Definition paef_count_entry : Z := AddrAU.f_tramp_alloc_count.
Definition paef_raw_malloc_entry : Z := AddrAU.f_tramp_alloc_raw_malloc.  (* = `j malloc` (thunk         -> __libc_malloc_impl        ) *)
Definition paef_malloc_entry : Z := AddrAU.f_tramp_malloc.      (*            (zcalloc         calls it) *)
Definition ptarget_alloc_init_entry : Z := AddrAU.f_target_alloc_init.
Definition ptarget_alloc_count_entry : Z := AddrAU.f_target_alloc_count.
Definition ptarget_run_entry : Z := AddrAU.f_target_run.          (* the DSL VM; dsl_step out of line at         (su) *)

(** The UT-level names of the asan image (fit/F1u2 PlainU0/UImg.v re-exported these from PlainU0/PImg; here they are aliases in the same file so that
    Spec-level files mentioning both images can say [DU.DUImg.usegs] while every relocated DU/*.v file says [psegs]; [usegs] unfolds to [psegs]). *)
Definition usegs : list Segment := psegs.
Definition u_init_pc : N := p_init_pc.
Definition u_phdrs : PhdrInfo := p_phdrs.
Definition UREAD_STAGE : Z := PREAD_STAGE.
Lemma segments_reserved_asan :
  segments_reserved usegs =
  [(Z_to_bv 64 AddrAU.img_lo, Z_to_bv 64 (addr! (AddrAU.seg0_hi - AddrAU.seg0_lo))); (Z_to_bv 64 AddrAU.seg1_lo, Z_to_bv 64 (addr! (AddrAU.seg1_hi - AddrAU.seg1_lo))); (Z_to_bv 64 AddrAU.seg2_lo, Z_to_bv 64 (addr! (AddrAU.seg2_hi - AddrAU.seg2_lo))); (Z_to_bv 64 AddrAU.seg3_lo, Z_to_bv 64 (addr! (AddrAU.seg3_hi - AddrAU.seg3_lo)))].
Proof. exact segments_reserved_plain. Qed.
Lemma reserved_top_asan : reserved_top (segments_reserved usegs) = AddrAU.img_hi.
Proof. exact reserved_top_plain. Qed.
