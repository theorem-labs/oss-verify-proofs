(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). Addresses of this build written as names of its symbol module, Symbols.Plain, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the proof of p_ro_addr now applies the lemma ro_addr_4segs of Lib/Image.v in place
   of a case split on every segment bound. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Image.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Export Src_zlib_checksum_fuzzer_repro.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition psegs : list Segment := Src_zlib_checksum_fuzzer_repro.M.loaded_segments.
Definition p_init_pc : N := Src_zlib_checksum_fuzzer_repro.M.init_pc.
Definition p_phdrs : PhdrInfo := Src_zlib_checksum_fuzzer_repro.M.phdrs.

Definition p_ro_lo   : Z := 0x10000.  Definition p_ro_hi   : Z := 0x13000.
Definition p_text_lo : Z := 0x13000.  Definition p_text_hi : Z := 0x1e000.
Definition p_rw1_lo  : Z := 0x1e000.  Definition p_rw1_hi  : Z := 0x1f000.
Definition p_rw2_lo  : Z := 0x1f000.  Definition p_rw2_hi  : Z := Symbols.Plain.Seg.top.

Definition plain_reserved : list (Z * Z) :=
  [(0x10000, 0x3000); (0x13000, 0xb000); (0x1e000, 0x1000); (0x1f000, 0x32000)].

Lemma reservedZ_plain : reservedZ psegs = plain_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 0x10000, Z_to_bv 64 0x3000); (Z_to_bv 64 0x13000, Z_to_bv 64 0xb000);
   (Z_to_bv 64 0x1e000, Z_to_bv 64 0x1000); (Z_to_bv 64 0x1f000, Z_to_bv 64 0x32000)].
Proof. vm_compute. reflexivity. Qed.

Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = Symbols.Plain.Seg.top.
Proof. vm_compute. reflexivity. Qed.

Lemma p_seg_flags :
  map (fun s => (Z.of_N (seg_base s), Z.of_N (seg_size s), seg_readable s, seg_writable s, seg_executable s)) psegs
  = [(0x10000, 0x3000, true, false, false); (0x13000, 0xb000, true, false, true);
     (0x1e000, 0x1000, true, true, false); (0x1f000, 0x32000, true, true, false)].
Proof. vm_compute. reflexivity. Qed.

Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (0x10000 <=? z) && (z + 1 <=? 0x13000) then Some Src_zlib_checksum_fuzzer_repro_segment_000
    else if (0x13000 <=? z) && (z + 1 <=? 0x1e000) then Some Src_zlib_checksum_fuzzer_repro_segment_001
    else if (0x1e000 <=? z) && (z + 1 <=? 0x1f000) then Some Src_zlib_checksum_fuzzer_repro_segment_002
    else if (0x1f000 <=? z) && (z + 1 <=? Symbols.Plain.Seg.top) then Some Src_zlib_checksum_fuzzer_repro_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((0x10000 <=? bv_unsigned a) && (bv_unsigned a <? 0x1e000))%bool.
Proof.
  intros a. pose proof (bv_unsigned_in_range 64 a) as [R _].
  eapply ro_addr_4segs; [exact (p_find_segment_1 _ R)|..]; first [reflexivity | lia].
Qed.


Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ Symbols.Plain.Seg.top <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, Src_zlib_checksum_fuzzer_repro.M.loaded_segments, Src_zlib_checksum_fuzzer_repro_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_repro_segment_000)) with 0x10000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_repro_segment_000)) with 0x3000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_repro_segment_001)) with 0x13000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_repro_segment_001)) with 0xb000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_repro_segment_002)) with 0x1e000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_repro_segment_002)) with 0x1000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_repro_segment_003)) with 0x1f000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_repro_segment_003)) with 0x32000 by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 0x10000 z); destruct (Z.leb_spec0 (z + n) (0x10000 + 0x3000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x13000 z); destruct (Z.leb_spec0 (z + n) (0x13000 + 0xb000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x1e000 z); destruct (Z.leb_spec0 (z + n) (0x1e000 + 0x1000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x1f000 z); destruct (Z.leb_spec0 (z + n) (0x1f000 + 0x32000)); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.Plain.Seg.top <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ Symbols.Plain.Seg.top <= bv_unsigned x)%Z -> memory_read
    psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.Plain.Seg.top <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.Plain.Seg.top <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.Plain.Seg.top <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

Definition RPAGE_SIZE : Z := Symbols.Plain.s___libc_p30.
Definition PREAD_STAGE : Z := Symbols.Plain.s_read_stage.
Definition RAUXV_CELL : Z := Symbols.Plain.s___libc_p8.
Definition rmmap_entry : Z := Symbols.Plain.s___mmap.
Definition rmunmap_entry : Z := Symbols.Plain.s___munmap.
Definition rmprotect_entry : Z := Symbols.Plain.s___mprotect.
