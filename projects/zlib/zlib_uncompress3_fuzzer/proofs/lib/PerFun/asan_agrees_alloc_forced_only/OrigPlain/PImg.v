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
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v, SHA-256
   a35596210a6afd97f05c8a958295e2bb89fc400ee59afb54fc29a5fb08e32300; asan_agrees_alloc_forced_only/Plain/PImg.v for the
   plain program without the zlib patch: its image, the names and addresses of its functions and data; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigPlain/PImg.v, SHA-256
   8c51a3e7c5e0b6e93b80bdd609d07da54e53ab96c39bce5aa690eaca0c3079a7; with the module paths of this target. *)
(* The text of asan_agrees_alloc_forced_only/Plain/PImg.v
   for the plain program without the zlib patch: that program's image, names and addresses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More RegsEquivAnd2More.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World Require Export
  SrcO_zlib_zlib_uncompress3_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition psegs : list Segment := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments.
Definition p_init_pc : N := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc.
Definition p_phdrs : PhdrInfo := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs.

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 0x10000, Z_to_bv 64 0x4000); (Z_to_bv 64 0x14000, Z_to_bv 64 0xd000);
   (Z_to_bv 64 0x21000, Z_to_bv 64 0x1000); (Z_to_bv 64 0x22000, Z_to_bv 64 0x72000)].
Proof. vm_compute. reflexivity. Qed.

Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (0x10000 <=? z) && (z + 1 <=? 0x14000) then Some SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_000
    else if (0x14000 <=? z) && (z + 1 <=? 0x21000) then Some SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_001
    else if (0x21000 <=? z) && (z + 1 <=? 0x22000) then Some SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_002
    else if (0x22000 <=? z) && (z + 1 <=? Symbols.OrigPlain.Seg.top) then Some
      SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((0x10000 <=? bv_unsigned a) && (bv_unsigned a <? 0x21000))%bool.
Proof.
  intros a. pose proof (bv_unsigned_in_range 64 a) as [R _].
  eapply ro_addr_4segs; [exact (p_find_segment_1 _ R)|..]; first [reflexivity | lia].
Qed.


Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ Symbols.OrigPlain.Seg.top <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments,
    SrcO_zlib_zlib_uncompress3_fuzzer_repro_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_000)) with 0x10000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_size SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_000)) with 0x4000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_base SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_001)) with 0x14000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_size SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_001)) with 0xd000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_base SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_002)) with 0x21000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_size SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_002)) with 0x1000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_base SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003)) with 0x22000 by (vm_compute;
    reflexivity).
  replace (Z.of_N (seg_size SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003)) with 0x72000 by (vm_compute;
    reflexivity).
  destruct (Z.leb_spec0 0x10000 z); destruct (Z.leb_spec0 (z + n) (0x10000 + 0x4000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x14000 z); destruct (Z.leb_spec0 (z + n) (0x14000 + 0xd000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x21000 z); destruct (Z.leb_spec0 (z + n) (0x21000 + 0x1000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x22000 z); destruct (Z.leb_spec0 (z + n) (0x22000 + 0x72000)); cbn [andb]; try lia;
    reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.OrigPlain.Seg.top <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ Symbols.OrigPlain.Seg.top <= bv_unsigned x)%Z ->
    memory_read
    psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.OrigPlain.Seg.top <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.OrigPlain.Seg.top <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ Symbols.OrigPlain.Seg.top <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

Definition RPAGE_SIZE : Z := Symbols.OrigPlain.s___libc_p30.
Definition PREAD_STAGE : Z := Symbols.OrigPlain.s_read_stage.
Definition RAUXV_CELL : Z := Symbols.OrigPlain.s___libc_p8.
Definition rmmap_entry : Z := Symbols.OrigPlain.s___mmap.
Definition rmunmap_entry : Z := Symbols.OrigPlain.s___munmap.
Definition rmprotect_entry : Z := Symbols.OrigPlain.s___mprotect.
