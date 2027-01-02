(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); a duplicate definition deleted (one copy is kept in
   asan_ubsan_agrees_alloc_forced_only/CkB/CkBImg.v); it now imports asan_ubsan_agrees_alloc_forced_only/CkB/CkBImg.v
   (for asan_reserved), which holds the kept copy. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of zify_pre_extra made Local; 3 Local redefinitions
   of tactics from Stdlib's Zify and PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the proof of a_ro_addr now applies the lemma ro_addr_4segs of
   asan_agrees_alloc_forced_only/Lib/Image.v in place of a case split on every segment bound. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/BImg.v, SHA-256
   5e3201cba087504f46afad1755a1a2e8c96467e9da9a7cd3423d9b8de8c8d25f; addresses, sizes and names are this target's; the
   end of the image is a variable or a field, not a number; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/BImg.v, SHA-256
   8e9969be3b85723dc72ee82283207029fba3455dbadcd1f622f8fea9118358ca; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.CkB Require Import
  CkBImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More RegsEquivAnd2More.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require Export Tgt_zlib_uncompress3_fuzzer_both.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac zify_pre_extra ::= atop_facts.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition bsegs : list Segment := Tgt_zlib_uncompress3_fuzzer_both.M.loaded_segments.
Definition b_init_pc : N := Tgt_zlib_uncompress3_fuzzer_both.M.init_pc.
Definition b_phdrs : PhdrInfo := Tgt_zlib_uncompress3_fuzzer_both.M.phdrs.

Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment bsegs z 1 =
    if (0x10000 <=? z) && (z + 1 <=? 0x3b000) then Some Tgt_zlib_uncompress3_fuzzer_both_segment_000
    else if (0x3b000 <=? z) && (z + 1 <=? 0xce000) then Some Tgt_zlib_uncompress3_fuzzer_both_segment_001
    else if (0xce000 <=? z) && (z + 1 <=? 0xd3000) then Some Tgt_zlib_uncompress3_fuzzer_both_segment_002
    else if (0xd3000 <=? z) && (z + 1 <=? 0x67f000) then Some Tgt_zlib_uncompress3_fuzzer_both_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma a_ro_addr : forall a : word,
  ro_addr bsegs a = ((0x10000 <=? bv_unsigned a) && (bv_unsigned a <? 0xce000))%bool.
Proof.
  intros a. pose proof (bv_unsigned_in_range 64 a) as [R _].
  eapply ro_addr_4segs; [exact (a_find_segment_1 _ R)|..]; first [reflexivity | lia].
Qed.


Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ 0x67f000 <= z) ->
  find_segment bsegs z n = None.
Proof.
  intros z n Hn Hz. unfold bsegs, Tgt_zlib_uncompress3_fuzzer_both.M.loaded_segments, Tgt_zlib_uncompress3_fuzzer_both_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_both_segment_000)) with 0x10000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_both_segment_000)) with 0x2b000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_both_segment_001)) with 0x3b000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_both_segment_001)) with 0x93000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_both_segment_002)) with 0xce000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_both_segment_002)) with 0x5000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_both_segment_003)) with 0xd3000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_both_segment_003)) with 0x5ac000 by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 0x10000 z); destruct (Z.leb_spec0 (z + n) (0x10000 + 0x2b000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x3b000 z); destruct (Z.leb_spec0 (z + n) (0x3b000 + 0x93000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0xce000 z); destruct (Z.leb_spec0 (z + n) (0xce000 + 0x5000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0xd3000 z); destruct (Z.leb_spec0 (z + n) (0xd3000 + 0x5ac000)); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67f000 <= bv_unsigned x)%Z -> ro_addr bsegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ 0x67f000 <= bv_unsigned x)%Z -> memory_read bsegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67f000 <= bv_unsigned x)%Z -> wview bsegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67f000 <= bv_unsigned x)%Z -> seg_rom bsegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67f000 <= bv_unsigned x)%Z -> mrd bsegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
Notation rng_aimg RNG := (rng RNG 0x10000 0x66f000).

(** This build's image end, for the shared definitions and lemmas that name it. *)
#[export] Instance b_top : ImgTop.imgTopT := ImgTop.mk_top 0x67f000 eq_refl.
