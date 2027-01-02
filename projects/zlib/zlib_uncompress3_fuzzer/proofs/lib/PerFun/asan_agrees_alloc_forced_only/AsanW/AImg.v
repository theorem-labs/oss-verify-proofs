(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: its redefinition of zify_pre_extra made Local; 3 Local redefinitions
   of tactics from Stdlib's Zify and PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the proof of a_ro_addr now applies the lemma ro_addr_4segs of Lib/Image.v in place
   of a case split on every segment bound. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v, SHA-256
   03aa26fadf5ba9c8d69f1228f0959d51105937216954078b5d3b003c19c5d3d9; addresses, sizes and names are this target's; the
   end of the image is a variable or a field, not a number; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v, SHA-256
   e9ce35ddcb1cbf25f9d0c03ba41c9b69872fbf4bc44612fa821cd1afefe300fe; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More RegsEquivAnd2More.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require Export Tgt_zlib_uncompress3_fuzzer_asan.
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
Definition asegs : list Segment := Tgt_zlib_uncompress3_fuzzer_asan.M.loaded_segments.
Definition a_init_pc : N := Tgt_zlib_uncompress3_fuzzer_asan.M.init_pc.
Definition a_phdrs : PhdrInfo := Tgt_zlib_uncompress3_fuzzer_asan.M.phdrs.

Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment asegs z 1 =
    if (0x10000 <=? z) && (z + 1 <=? 0x3b000) then Some Tgt_zlib_uncompress3_fuzzer_asan_segment_000
    else if (0x3b000 <=? z) && (z + 1 <=? 0xcc000) then Some Tgt_zlib_uncompress3_fuzzer_asan_segment_001
    else if (0xcc000 <=? z) && (z + 1 <=? 0xd1000) then Some Tgt_zlib_uncompress3_fuzzer_asan_segment_002
    else if (0xd1000 <=? z) && (z + 1 <=? 0x67e000) then Some Tgt_zlib_uncompress3_fuzzer_asan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma a_ro_addr : forall a : word,
  ro_addr asegs a = ((0x10000 <=? bv_unsigned a) && (bv_unsigned a <? 0xcc000))%bool.
Proof.
  intros a. pose proof (bv_unsigned_in_range 64 a) as [R _].
  eapply ro_addr_4segs; [exact (a_find_segment_1 _ R)|..]; first [reflexivity | lia].
Qed.


Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ 0x67e000 <= z) ->
  find_segment asegs z n = None.
Proof.
  intros z n Hn Hz. unfold asegs, Tgt_zlib_uncompress3_fuzzer_asan.M.loaded_segments, Tgt_zlib_uncompress3_fuzzer_asan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_000)) with 0x10000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_asan_segment_000)) with 0x2b000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_001)) with 0x3b000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_asan_segment_001)) with 0x91000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_002)) with 0xcc000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_asan_segment_002)) with 0x5000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_003)) with 0xd1000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_zlib_uncompress3_fuzzer_asan_segment_003)) with 0x5ad000 by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 0x10000 z); destruct (Z.leb_spec0 (z + n) (0x10000 + 0x2b000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x3b000 z); destruct (Z.leb_spec0 (z + n) (0x3b000 + 0x91000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0xcc000 z); destruct (Z.leb_spec0 (z + n) (0xcc000 + 0x5000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0xd1000 z); destruct (Z.leb_spec0 (z + n) (0xd1000 + 0x5ad000)); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67e000 <= bv_unsigned x)%Z -> ro_addr asegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ 0x67e000 <= bv_unsigned x)%Z -> memory_read asegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67e000 <= bv_unsigned x)%Z -> wview asegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67e000 <= bv_unsigned x)%Z -> seg_rom asegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x67e000 <= bv_unsigned x)%Z -> mrd asegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
Notation rng_aimg RNG := (rng RNG 0x10000 0x66e000).

(** This build's image end, for the shared definitions and lemmas that name it. *)
#[export] Instance a_top : ImgTop.imgTopT := ImgTop.mk_top 0x67e000 eq_refl.
