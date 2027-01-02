(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: prun named by its module Malloc, which holds it now; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 19 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 50 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Plain, with offsets. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 31 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_mm_syscalls.v (lines 1-371), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 11 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas; its Require lines now
   load Link/W_Plain_0a.v (module W_Plain_0a.RF_get_meta) in the place of the file that held that text before; the
   addresses that have Symbols names are written as those names, except the ends of ranges. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 8 section lemmas; it imports
   asan_agrees_alloc_forced_only/Common/MM_syscalls.v itself, no longer through a forwarding file that is deleted; its
   Require lines now load Link/W_Plain_0a.v (module W_Plain_0a.RF_get_meta) in the place of the file that held that text
   before; the addresses that have Symbols names are written as those names, except the ends of ranges. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 2 comments are removed in the modules RF_free_C (1), RF_free (1); a new comment says what the
   modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_C.v,
   sha256 2c106ae55c383545a91993806ea3ba37cf451117bba1b53f56fb33a308b98202;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free.v,
   sha256 91c7bdd63c7797d6d2cd4ebf87a72f63b761e674c32a4d59609a108d3439e57e. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 11 section lemmas. This change also
   deletes two section hypotheses that no proof uses; a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Malloc/F_malloc_join.v). *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_malloc_small.v,
   sha256 8f676f1257f62d40f9e7d421d79192fbf4c64131239492873ecb49e37439ddb3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_malloc_core.v,
   sha256 d496435040208f7b4145ee6b2eaba7596af209c20d94d555c86dacc80dab3355. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 34 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_A.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_C.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_D.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_E.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_F.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_G.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_H.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_enf.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module; a
   Require of a text that is now in another link file names that link file; the tactics no other file uses removed; the
   walked functions' lemmas are proved from the walk lemmas of zshared/P9.v, zshared/P9b.v and zshared/P9c.v (by `exact`
   over this build's code facts), numbers are written as their Symbols names, and the ground facts and record
   projections that two or more modules use are stated once in module P9_facts_P9b; removed, as no kept text uses them:
   ram_fp_ctx, ram_fp_region, ram_fp_meta, ram_fp_area, ram_tail and ram_b0 (module RF_am_A), ram_carve2 (RF_am_C),
   rmemcpy_callZ3, ru64s_read, rrw_cells_app_split and rrw_cells_app_join (RF_am_E), and ram_brk_dead (RF_am_H). *)
(* Modified by Theorem Labs, 2026-12: 28 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   9 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_malloc_enframe.v, SHA-256
   52056b4a1063609b8cd8292725e4222f77b6eaa38f6591e6241ebc67ff397210 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v, SHA-256
   e623f895c9de1aa013417cacc16044b771e8b2172ac5d030b16ce97ba8009226 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/MallocKit_A2.v, SHA-256
   5b7bcc02ae48315b7ba08d3016667f3885e76dfbc262387116a6a4babfb799ae and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_mm_syscalls.v, SHA-256
   fb8aa81dd1c4c533cb9318791b6fddf28fc51ba38ed4c141d80332998191f80c and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainFree.v, SHA-256
   994a0cb60c33e2adcdd1416a9ca7dc8696fb1cad58f8a6a00923c765d2a3db1b and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/HeapMalloc_MallocSmallAndMallocCore.v,
   SHA-256 fc437af5e0f4930305c239519eb7e8a4df93df352a352496958fc691fccd5d99 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A2.v, SHA-256
   492cc76c2d0d36484ffd56f7f801bf25a05e3561eafc21e36af14006fd8f02f0 and
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P9b.v, SHA-256
   bce11a8fbb8ef71fb702eaa40720b008cb03bb499f7a8f70aa8cf4dde8db493d; 8 files joined in one, each a module with its old
   name; items without data of asan_agrees_alloc_forced_only/Malloc/F_malloc_enframe.v; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/RMallocRep.v; items without data of
   asan_agrees_alloc_forced_only/Malloc/MallocKit_A2.v; items without data of
   asan_agrees_alloc_forced_only/OrigUbsan/RF_mm_syscalls.v; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/PlainFree.v; items without data of
   asan_agrees_alloc_forced_only/Malloc/HeapMalloc_MallocSmallAndMallocCore.v; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/RMallocKit_A2.v; items without data of Link/W_OrigPlain_P9b.v. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/RMallocKit_A2_generalAnd7More.v, SHA-256
   fa91aef9f0024d465c09eee743b1605f0840aedeae25d3d477627410e644cb68 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P12tM_general.v, SHA-256
   0399c1b7cffc3d75ca8dfebc70415cc79feba38c3b0159ba0d2c995300dc4cb8; 9 modules of those files joined in this one; one
   lemma that nothing uses left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P12tM_generalAnd8More.v, SHA-256
   af15b43db3b435da19bde6d95fb725657d85df308bcf9e98ce318a90b8a00b0a; with the module paths of this target. *)
(* 9 modules, each named after the file that it was; other files name them P12tM_generalAnd8More.<module>:
   F_malloc_enframe_general, RMallocRep_general, MallocKit_A2_general, P12tM_general, RF_mm_syscalls_general,
   PlainFree_general, HeapMalloc_MallocSmallAndMallocCore_general, RMallocKit_A2_general, W_OrigPlain_P9b_general. *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout LinuxProcessSem.Specs LinuxProcessSem.Fs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More
  KStepAnd2More Prelim StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw Startup_kit Stdio_pureAndMM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit
  Cells RunConst Decode MemAnd3More RegsEquivAnd2More MachineStepsAndNumberGoals MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require MallocRep
  MallocTree Malloc_ifaceAnd2More ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.

Module F_malloc_enframe_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   MallocFacts_BpresAnd13More.F_malloc_enframe (F_malloc_enframe). *)

Module F_malloc_enframe.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MallocAnd3More.Malloc
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition zseq (a n : Z) : list Z := map Z.of_nat (seq (Z.to_nat a) (Z.to_nat n)).
Lemma forallb_zseq (f : Z -> bool) a n x : forallb f (zseq a n) = true -> 0 <= a -> a <= x < a + n -> f x = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros H Ha Hx. unfold zseq in H. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat x). split; [lia|]. apply in_seq. lia.
Qed.
Lemma get_meta_rec_upd_same st g f : get_meta_rec (upd_meta g f st) g = f (get_meta_rec st g).
Proof using . ltac2:(PinC.pin_clear []). unfold get_meta_rec at 1. unfold upd_meta, put_meta. cbn. rewrite
  lookup_insert_eq. reflexivity. Qed.
End F_malloc_enframe.
End F_malloc_enframe_general.

Module RMallocRep_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigPlain.RMallocRepAnd2More.RMallocRep (RMallocRep).
   *)

Module RMallocRep.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells MallocRep MallocAnd3More.Malloc RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Definition s_statics (st : mstate) : Z * Z * list (Z * Z) := (s_atop st, s_secret st, s_reserved st).
Section MREP.
Context {rc : runConstT}.
Variable st : mstate.
Definition rsecw : word := wz (SECRET * c_init_done (ctx st)).
Definition rctx_head_cells : list cell :=
  let c := ctx st in
  [C8 rsecw; C4 (wz (c_init_done c)); C4 (wz (c_mmap_counter c));
   C8 (pw st (c_free_meta_head c)); C8 (pw st (c_avail_meta c));
   C8 (wz (c_avail_meta_count c)); C8 (wz (c_avail_meta_area_count c)); C8 (wz (c_meta_alloc_shift c));
   C8 (pw st (c_meta_area_head c)); C8 (pw st (c_meta_area_tail c)); C8 (pw st (c_avail_meta_areas c))].
End MREP.
End RMallocRep.
End RMallocRep_general.

Module MallocKit_A2_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   MallocFacts_BpresAnd13More.MallocKit_A2 (MallocKit_A2). *)

Module MallocKit_A2.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Lib.Decode ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem MallocTree MallocAnd3More.Malloc STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition agree_on (m m' : mem) (A n : Z) : Prop :=
  forall a, A <= a < A + n -> m' (wa a) = m (wa a).
Lemma agree_on_sub m m' A n A' n' : agree_on m m' A n -> A <= A' -> A' + n' <= A + n -> agree_on m m' A' n'.
Proof using . ltac2:(PinC.pin_clear [@AG]). intros AG H1 H2 a Ha. apply AG. lia. Qed.
Lemma mmap_len_round_up l : mmap_len l = round_up_pg l.
Proof using . unfold mmap_len. symmetry. apply KStepAnd2More.KStep.round_up_pg_eq. Qed.
Lemma ptrs_in_upd_ctx_scalar P st f :
  (forall c, c_free_meta_head (f c) = c_free_meta_head c) -> (forall c, c_avail_meta (f c) = c_avail_meta c) ->
  (forall c, c_meta_area_head (f c) = c_meta_area_head c) -> (forall c, c_meta_area_tail (f c) = c_meta_area_tail c) ->
  (forall c, c_avail_meta_areas (f c) = c_avail_meta_areas c) -> (forall c, c_active (f c) = c_active c) ->
  (forall c, c_brk (f c) = c_brk c) ->
  ptrs_in P st -> ptrs_in P (upd_ctx f st).
Proof using . ltac2:(PinC.pin_clear []).
  intros E1 E2 E3 E4 E5 E6 E7 (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ptrs_in, ctx, active in *. cbn [s_ctx upd_ctx s_metas s_areas s_groups] in *.
  rewrite E1, E2, E3, E4, E5, E6, E7.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H6|]. split; [exact H7|]. split; [|split; [exact H9| exact H10]].
  intros g. exact (H8 g).
Qed.
Lemma ptrs_in_put_meta P st g mr :
  optr_in P (m_prev mr) -> optr_in P (m_next mr) -> optr_in P (m_mem mr) ->
  ptrs_in P st -> ptrs_in P (put_meta g mr st).
Proof using . ltac2:(PinC.pin_clear []).
  intros Q1 Q2 Q3 (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ptrs_in, ctx, active in *. cbn [s_ctx put_meta set_metas s_metas s_areas s_groups] in *.
  split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
  split; [|auto]. intros g'. unfold get_meta_rec. cbn [s_metas put_meta set_metas].
  destruct (decide (g' = g)) as [->|NE].
  - rewrite lookup_insert_eq. cbn. auto.
  - rewrite lookup_insert_ne by congruence. apply H8.
Qed.
Section NEWREGION.
Variables (st : mstate) (x len : Z) (k : rkind).
Let rid := s_next_rid st.
Let r0 := mkRegion k x len.
Let st' := fst (new_region k x len st).
Lemma nr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof using st x len k. ltac2:(PinC.pin_clear [@st; @x; @len; @k]). reflexivity. Qed.
Lemma nr_lookup_new : (s_regions st') !! rid = Some r0.
Proof using st x len k. rewrite nr_regions. apply lookup_insert_eq. Qed.
Lemma nr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof using st x len k. intros. rewrite nr_regions. rewrite lookup_insert_ne
  by congruence. reflexivity. Qed.
Lemma nr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof using st x len k. intros. unfold conc, get_region. rewrite
  nr_lookup_old by assumption. reflexivity. Qed.
End NEWREGION.
End MallocKit_A2.
End MallocKit_A2_general.

Module P12tM_general.
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from P12tM (P12tM, P12tM_2). *)

Module P12tM.
Local Set Keyed Unification.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    RegsEquivAnd2More.Frame Prelim
  ProgDeps Malloc_ifaceAnd2More.MallocBlocks Stdlib.Lists.List.ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma land3_range : forall c, 0 <= c -> 0 <= Z.land c 3 <= 3.
Proof.
  intros c Hc. split; [apply Z.land_nonneg; lia|].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (Z.ones 2) with 3.
  pose proof (Z.mod_pos_bound c 4 ltac:(lia)). change (2^2) with 4. lia.
Qed.
Lemma tg_disj : forall W A n lo hi, Forall (fun iv => hi <= fst iv \/ snd iv <= lo) W -> lo <= A -> A + n <= hi ->
  0 <= n -> disjoint_from W A n.
Proof.
  induction W as [|[a b] W IH]; intros A n lo hi H HL HH HN; cbn; [exact I|].
  inversion H as [|iv W' Hiv HW]; subst. cbn [fst snd] in Hiv. split; [lia| eapply IH; eauto].
Qed.
Section RUN.
Variables (LB : list block) (A cap L : Z) (content : list Z).
Definition tg_plen : Z := zlength content - 6 - L.
Definition tg_LBT (own : option (bptr * Z)) : list block :=
    match own with None => LB | Some (q, D) => (q, D, tg_plen) :: LB end.
End RUN.
End P12tM.

Module P12tM_2.
Local Set Keyed Unification.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu Cells
  MachineStepsAndNumberGoals.Step StdioAnd5More.Stdio Plain.RunDraw Stdlib.Lists.List.ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma mp_str_range : forall s, Forall (fun c => 0 <= c < 256) (str s).
Proof.
  intros s. unfold str. induction (list_ascii_of_string s) as [|a l IH]; cbn; constructor; [| exact IH].
  pose proof (Ascii.N_ascii_bounded a). lia.
Qed.
Lemma testbit15 : forall c0 c1, 0 <= c0 < 256 -> 0 <= c1 < 256 -> Z.testbit (c0 + c1 * 256) 15 = (128 <=? c1).
Proof.
  intros c0 c1 H0 H1. rewrite Z.testbit_eqb by lia. change (2 ^ 15) with 32768.
  replace ((c0 + c1 * 256) / 32768) with (c1 / 128) by (Z.div_mod_to_equations; nia).
  destruct (Z.leb_spec 128 c1).
  - replace (c1 / 128) with 1 by (Z.div_mod_to_equations; nia). reflexivity.
  - replace (c1 / 128) with 0 by (Z.div_mod_to_equations; nia). reflexivity.
Qed.
Section Cb.
Variable segs : list Segment.
Lemma mp_cb_join : forall m A n1 n2 (b1 b2 : list byte),
    rw_cells segs m A [CB n1 b1] -> rw_cells segs m (A + Z.of_nat n1) [CB n2 b2] ->
    rw_cells segs m A [CB (n1 + n2)%nat (b1 ++ b2)].
  Proof.
    intros m A n1 n2 b1 b2 H1 H2.
    assert (H : rw_cells segs m A ([CB n1 b1] ++ [CB n2 b2])).
    { apply (proj2 (Startup_kit.rw_cells_app _ _ _ _ _)). split; [exact H1|]. cbn [cells_size csize Nat.add].
      rewrite Nat.add_0_r. exact H2. }
    destruct H as [[Hwf HB] HW]. cbn in Hwf. destruct Hwf as (L1 & L2 & _).
    split; [split|].
    - cbn. rewrite length_app. split; [lia| exact I].
    - cbn [cells_bytes cbytes app] in HB |- *. rewrite !app_nil_r in HB |- *. exact HB.
    - replace (Z.of_nat (cells_size [CB (n1 + n2)%nat (b1 ++ b2)]))
        with (Z.of_nat (cells_size ([CB n1 b1] ++ [CB n2 b2]))) by (cbn; lia).
      exact HW.
  Qed.
End Cb.
End P12tM_2.
End P12tM_general.

Module RF_mm_syscalls_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigUbsan.StartupAndRF_mm_syscalls.RF_mm_syscalls (RF_mm_syscalls). *)

Module RF_mm_syscalls.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineSteps_MStateAndPropExec.MState ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning Stdio_pureAndMM_syscalls.MM_syscalls Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma rmprotect_args : forall A L, (A mod 4096 = 0)%Z -> (L mod 4096 = 0)%Z -> (0 <= A)%Z -> (0 <= L)%Z -> (A + L + 4096
  <= 2^64)%Z ->
  Z_to_bv 64 (Z.land 18446744073709547520 (bv_unsigned (Z_to_bv 64 A))) = Z_to_bv 64 A
  /\ Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (Z_to_bv 64 (A + L + 4095))) 18446744073709547520))
                 - bv_unsigned (Z_to_bv 64 (Z.land 18446744073709547520 (bv_unsigned (Z_to_bv 64 A))))) = Z_to_bv 64 L.
Proof using . ltac2:(PinC.pin_clear []).
  intros A L HA HL A0 L0 B. rewrite (Z.land_comm 18446744073709547520).
  rewrite (unsigned_lit A), (unsigned_lit (A + L + 4095)) by lia. rewrite !land_m4096 by lia.
  assert (E1 : (A - A mod 4096 = A)%Z) by lia.
  assert (E2 : ((A + L + 4095) - (A + L + 4095) mod 4096 = A + L)%Z) by (Z.div_mod_to_equations; lia).
  rewrite E1, E2. rewrite !unsigned_lit by lia. split; [reflexivity|]. f_equal. lia.
Qed.
Lemma land_ones64 y : (0 <= y < 2^64)%Z -> Z.land y 18446744073709551615 = y.
Proof using . ltac2:(PinC.pin_clear []). intros. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by
  lia. apply Z.mod_small. lia. Qed.
End RF_mm_syscalls.
End RF_mm_syscalls_general.

Module PlainFree_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from OrigPlain.PlainFree (RF_free). *)

Module RF_free.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma shiftr5_range v : 0 <= v < 256 -> 0 <= Z.shiftr v 5 < 8.
Proof using . ltac2:(PinC.pin_clear []). intros Hv. rewrite Z.shiftr_div_pow2 by lia. change (2^5) with 32.
  Z.div_mod_to_equations. lia. Qed.
End RF_free.
End PlainFree_general.

Module HeapMalloc_MallocSmallAndMallocCore_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   HeapMalloc_MallocSmallAndMallocCore (F_malloc_small). *)

Module F_malloc_small.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma land_1_even x : (Z.land x 1 = 0) <-> Z.even x = true.
Proof using . ltac2:(PinC.pin_clear [@R]).
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2^1) with 2.
  rewrite Z.even_spec. split.
  - intros H. exists (x / 2). lia.
  - intros [k ->]. rewrite Z.mul_comm, Z_mod_mult. reflexivity.
Qed.
End F_malloc_small.
End HeapMalloc_MallocSmallAndMallocCore_general.

Module RMallocKit_A2_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigPlain.RMallocKit_A2And2More.RMallocKit_A2 (RMallocKit_A2). *)

Module RMallocKit_A2.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem MallocTree MallocAnd3More.Malloc RunConst Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import MallocRep.
Section PEXT.
Variables (st st' : mstate) (P : N -> Prop).
Hypothesis HP : ptrs_in P st.
Hypothesis Hconc : forall q, P (fst q) -> conc st' q = conc st q.
Hypothesis Hmetas : s_metas st' = s_metas st.
Lemma rpw_extP p : optr_in P p -> pw st' p = pw st p.
Proof using st st' P Hconc. ltac2:(PinC.pin_clear [@st; @st'; @P; @Hconc]). destruct p as [q|]; cbn; intros H; unfold
  pw, oconc; [rewrite Hconc by exact H|]; reflexivity. Qed.
Lemma rget_meta_rec_extP g : get_meta_rec st' g = get_meta_rec st g.
Proof using st st' Hmetas. ltac2:(PinC.pin_clear [@st; @st'; @Hmetas]). unfold get_meta_rec. rewrite Hmetas.
  reflexivity. Qed.
Lemma rmeta_cells_extP g : meta_cells st' (get_meta_rec st g) = meta_cells st (get_meta_rec st g).
Proof using st st' P HP Hconc. ltac2:(PinC.pin_clear [@st; @st'; @P; @HP; @Hconc]).
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & _). destruct (H8 g) as (X1 & X2 & X3).
  unfold meta_cells. rewrite !rpw_extP by assumption. reflexivity.
Qed.
End PEXT.
Section NEWREGION.
Context {rc : runConstT}.
Variables (st : mstate) (m m' : mem) (x len : Z) (k : rkind).
Let rid := s_next_rid st.
Let L := round_up_pg len.
Let r0 := mkRegion k x len.
Let st' := fst (new_region k x len st).
Hypothesis RF : ranges_free (live_ranges st) x L = true.
Hypothesis ZF : k = RKGroup -> forall a, x <= a < x + L -> m' (wa a) = Some (b8 0).
Lemma rnr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof using st x len k. ltac2:(PinC.pin_clear [@st; @x; @len; @k]). reflexivity. Qed.
Lemma rnr_lookup_new : (s_regions st') !! rid = Some r0.
Proof using st x len k. ltac2:(PinC.pin_clear [@st; @x; @len; @k]). rewrite rnr_regions. apply lookup_insert_eq. Qed.
Lemma rnr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof using st x len k. ltac2:(PinC.pin_clear [@st; @x; @len; @k]). intros. rewrite rnr_regions. rewrite
  lookup_insert_ne by congruence. reflexivity. Qed.
Lemma rnr_lookup_inv q r : (s_regions st') !! q = Some r -> (q = rid /\ r = r0) \/ (q <> rid /\ (s_regions st) !! q =
  Some r).
Proof using st x len k. ltac2:(PinC.pin_clear [@st; @x; @len; @k; @rid]).
  intros H. destruct (N.eq_dec q rid) as [->|NE].
  - left. rewrite rnr_lookup_new in H. inversion H. auto.
  - right. rewrite rnr_lookup_old in H by exact NE. auto.
Qed.
Lemma rnr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof using st x len k. ltac2:(PinC.pin_clear [@st; @x; @len; @k]). intros. unfold conc, get_region. rewrite
  rnr_lookup_old by assumption. reflexivity. Qed.
Lemma rnr_lr_lo_new : x <= lr_lo r0.
Proof using rc st m' x len k ZF. ltac2:(PinC.pin_clear [@rc; @st; @m'; @x; @len; @k; @ZF; @r0]). unfold lr_lo, r0. cbn.
  destruct k; lia. Qed.
Lemma rnr_old_disjoint q r : (s_regions st) !! q = Some r ->
  x + L <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= x.
Proof using rc st x len RF. ltac2:(PinC.pin_clear [@rc; @st; @x; @len; @RF; @Hr; @r]).
  intros Hr. pose proof (In_live_ranges st q r Hr) as HI.
  unfold region_live_range in HI. unfold lr_lo. unfold PGSZ in HI.
  destruct (r_kind r); (pose proof (ranges_free_In _ _ _ _ _ RF HI); lia).
Qed.
End NEWREGION.
Section DROPREGION.
Variables (st : mstate) (rid : N).
Let st' := drop_region rid st.
Lemma rdr_regions : s_regions st' = delete rid (s_regions st).
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid]). reflexivity. Qed.
Lemma rdr_lookup_inv q rq : (s_regions st') !! q = Some rq -> q <> rid /\ (s_regions st) !! q = Some rq.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid]).
  intros H. rewrite rdr_regions in H. destruct (N.eq_dec q rid) as [->|NE].
  - rewrite lookup_delete_eq in H. discriminate.
  - rewrite lookup_delete_ne in H by congruence. auto.
Qed.
Lemma rdr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid]). intros. rewrite rdr_regions. rewrite lookup_delete_ne by
  congruence. reflexivity. Qed.
Lemma rdr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid]). intros. unfold conc, get_region. rewrite rdr_lookup_old by
  assumption. reflexivity. Qed.
Lemma rticks_ok_drop_region : ticks_ok st -> ticks_ok st'.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid; @st']).
  intros [T1 T2]. split.
  - intros q sh u hl ch Hq Hu Hin. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T1 q sh u hl ch Hq Hu Hin).
  - intros q sh pg t Hq Hp. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T2 q sh pg t Hq Hp).
Qed.
End DROPREGION.
End RMallocKit_A2.
End RMallocKit_A2_general.

Module W_OrigPlain_P9b_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from W_OrigPlain_P9b (RF_malloc_entry).
   *)

Module RF_malloc_entry.
Local Set Keyed Unification.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning
  F_malloc_enframe_general.F_malloc_enframe Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition rclz_v4 (x : Z) : Z :=
  let v1 := Z.lor (Z.shiftr x 2) x in
  let v2 := Z.lor v1 (Z.shiftr x 1) in
  let w2 := Z.lor (Z.shiftr v2 2) (Z.shiftr x 1) in
  let w3 := Z.lor (Z.shiftr w2 4) w2 in
  Z.lor (Z.shiftr w3 8) w3.
Definition rclz_pow (x : Z) : Z := Z.land (rclz_v4 x + 1) (Z.lxor (rclz_v4 x) 18446744073709551615).
Definition rclz_fn (x : Z) : bool := (rclz_pow x =? 2 ^ Z.log2 x) && (rclz_v4 x <? 2 ^ 13).
Lemma rclz_check_true : forallb rclz_fn (zseq 11 8181) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma rclz_pow_eq x : 11 <= x < 8192 -> rclz_pow x = 2 ^ Z.log2 x /\ 0 <= rclz_v4 x < 2 ^ 13.
Proof using . ltac2:(PinC.pin_clear []).
  intros Hx. pose proof (forallb_zseq rclz_fn 11 8181 x rclz_check_true ltac:(lia) ltac:(lia)) as X. unfold rclz_fn in
    X.
  apply andb_prop in X. destruct X as [X1 X2].
  apply Z.eqb_eq in X1. apply Z.ltb_lt in X2. split; [exact X1| split; [|exact X2]].
  unfold rclz_v4. repeat first [apply Z.lor_nonneg; split | apply Z.shiftr_nonneg]; lia.
Qed.
End RF_malloc_entry.
End W_OrigPlain_P9b_general.
