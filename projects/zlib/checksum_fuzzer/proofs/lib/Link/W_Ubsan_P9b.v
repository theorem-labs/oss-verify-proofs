(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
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
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_A.v (lines 1-166), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and Lib/ZBridge.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P9b.v, sha256
   6890e4d2da43623c0dd29ebca88686a51f58677c057c1efa804b9206ab8770b0,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays; the names W_Plain_<n> are W_Ubsan_<n>); its
   first comment is new, and the comments that say reloc14 are left out; the lemma ram_fp_not_errno is that of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_am_A.v, sha256
   e0a9b9ae0c1f17804889f465eb42327d258a8b81ade2cbb13e7ad9ac65b5a77f;
   it takes the place of the removed files PlainUT/RF_am_A.v, RF_am_C.v, RF_am_D.v, RF_am_E.v, RF_am_F.v, RF_am_G.v,
   RF_am_H.v, RF_malloc_enf.v and RF_malloc_entry.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(** The UBSan build's alloc_meta (modules RF_am_A and RF_am_C to RF_am_H), enframe (RF_malloc_enf) and the entry of
    malloc (RF_malloc_entry): the walks of zshared/P9.v, zshared/P9b.v and zshared/P9c.v at this build's addresses.
    Link/W_Plain_P9b.v holds the same for the plain build. *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RF_am_K.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require HeapAllocMeta_AmDAndAmE.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RF_ntf_A.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RMallocKit_A3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require F_memcpy.

From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require F_am_H.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require
  HeapMalloc_MallocJoinAndMallocEnf.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_0a.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RMallocKit_B2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require UbsanHeapStateAndMalloc.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require F_malloc_entry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P9b.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P9.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P9c.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= F_malloc_fast.mem_after_store_of_f_malloc_fast.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Module P9_facts_P9b.
Import Stdlib.ZArith.BinInt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9c stdpp.base
  MachineStepsAndNumberGoals.Step
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.RunConst
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  Stdlib.Lists.List.ListNotations OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells
  Corelib.Numbers.BinNums.
Lemma p9l_ZIMG : (0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZORD_alloc_meta : (((RMLOCK + 8 =? RCTX) && (RPAGE_SIZE =? RLIBC + 48) && (0x1e000 <=?
    RCTX) && (RCTX + 928 <=? Symbols.Ubsan.Seg.top) && (0x1e000 <=? RMLOCK) && (RMLOCK + 4 <=?
    Symbols.Ubsan.Seg.top) && (0x1e000 <=? RLIBC + 3) && (RLIBC + 4 <=? Symbols.Ubsan.Seg.top) &&
    (0x1e000 <=? RPAGE_SIZE) && (RPAGE_SIZE + 8 <=? Symbols.Ubsan.Seg.top) &&
    (0x1e000 <=? RGOT_SSP) && (RGOT_SSP + 8 <=? Symbols.Ubsan.Seg.top) && (0x1e000 <=? RSSP_GUARD) && (RSSP_GUARD + 8
      <=? Symbols.Ubsan.Seg.top))%Z)%bool = true.
Proof. vm_compute. reflexivity. Qed.
Lemma p9l_ZORD_malloc : (((RMLOCK + 8 =? RCTX) && (0x1e000 <=? RCTX) && (RCTX + 928 <=?
    Symbols.Ubsan.Seg.top) && (0x1e000 <=? RMLOCK) && (RMLOCK + 4 <=? Symbols.Ubsan.Seg.top) &&
    (0x1e000 <=? RNEED_LOCKS) && (RNEED_LOCKS + 1 <=? Symbols.Ubsan.Seg.top) &&
    (0x1e000 <=? RPAGE_SIZE) && (RPAGE_SIZE + 8 <=? Symbols.Ubsan.Seg.top) &&
    (0x1e000 <=? RGOT_SSP) && (RGOT_SSP + 8 <=? Symbols.Ubsan.Seg.top) && (0x1e000 <=? RSSP_GUARD) && (RSSP_GUARD + 8
      <=? Symbols.Ubsan.Seg.top) && (0x10000 <=? 0x1e000) && (0x1e000 <=? Symbols.Ubsan.Seg.top))%Z)%bool = true.
Proof. vm_compute. reflexivity. Qed.
Lemma p9l_ZRG_g___stack_chk_guard : (0x10000 <= RGOT_SSP /\ RGOT_SSP + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZRG_s___libc : (0x10000 <= RLIBC /\ RLIBC + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZRG_s___malloc_context : (0x10000 <= RCTX /\ RCTX + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZRG_s___malloc_lock : (0x10000 <= RMLOCK /\ RMLOCK + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZRG_s___stack_chk_guard : (0x10000 <= RSSP_GUARD /\ RSSP_GUARD + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_alloc_meta_code_P : (code_ok psegs Symbols.Ubsan.s___malloc_alloc_meta (p9_alloc_meta_items RGOT_SSP RMLOCK
    RLIBC Symbols.Ubsan.s_memcpy rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location
    Symbols.Ubsan.s___stack_chk_fail_local))%Z.
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Lemma p9l_impl_code_P : (code_ok psegs rmalloc_entry (p9_malloc_impl_items Symbols.Ubsan.s____errno_location RMLOCK
    rmmap_entry RNEED_LOCKS rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry
    ralloc_slot_entry renframe_entry))%Z.
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Section P9L. Context {rc : runConstT}.
Lemma p9l_ctxhead : (forall st m, rmrep st m -> rw_cells psegs m RCTX (rctx_head_cells st))%Z.
Proof. intros st m H. destruct H as (_ & (G & _) & _). exact G. Qed.
Lemma p9l_ctxtail : (forall st m, rmrep st m -> rw_cells psegs m (RCTX + 912) (ctx_tail_cells st))%Z.
Proof. intros st m H. destruct H as (_ & (_ & _ & _ & _ & _ & G) & _). exact G. Qed.
Lemma p9l_guard : (forall st m, rmrep st m -> rw_cells psegs m RSSP_GUARD [C8 CAN])%Z.
Proof. intros st m H. destruct H as (_ & _ & (_ & _ & _ & _ & G) & _). exact G. Qed.
Lemma p9l_wf : (forall st m, rmrep st m -> rregions_wf st)%Z.
Proof. intros st m H. exact (proj1 H). Qed.
End P9L.
End P9_facts_P9b.

Module RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Definition ram_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  lo <= a < sp
  \/ RCTX <= a < RCTX + 928
  \/ exists rid r, (s_regions st) !! rid = Some r /\ r_kind r <> RKGroup /\ lr_lo r <= a < r_base r + round_up_pg (r_len
    r).

Lemma ram_fp_alloc_fp st lo sp a : ram_fp st lo sp a -> ralloc_fp (fun k => k <> RKGroup) st lo sp a.
Proof using . ltac2:(PinC.pin_clear []). unfold ram_fp, ralloc_fp. tauto. Qed.
Lemma ram_fp_stack st lo sp a : lo <= a < sp -> ram_fp st lo sp a.
Proof using .
  exact (p9_ram_fp_stack RCTX st lo sp a).
Qed.
Lemma ram_fp_not_errno st lo sp a : ram_fp st lo sp a -> rregions_wf st -> ATOP <= lo ->
  ~ (errno_addr (Z_to_bv 64 0x2fd80) <= a < errno_addr (Z_to_bv 64
    0x2fd80) + 4).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros [H|[H|(rid & r & Hr & _ & H)]] (_ & WR & _) LO; unfold RCTX in *; rewrite ?unsigned_lit by lia; try lia.
  destruct (WR _ _ Hr) as (_ & _ & _ & RBC & RF). destruct (rreserved_disjoint _ _ RF) as (_ & _ & D23 & D2).
  pose proof (lr_lo_ge r). atop_facts. lia.
Qed.
Lemma ram_fp_same st st' lo sp a : s_regions st' = s_regions st -> ram_fp st' lo sp a <-> ram_fp st lo sp a.
Proof using .
  exact (p9_ram_fp_same RGOT_SSP RMLOCK RLIBC RSSP_GUARD RCTX 0x10000 0x5f7000 P9_facts_P9b.p9l_ZRG_g___stack_chk_guard
    P9_facts_P9b.p9l_ZRG_s___stack_chk_guard P9_facts_P9b.p9l_ZRG_s___malloc_lock
      P9_facts_P9b.p9l_ZRG_s___malloc_context P9_facts_P9b.p9l_ZRG_s___libc P9_facts_P9b.p9l_ZIMG st st' lo
    sp a).
Qed.
Definition ram_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (stF : mstate) (m : word -> option byte) (st' : mstate) (rv : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 rv a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ rpres_except (ram_fp stF lo (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m'.

Definition ram_frame (junk : list byte) (s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 junk; C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

End CANSEC1.
End RF_am_A.

Module RF_am_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_K
  HeapAllocMeta_AmC.F_am_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_am_K.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac MachineStepsAndNumberGoals.Step.simpl_sizes ::=
  rewrite ?app_length;
  try change (Z.of_nat (cells_size [CB 4072 (zeros 4072)])) with 4072;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1, ?app_length; cbn [length].
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma p9l_wf_dj : forall st, rregions_wf st -> forall rid1 r1 rid2 r2, s_regions st !! rid1 = Some r1 -> s_regions st
    !! rid2 = Some r2 -> rid1 <> rid2 -> r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg
    (r_len r2) <= lr_lo r1.
Proof. intros st H. destruct H as (_ & _ & G & _). exact G. Qed.
Lemma p9l_area_hdr : forall st m, rmrep st m -> forall a ar, s_areas st !! a = Some ar -> rw_cells psegs m (conc st a)
    [C8 (wz SECRET); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)].
Proof. intros st m H a ar Ha. destruct H as (_ & _ & _ & A & _). exact (proj1 (A a ar Ha)). Qed.
Lemma ram_carve_walk : forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw
  s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (p : aptr) (r : region),
  rmrep st m -> mem_inv psegs m ->
  (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  pgal (snd p) -> lr_lo r <= r_base r + snd p ->
  (s_areas st) !! p = None -> (forall k, 0 <= k < NSLOTS -> (s_metas st) !! (aadd p (AREA_HDR + META_SIZE * k)) = None)
    ->
  (forall tl, c_meta_area_tail (ctx st) = Some tl -> is_Some ((s_areas st) !! tl)) ->
  1 <= c_avail_meta_area_count (ctx st) < 2^64 -> 0 <= c_secret (ctx st) < 2^64 -> c_init_done (ctx st) = 1 ->
  bytes_at psegs m (conc st p) (zeros 4096) -> wr_at psegs m (conc st p) 4096 ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo (carve_st st p) m
               (am_took (carve_st st p) (aadd p AREA_HDR) 100) (Z_to_bv 64 (conc st p + 24)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st p)) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p218) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_carve_walk psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)
      P9_facts_P9b.p9l_ZRG_g___stack_chk_guard
    P9_facts_P9b.p9l_ZRG_s___stack_chk_guard P9_facts_P9b.p9l_ZRG_s___malloc_lock
      P9_facts_P9b.p9l_ZRG_s___malloc_context P9_facts_P9b.p9l_ZRG_s___libc P9_facts_P9b.p9l_ZIMG
      P9_facts_P9b.p9l_ZORD_alloc_meta
    rmrep rregions_wf rrepfoot rpres_except rctx_head_cells P9_facts_P9b.p9l_guard P9_facts_P9b.p9l_ctxhead
      P9_facts_P9b.p9l_ctxtail P9_facts_P9b.p9l_wf p9l_wf_dj
    p9l_area_hdr (fun st => eq_refl) (fun st a => eq_refl) RMallocRep.rmrep_transport_high
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocKit_B.rmrep_put_meta_frame
    RMallocKit_B.rmrep_transport_unowned RMallocRep.rarea_conc RMallocRep.rarea_lr_lo RMallocKit_B.rmrep_ctx_frameW
    RMallocKit_B.rpres_except_of_munch_cov RMallocTree.rpres_except_mono RMallocTree.rpres_except_trans
    UbsanHeapStateAndMalloc.RMalloc_fp.rregion_facts RF_am_K.rrw_cells_of_zeros RF_am_K.rmrep_set_area_next
      RF_am_K.rmrep_new_area
    RF_am_K.rfresh_page_avoids).
Qed.
End CANSEC1.
End RF_am_C.

Module RF_am_D.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_C
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A
  HeapAllocMeta_AmDAndAmE.F_am_D.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac ctx_cells_cbn :=
  cbn [ctx set_head upd_ctx s_ctx set_free_meta_head set_avail_meta set_avail_meta_count c_secret c_init_done
    c_mmap_counter c_free_meta_head c_avail_meta
       c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail
         c_avail_meta_areas].
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma ram_deq : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o
  s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (h nx pv : aptr),
  rmrep st m -> mem_inv psegs m ->
  c_free_meta_head (ctx st) = Some h -> meta_slot st h ->
  m_next (get_meta_rec st h) = Some nx -> m_prev (get_meta_rec st h) = Some pv ->
  meta_slot st nx -> meta_slot st pv -> (nx = h <-> pv = h) ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m (dequeue LFree h st)
    (Z_to_bv 64 (conc st h)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_pb4) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_deq psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy rmmap_entry
    rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZRG_g___stack_chk_guard
      P9_facts_P9b.p9l_ZRG_s___stack_chk_guard P9_facts_P9b.p9l_ZRG_s___malloc_lock
    P9_facts_P9b.p9l_ZRG_s___malloc_context P9_facts_P9b.p9l_ZRG_s___libc P9_facts_P9b.p9l_ZIMG
      P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rregions_wf rrepfoot rpres_except
    rctx_head_cells P9_facts_P9b.p9l_guard P9_facts_P9b.p9l_ctxhead P9_facts_P9b.p9l_ctxtail P9_facts_P9b.p9l_wf (fun st
      => eq_refl) (fun st a => eq_refl)
    RMallocRep.rmrep_transport_high RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk
    RMallocKit_B.rmrep_put_meta_frame RMallocKit_A3.rconc_meta_inj RMallocRep.rarea_conc RMallocRep.rarea_lr_lo
    RMallocKit_B.rmrep_ctx_frameW RMallocKit_B.rpres_except_of_munch_cov RMallocTree.rpres_except_mono
    RMallocTree.rpres_except_trans).
Qed.
Lemma ram_take_walk : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
  raw s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (q : aptr),
  rmrep st m -> mem_inv psegs m ->
  c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) <> 0 -> 0 <= c_avail_meta_count (ctx st) < 2^64 ->
  c_avail_meta (ctx st) = Some q -> meta_slot st q ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m
               (am_took st q (c_avail_meta_count (ctx st) - 1)) (Z_to_bv 64 (conc st q)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_pb4) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_take_walk psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)
      P9_facts_P9b.p9l_ZRG_g___stack_chk_guard
    P9_facts_P9b.p9l_ZRG_s___stack_chk_guard P9_facts_P9b.p9l_ZRG_s___malloc_lock
      P9_facts_P9b.p9l_ZRG_s___malloc_context P9_facts_P9b.p9l_ZRG_s___libc P9_facts_P9b.p9l_ZIMG
      P9_facts_P9b.p9l_ZORD_alloc_meta
    rmrep rregions_wf rrepfoot rpres_except rctx_head_cells P9_facts_P9b.p9l_guard P9_facts_P9b.p9l_ctxhead
      P9_facts_P9b.p9l_ctxtail P9_facts_P9b.p9l_wf
    (fun st => eq_refl) (fun st a => eq_refl) RMallocRep.rmrep_transport_high RMallocKit_B.rmeta_slot_bounds
    RMallocRep.rmrep_meta_chunk RMallocKit_B.rmrep_put_meta_frame RMallocRep.rarea_conc RMallocRep.rarea_lr_lo
    RMallocKit_B.rmrep_ctx_frameW RMallocKit_B.rpres_except_of_munch_cov RMallocTree.rpres_except_mono
    RMallocTree.rpres_except_trans).
Qed.
Lemma ram_disp0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) = 0 ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                                   s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                                     Symbols.Ubsan.s___malloc_alloc_meta_p108) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_pb4) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_disp0 psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rctx_head_cells
      P9_facts_P9b.p9l_ctxhead (fun st => eq_refl)).
Qed.
End CANSEC1.
End RF_am_D.

Module RF_am_E.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_memcpy.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_K
  HeapAllocMeta_AmDAndAmE.F_am_E.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma p9l_got : forall st m, rmrep st m -> rw_cells psegs m RGOT_SSP [C8 (wz RSSP_GUARD)].
Proof. intros st m H. destruct H as (_ & _ & (_ & _ & _ & G & _) & _). exact G. Qed.
Lemma p9l_pgsz : forall st m, rmrep st m -> rw_cells psegs m RPAGE_SIZE [C8 (wz 4096)].
Proof. intros st m H. destruct H as (_ & _ & (_ & _ & G & _) & _). exact G. Qed.
Definition ram_entry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 s1x s4x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' junk,
    ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) s1x a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_pb4) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (RCTX, RCTX + 16)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (bv_unsigned sp + -64) (ram_frame junk s4 s3 s2 s1 s0 ra)
    /\ stk psegs m' lo (bv_unsigned sp + -64)
    /\ rmrep (am_init_st st) m'.

Lemma ram_entry : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate),
  rmrep st m -> mem_inv psegs m -> rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  (c_init_done (ctx st) = 0 \/ c_init_done (ctx st) = 1) -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_entry psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)
      P9_facts_P9b.p9l_ZRG_g___stack_chk_guard
    P9_facts_P9b.p9l_ZRG_s___stack_chk_guard P9_facts_P9b.p9l_ZRG_s___malloc_lock
      P9_facts_P9b.p9l_ZRG_s___malloc_context P9_facts_P9b.p9l_ZRG_s___libc P9_facts_P9b.p9l_ZIMG
      P9_facts_P9b.p9l_ZORD_alloc_meta
    rmrep rrepfoot rctx_head_cells P9_facts_P9b.p9l_guard p9l_got P9_facts_P9b.p9l_ctxhead P9_facts_P9b.p9l_ctxtail
      p9l_pgsz (fun st => eq_refl)
    (fun st a => eq_refl) RMallocRep.rmrep_transport_high RMallocKit_B.rmrep_ctx_frameW
    PlainUT.F_memcpy.memcpy_spec).
Qed.
End CANSEC1.
End RF_am_E.

Module RF_am_F.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_K
  HeapAllocMeta_AmC.F_am_C
  HeapAllocMeta_AmC.F_am_F.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_am_K.
Import RF_am_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma ram_disp_fin : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate) (p : aptr) (r : region),
  rmrep st m -> c_avail_meta_area_count (ctx st) <> 0 -> 0 <= c_avail_meta_area_count (ctx st) < 2^64 ->
  c_avail_meta_areas (ctx st) = Some p -> (s_regions st) !! (fst p) = Some r -> pgal (snd p) -> 0 <= snd p -> snd p +
    4096 <= round_up_pg (r_len r) ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st p)) (Z_to_bv 64 0) a1
    a2 a3 a4 a5 a6 a7
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                                     (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p2a8) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p108) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_disp_fin psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rctx_head_cells
      P9_facts_P9b.p9l_ctxhead (fun st => eq_refl)
    UbsanHeapStateAndMalloc.RMalloc_fp.rregion_facts).
Qed.
Lemma ram_to_mprotect : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
  : word) F fc
    (m : word -> option byte) (P : Z),
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p2b8) sp gp tp t0 t1 t2 (Z_to_bv
    64 4096) (Z_to_bv 64 P)
                                   (Z_to_bv 64 P) (Z_to_bv 64 4096) (Z_to_bv 64 3) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                     s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 rmprotect_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 P) a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p2a8) fc
                 None m (seg_rom psegs)).
Proof using .
  exact (p9_ram_to_mprotect psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)).
Qed.
Lemma ram_mp_ok0 : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte),
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                                     Symbols.Ubsan.s___malloc_alloc_meta_p218) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p2b8) fc
                 None m (seg_rom psegs)).
Proof using .
  exact (p9_ram_mp_ok0 psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)).
Qed.
Lemma ram_mp_fail : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw
  s0o s1o s2o s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo e : Z) (st : mstate),
  rmrep st m -> mem_inv psegs m -> tp = Z_to_bv 64 0x2fd80 ->
  rw_cells psegs m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> 1 <= e <= 4095 -> e <> 38 ->
  rpres_except (ram_fp st lo (bv_unsigned sp)) m0 m -> wmono psegs m0 m ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (fun ms' => ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st (Z_to_bv
    64 0) ms'
                        /\ rw_cells psegs (ms_mem ms') (errno_addr tp) [C4 (Z_to_bv 64 e)])
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p2b8) fc None m (seg_rom psegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until st. intros MR MI TP ERR ER E38 PE0 WM0 FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof MR as (_ & _ & (_ & _ & _ & _ & GUARD) & _).
  subst tp. rewrite (unsigned_lit 0x2fd80) in * by lia.
    change (0x2fd80 + -164) with 0x2fcdc in *.
  change (Z_to_bv 64 e) with (wz e) in ERR.
  unfold RCTX, RMLOCK, RSSP_GUARD, ram_frame in *. atop_facts.
  st1. change (bv_eqb (Z_to_bv 64 (-1)) (Z_to_bv 64 0)) with false. cbv iota.
  st1. st1. st1. st1.
  st1. rewrite sx32_wz by lia. st1. st1.
  assert (CF : bv_eqb (wz e) (Z_to_bv 64 38) = false)
    by (unfold bv_eqb, wz; rewrite !unsigned_lit by lia; apply Z.eqb_neq; exact E38).
  rewrite CF; clear CF.
  st1. st1. st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRX : rmrep st mX) end.
  { eapply rmrep_transport_high; [exact MR| exact MU| exact WM|]. intros l h [E|[]]; inversion E; subst; atop_facts;
    lia. }
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. split.
  - unfold ram_ret_post. do 15 eexists. split; [reflexivity|].
    split.
    { eapply rpres_except_trans; [exact PE0|].
      apply (rpres_except_of_munch_cov (ram_fp st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply ram_fp_stack. lia. }
    split; [eapply wmono_trans; [exact WM0| exact WM]|]. split; [assumption|]. split; [exact ST|]. exact MRX.
  - cbn [ms_mem]. change (wz e) with (Z_to_bv 64 e) in ERR. exact ERR.
Qed.
End CANSEC1.
End RF_am_F.

Module RF_am_G.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_K
  HeapAllocMeta_AmC.F_am_C
  HeapAllocMeta_AmC.F_am_G.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_am_K.
Import RF_am_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma ram_disp_dead : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkDead ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (2^64 - 1)) (Z_to_bv 64 0)
    (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                                     (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p1b8) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p108) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_disp_dead psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rctx_head_cells
      P9_facts_P9b.p9l_ctxhead P9_facts_P9b.p9l_ctxtail (fun st => eq_refl)).
Qed.
Lemma ram_to_mmap : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> 0 <= c_meta_alloc_shift (ctx st) <= 40 ->
  let n := Z.shiftl 2 (c_meta_alloc_shift (ctx st)) in
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p1e4) sp gp tp t0 t1 t2 (Z_to_bv
    64 4096) (Z_to_bv 64 n)
                                   (Z_to_bv 64 0) (Z_to_bv 64 (n * 4096)) (Z_to_bv 64 0) (Z_to_bv 64 34) (Z_to_bv 64
                                     (-1)) (Z_to_bv 64 0) a6 a7
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11
                                     t3 t4 t5 t6)
                                F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p1b8) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_to_mmap psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rctx_head_cells
      P9_facts_P9b.p9l_ctxhead (fun st => eq_refl)).
Qed.
Lemma ram_mm_fail : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o
  s1o s2o s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate),
  rmrep st m -> mem_inv psegs m ->
  rpres_except (ram_fp st lo (bv_unsigned sp)) m0 m -> wmono psegs m0 m ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st (Z_to_bv 64 0))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p1e4) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_mm_fail psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) rmrep rpres_except
      P9_facts_P9b.p9l_guard
    RMallocRep.rmrep_transport_high RMallocKit_B.rpres_except_of_munch_cov RMallocTree.rpres_except_trans).
Qed.
Lemma ram_mm_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o s1o s2o
  s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo x n : Z) (st0 st : mstate) (rid : N) (r : region),
  rmrep st m -> mem_inv psegs m -> (forall a, ram_fp st0 lo (bv_unsigned sp) a -> ram_fp st lo (bv_unsigned sp) a) ->
  (s_regions st) !! rid = Some r -> r_base r = x -> x mod 4096 = 0 -> 0 < x -> x + 8192 <= ATOP -> 1 <= n < 2^62 ->
  0 <= c_meta_alloc_shift (ctx st) < 2^62 ->
  rpres_except (ram_fp st0 lo (bv_unsigned sp)) m0 m -> wmono psegs m0 m ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (x + 4096))
          (Z_to_bv 64 0)
                      (Z_to_bv 64 (c_meta_alloc_shift (ctx st) + 1)) (Z_to_bv 64 (n - 1)) a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p2a8) fc None m' (seg_rom psegs)
        /\ rpres_except (ram_fp st lo (bv_unsigned sp)) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw)
        /\ stk psegs m' lo (bv_unsigned sp + -64)
        /\ rmrep (mm_ok_st st rid n) m')
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 n) (Z_to_bv 64 x) a1
        a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p1e4) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_mm_ok psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)
      P9_facts_P9b.p9l_ZRG_s___malloc_context P9_facts_P9b.p9l_ZIMG P9_facts_P9b.p9l_ZORD_alloc_meta rmrep
    rpres_except rctx_head_cells P9_facts_P9b.p9l_ctxhead (fun st => eq_refl) RMallocKit_B.rmrep_ctx_frameW
    RMallocKit_B.rpres_except_of_munch_cov RMallocTree.rpres_except_mono RMallocTree.rpres_except_trans).
Qed.
End CANSEC1.
End RF_am_G.

Module RF_am_H.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.Fs.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_K
  HeapAllocMeta_AmC.F_am_C
  HeapAllocMeta_AmC.F_am_F
  HeapAllocMeta_AmC.F_am_G
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_am_H.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_am_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_am_K.
Import RF_am_C.
Import RF_am_F.
Import RF_am_G.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma ram_disp_untried : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkUntried ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64
    4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                                     (Z_to_bv 64 0x16948) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p108) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_disp_untried psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rctx_head_cells
      P9_facts_P9b.p9l_ctxhead P9_facts_P9b.p9l_ctxtail (fun st => eq_refl)).
Qed.
Lemma ram_disp_live : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate) (rid : N) (off : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkLive rid off ->
  0 < conc st (rid, off) -> conc st (rid, off) + 4096 < 2^64 ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st (rid, off) + 4096))
                                   (Z_to_bv 64 (conc st (rid, off) + 4096)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64
                                     214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p12c) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p108) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_disp_live psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rctx_head_cells
      P9_facts_P9b.p9l_ctxhead P9_facts_P9b.p9l_ctxtail (fun st => eq_refl)).
Qed.
Lemma ram_bu_mid : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte)
  (q1 : list byte) (q2 : word) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur < 2^64 -> cur mod 4096 = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192))
          (Z_to_bv 64 0) a2' a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p168) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 cur) (Z_to_bv 64 4095) a2 a3 a4 a5 a6
        (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1694c)
                 fc None m (seg_rom psegs)).
Proof using .
  exact (p9_ram_bu_mid psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta).
Qed.
Lemma ram_bu_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 :
  byte) (q1 : list byte) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur -> cur + 8192 < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] ->
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p18c) sp gp tp t0 t1 t2 (Z_to_bv
    64 4096) (Z_to_bv 64 (cur + 8192))
                                   (Z_to_bv 64 cur) (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 50) (Z_to_bv 64 (-1))
                                     (Z_to_bv 64 0) a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) a1 a2 a3 a4 a5
        a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16970)
                 fc None m (seg_rom psegs)).
Proof using .
  exact (p9_ram_bu_ok psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta).
Qed.
Lemma ram_b_store : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte)
      (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) a0 a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p218) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8
          w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                 Symbols.Ubsan.s___malloc_alloc_meta_p18c) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_ram_b_store psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta).
Qed.
Lemma ram_bl_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte)
      (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 Symbols.Ubsan.s___malloc_alloc_meta_p218) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8
          w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16934)
                 fc None m (seg_rom psegs)).
Proof using .
  exact (p9_ram_bl_ok psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_alloc_meta_code_P)
    (proj2 P9_facts_P9b.p9l_alloc_meta_code_P) P9_facts_P9b.p9l_ZORD_alloc_meta).
Qed.
Lemma ram_bl_fail : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (st : mstate) (old : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> 0 < old -> old + 4096 < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 0) (Z_to_bv 64 (-1))
          a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                        Symbols.Ubsan.s___malloc_alloc_meta_p1b8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 old) (Z_to_bv 64 (-1)) a2 a3
        a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16934)
                 fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_bl_fail psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)
      P9_facts_P9b.p9l_ZRG_s___malloc_lock P9_facts_P9b.p9l_ZRG_s___malloc_context
    P9_facts_P9b.p9l_ZIMG P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rrepfoot rctx_head_cells P9_facts_P9b.p9l_ctxhead
      P9_facts_P9b.p9l_ctxtail (fun st => eq_refl) (fun st a => eq_refl)
    RMallocKit_B.rmrep_ctx_frameW RMallocKit_B.rrw_cells_agree).
Qed.
Lemma ram_bu_fail : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) F fc (m0 m : word -> option byte) (st : mstate) (cur : Z),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 -> 0 < cur -> cur < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 ->
    mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) (Z_to_bv 64 (-1))
          a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                        Symbols.Ubsan.s___malloc_alloc_meta_p1b8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 cur) a1 a2 a3 a4 a5 a6
        (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16970)
                 fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ram_bu_fail psegs Symbols.Ubsan.s___malloc_alloc_meta RGOT_SSP RMLOCK RLIBC Symbols.Ubsan.s_memcpy
    rmmap_entry rmprotect_entry Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    RCTX RPAGE_SIZE 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_alloc_meta_code_P) (proj2 P9_facts_P9b.p9l_alloc_meta_code_P)
      P9_facts_P9b.p9l_ZRG_s___malloc_lock P9_facts_P9b.p9l_ZRG_s___malloc_context
    P9_facts_P9b.p9l_ZIMG P9_facts_P9b.p9l_ZORD_alloc_meta rmrep rrepfoot rctx_head_cells P9_facts_P9b.p9l_ctxhead
      P9_facts_P9b.p9l_ctxtail (fun st => eq_refl) (fun st a => eq_refl)
    RMallocKit_B.rmrep_ctx_frameW RMallocKit_B.rrw_cells_agree).
Qed.
End CANSEC1.
End RF_am_H.

Module RF_malloc_enf.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9c.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_fast
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapMalloc_MallocJoinAndMallocEnf.F_malloc_enf.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  UbsanHeapStateAndMalloc.RF_enframe
  UbsanHeapStateAndMalloc.RMallocKit_A
  UbsanHeapStateAndMalloc.RMalloc_fp.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma p9l_unlock_code_P : code_ok psegs runlock_entry p9_unlock_items.
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Local Unset Keyed Unification.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma renf_glue_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw gw
  iw rav s0v s1v s2v s3v s4v : word)
    F fc (m : mem) (st : mstate),
  rw_cells psegs m RCTX (rctx_head_cells st) ->
  rw_cells psegs m RMLOCK [C4 (wz 0)] ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  48 <= bv_unsigned sp ->
  0 <= c_mmap_counter (ctx st) < 2^32 ->
  evt psegs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v gw iw nw (wz (sxv (c_mmap_counter (ctx st)))) a4 a5
    a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 renframe_entry) fc None m (seg_rom psegs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7 gw
        iw s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x16e00) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_renf_glue_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_impl_code_P) (proj2 P9_facts_P9b.p9l_impl_code_P) P9_facts_P9b.p9l_ZRG_s___malloc_context
      P9_facts_P9b.p9l_ZIMG P9_facts_P9b.p9l_ZORD_malloc rctx_head_cells
    (fun st => eq_refl)
    (p9_unlock_walk psegs runlock_entry RMLOCK (proj1 p9l_unlock_code_P) (proj2 p9l_unlock_code_P))).
Qed.
Definition renf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (o m0 : mem) (C : Z -> Prop) (st1 : mstate) (g b : aptr) (idx n : Z)
    (r : mstate * optr) (ms' : machine_state) : Prop :=
  exists st' p t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    r = (st', Some p)
    /\ ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (conc st' p)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m' /\ ticks_ok st' /\ rpres_except C m0 m'
    /\ enf_leaf o st1 g b idx n st' p.

Lemma renf_implT :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' ra s0v s1v s2v s3v s4v :
    word) (F : bvmap 5 word) (fc : bv 32)
         (o m0 m1 : mem) (s : PState) (st1 : mstate) (g b : aptr) (r : region) (idx n lo : Z) (C : Z -> Prop),
  let mr := get_meta_rec st1 g in
  let stride := get_stride mr in
  let ctr := c_mmap_counter (ctx st1) in
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 ->
  mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rpres_except C m0 m1 -> (forall a, lo <= a < bv_unsigned sp -> C a) ->
  (forall a, r_base r + snd b + 16 + stride * idx - 4 <= a < r_base r + snd b + 16 + stride * idx + stride - 4 -> C a)
    ->
  0 <= ctr < 2^32 ->
  slot_ok st1 g b r idx n ->
  rimplT o (enframe_full st1 g idx n ctr (fun st2 p => ret (havoc p n st2, Some p))) s
        (fun res s' ms' => s' = s /\ renf_post ra sp gp tp s0v s1v s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 F fc lo o m0 C st1
          g b idx n res ms')
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                 a0 a1 a2 a3 a4 a5 a6 a7 (pw st1 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x16e00) fc None m1 (seg_rom psegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until C. intros mr stride ctr MR TK UA MI ST CLO LO FR PE CST CSL CTR SO.
  destruct SO as [Hmem Hr Hk B0 B16 IDX LI32 SPAN S16 SMOD S31 N0 NS NOGRP HDR0 Q16 SSL MSL AVr FRr FBr MPL SCr].
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, S31, NS, NOGRP, HDR0, Q16, AVr, FRr, FBr, MPL, SCr.
  fold stride in SPAN, S16, SMOD, S31, NS, NOGRP, HDR0, Q16.
  assert (SPAN1 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact SPAN]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  clear SPAN. rename SPAN1 into SPAN.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  atop_facts.
  destruct (rslot_facts st1 m1 o g b r idx MR UA Hr Hk B0 ltac:(lia) SPAN S16 B16 SMOD HDR0)
    as (x3 & x2 & x1 & WRs & Y & E3 & E2 & E1 & CB & R4 & PEND & RC & RI1).
  fold mr in WRs, Y, E3, E2, E1, PEND. fold stride in WRs, Y, E3, E2, E1, PEND.
  pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (MM & G0 & GC & GI1 & GI2 & GDJ & GRG).
  atop_facts.
  set (G := conc st1 g) in *.
  pose proof (GDJ (fst b) r Hr Hk) as GR.
  change (get_meta_rec st1 g) with mr in MM. unfold meta_cells in MM. rewrite Hmem in MM.
  unfold pw at 3 in MM. cbn [oconc] in MM. unfold meta_word in MM.
  set (B := conc st1 b) in *.
  pose proof (byte_range x3) as X3. pose proof (byte_range x2) as X2. pose proof (byte_range x1) as X1.
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  pose proof (bytes_at_read psegs m1 _ _ 0 1 Y ltac:(lia) ltac:(cbn; lia)) as RD4. cbv [take drop Z.to_nat Pos.to_nat
    Pos.iter_op Nat.add] in RD4.
  pose proof (bytes_at_read psegs m1 _ _ 1 1 Y ltac:(lia) ltac:(cbn; lia)) as RD3. cbv [take drop Z.to_nat Pos.to_nat
    Pos.iter_op Nat.add] in RD3.
  pose proof (bytes_at_read psegs m1 _ _ 2 2 Y ltac:(lia) ltac:(cbn; lia)) as RD2. cbv [take drop Z.to_nat Pos.to_nat
    Pos.iter_op Nat.add] in RD2.
  rewrite Z.add_0_r in RD4.
  replace (B + 16 + stride * idx - 4 + 1) with (B + 16 + stride * idx - 3) in RD3 by lia.
  replace (B + 16 + stride * idx - 4 + 2) with (B + 16 + stride * idx - 2) in RD2 by lia.
  rewrite <- (le2_lohi (bv_unsigned x2) (bv_unsigned x1)) in RD2 by lia.
  unfold enframe_full, enframe_read_off. change (get_meta_rec st1 g) with mr. fold stride. cbv zeta.
  assert (Hp0 : slot_start' mr idx = (fst b, snd b + (16 + stride * idx))).
  { unfold slot_start'. rewrite Hmem. cbn [default from_option id]. unfold aadd, UNIT. cbn [fst snd]. fold stride.
    reflexivity. }
  rewrite Hp0. unfold aadd. cbn [fst snd].
  apply rimplT_rd8. rewrite E3.
  change ((stride - IB - n) / UNIT) with ((stride - 4 - n) / 16). set (slack := (stride - 4 - n) / 16).
  set (K := fun off : Z => let '(st2, p) := enframe_at st1 g idx n off in @ret (mstate * optr) (havoc p n st2, Some p)).
  set (off0 := if bv_unsigned x3 =? 0 then Z.land ctr 255 else Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255).
  set (off := fold_off off0 slack).
  assert (OFF0 : 0 <= off0 < 256).
  { subst off0. destruct (bv_unsigned x3 =? 0).
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound.
      lia.
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound.
      lia. }
  assert (SL0 : 0 <= slack) by (subst slack; apply Z.div_pos; lia).
  pose proof (fold_off_le_slack off0 slack OFF0 SL0) as OFF. fold off in OFF.
  assert (FIT : 16 * off + n + 4 <= stride) by (subst slack; Z.div_mod_to_equations; lia).
  match goal with |- rimplT _ _ _ ?Q ?ms =>
  assert (GOAL : rimplT o (K off) s Q ms) end.
  2:{ assert (OFFa : bv_unsigned x3 = 0 -> fold_off (Z.land ctr 255) slack = off).
      { intros E0. unfold off, off0. rewrite (proj2 (Z.eqb_eq _ _) E0). reflexivity. }
      assert (OFFb : bv_unsigned x3 <> 0 -> fold_off (Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255) slack =
        off).
      { intros E0. unfold off, off0. rewrite (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
      clearbody off.
      destruct (Z.eqb_spec (bv_unsigned x3) 0) as [E0|NE0]; cbn [negb].
      - rewrite (OFFa E0). exact GOAL.
      - apply rimplT_rd16. unfold aadd; cbn [fst snd]. rewrite E2, E1. rewrite (OFFb NE0). exact GOAL. }
  subst K. cbv beta. rewrite surj_pair_let. apply rimplT_ret.
  pose proof MR as (WF' & CX & GL & _). destruct GL as (LK & _). destruct CX as (CH & _).
  eapply evt_cut.
  { eapply (renf_glue_walk sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' (Z_to_bv
    64 n) (pw st1 (Some g)) (wz idx) ra s0v s1v s2v s3v s4v F fc m1 st1);
      [exact CH| exact LK| exact FR| lia| exact CTR]. }
  intros ms' ->.
  unfold renframe_entry.
  eapply evt_mono.
  { eapply (renframe_walk ra sp gp tp t0 t1 t2 s0v s1v a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (pw
    st1 (Some g)) (Z_to_bv 64 n)
              (pw st1 (m_prev mr)) (pw st1 (m_next mr)) F fc m1 B stride n idx ctr (m_avail mr) (m_freed mr)
              (m_last_idx mr) (m_freeable mr) (m_sizeclass mr) (m_maplen mr) (bv_unsigned x3) (bv_unsigned x2 + 256 *
                bv_unsigned x1)).
    all: lazymatch goal with
         | |- rw_cells _ _ (bv_unsigned (pw _ _)) _ => unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia;
           exact MM
         | |- mem_inv _ _ => exact MI
         | |- wr_at _ _ _ _ => exact WRs
         | |- ov_read_bytes _ _ _ 2 = _ => exact RD2
         | |- ov_read_bytes _ _ _ _ = Some [b8 0] => exact RD4
         | |- ov_read_bytes _ _ _ _ = _ => exact RD3
         | |- bv_unsigned (Z_to_bv 64 _) = _ => apply unsigned_lit; lia
         | |- _ => idtac end.
    all: try (unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia).
    all: try lia.
    - subst stride. unfold get_stride, UNIT. reflexivity.
    - intros off' O1 O2. pose proof (Q16 off' O1 O2). lia. }
  intros ms' PO. cbv beta in PO. unfold ren3_post in PO.
  destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & m' & -> & EM & MI').
  split; [reflexivity|].
  fold slack in EM. fold off0 in EM. fold off in EM. fold slack off0 off.
  set (res := enframe_at st1 g idx n off) in *.
  assert (S31n : stride - 4 - n < 2^31) by lia.
  destruct (renframe_mrep st1 m1 g b r idx n off MR TK Hmem Hr Hk B0 ltac:(clear -IDX LI32; lia) ltac:(unfold stride, mr
    in SPAN; clear -SPAN S16; lia) S16 S31n NOGRP (proj1 OFF) N0 FIT (Q16 off (proj1 OFF) FIT))
    as (MRr & TKr & CONCr & FSTr & SNDr).
  fold stride B res in MRr, TKr, CONCr, FSTr, SNDr.
  change (conc st1 b) with B in MRr, CONCr. change (get_stride (get_meta_rec st1 g)) with stride in MRr, CONCr, SNDr.
  fold res in MRr, TKr, CONCr, FSTr, SNDr.
  set (P0 := B + 16 + stride * idx) in *.
  rewrite <- EM in MRr.
  destruct (rmrep_havoc (fst res) m' (snd res) n MRr TKr) as [MR' TK'].
  assert (PE0 : rpres_except (fun a => P0 - 4 <= a < P0 + stride - 4) m1 m').
  { rewrite EM. apply (rpres_enframe _ m1 m1 P0 stride off n idx B (rpres_except_refl _ _) (proj1 OFF) N0 FIT); [unfold
    P0; lia| unfold P0; lia|].
    intros x Hx. exact Hx. }
  assert (ST' : stk psegs m' lo (bv_unsigned sp + -48)).
  { eapply rpres_except_stk; [exact PE0| exact ST|]. intros a Ha. cbv beta. unfold P0. lia. }
  assert (FR' : rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra]).
  { eapply rpres_except_rw_cells; [exact PE0| exact FR|]. cbn [cells_size csize Nat.add Z.of_nat]. intros a Ha. cbv
    beta. unfold P0. lia. }
  release_frame FR' ST' (bv_unsigned sp).
  unfold renf_post. exists (havoc (snd res) n (fst res)), (snd res). do 14 eexists. exists m'.
  split; [reflexivity|].
  split. { unfold wz. rewrite conc_havoc. rewrite <- CONCr. unfold res. rewrite conc_enframe_at. reflexivity. }
  split; [exact MI'|]. split; [exact ST'|]. split; [exact MR'|]. split; [exact TK'|].
  split.
  { rewrite EM. apply (rpres_enframe C m0 m1 _ stride off n idx B PE (proj1 OFF) N0 FIT); [unfold B; lia| unfold B;
    lia|].
    intros x Hx. apply CSL. unfold B in Hx. lia. }
  exists off. split; [exact (proj1 OFF)|]. split; [exact FIT|].
  split. { clear - FSTr SNDr. destruct (snd res) as [p1 p2]. cbn [fst snd] in FSTr, SNDr. subst. reflexivity. }
  split; [reflexivity|]. split; [reflexivity|].
  unfold off, off0, slack, enf_off0. fold mr. fold stride. rewrite E3, E2, E1. reflexivity.
Qed.
End CANSEC1.
End RF_malloc_enf.

Module RF_malloc_entry.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9c.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Walk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_fast
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Definition rDB32 : Z := 125613361.

Definition rdbi (k : Z) : Z := ((2 ^ k * rDB32) mod 2^32) / 2^27.

Lemma rdbi_range k : 0 <= rdbi k < 32.
Proof using . ltac2:(PinC.pin_clear []). unfold rdbi. pose proof (Z.mod_pos_bound (2^k * rDB32) (2^32) ltac:(lia)).
  Z.div_mod_to_equations. nia. Qed.
Definition rdebruijn_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RDEBRUIJN 32 with Some bs => bs | None => [] end).

Lemma rdebruijn_ro : forall m, mem_inv psegs m -> ro_cells psegs m RDEBRUIJN [CB 32 rdebruijn_bytes].
Proof using . ltac2:(PinC.pin_clear []). intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute;
  reflexivity | unfold RDEBRUIJN; lia | unfold RDEBRUIJN; cbn; lia]. Qed.
Lemma rdebruijn_read : forall m k, mem_inv psegs m -> 0 <= k < 32 ->
  ov_read_bytes psegs m (wa (RDEBRUIJN + rdbi k)) 1 = Some [b8 k].
Proof using . ltac2:(PinC.pin_clear []).
  intros m k MI Hk.
  destruct (rdebruijn_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (rdbi_range k) as R.
  rewrite (bytes_at_read psegs m RDEBRUIJN rdebruijn_bytes (rdbi k) 1 B) by (cbn; lia).
  assert (Hn : exists n, k = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat k); split; [lia|lia]).
  destruct Hn as (n & -> & Hn).
  Ltac solve_db := vm_compute; reflexivity.
  do 32 (destruct n as [|n]; [solve_db |]). lia.
Qed.
Lemma mul_srliw27 k : 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (2 ^ k * rDB32)))) 27) = rdbi k.
Proof using . ltac2:(PinC.pin_clear []).
  intros Hk. unfold rdbi.
  assert (P : 0 < 2 ^ k <= 2 ^ 31) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  rewrite unsigned_lit by (unfold rDB32; nia).
  change (bv_wrap 32 (2 ^ k * rDB32)) with ((2 ^ k * rDB32) mod 2^32).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (2 ^ k * rDB32) (2^32) ltac:(lia)).
  apply swrap32_small. Z.div_mod_to_equations. nia.
Qed.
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
Lemma lxor_4k_124 k : 3 <= k <= 12 -> Z.lxor (k * 4) 124 = 124 - 4 * k.
Proof using . ltac2:(PinC.pin_clear []). intros Hk. assert (H : k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k
  = 9 \/ k = 10 \/ k = 11 \/ k = 12) by lia.
  destruct H as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; reflexivity. Qed.
Lemma lor_even_1 a : 0 <= a -> Z.even a = true -> Z.lor a 1 = a + 1.
Proof using . ltac2:(PinC.pin_clear []). intros Ha He.
  assert (D : Z.land a 1 = 0). { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2^1) with 2. rewrite
    Zeven_mod in He. apply Z.eqb_eq in He. exact He. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D. reflexivity. Qed.
Definition rentry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F :
  bvmap 5 word) (fc : bv 32)
   (lo : Z) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3
      a4 a5 a6 a7
                  s2 (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 (size_to_class n)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x16ce8) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma rmalloc_entry_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
  t4 t5 t6 : word) F fc (m : mem) (lo n : Z),
  a0 = Z_to_bv 64 n -> 0 <= n < MMAP_THRESHOLD ->
  stk psegs m lo (bv_unsigned sp) -> Symbols.Ubsan.Seg.top <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv psegs m ->
  rw_cells psegs m RNEED_LOCKS [C1 (b8 0)] ->
  evt psegs (rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo m n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rmalloc_entry) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rmalloc_entry_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9b.p9l_impl_code_P) (proj2 P9_facts_P9b.p9l_impl_code_P) P9_facts_P9b.p9l_ZORD_malloc rDB32 rdbi
      eq_refl rclz_v4 rclz_pow (fun x => eq_refl)
    (fun x => eq_refl) rclz_pow_eq mul_srliw27 rdebruijn_read rdbi_range RMallocRep.rsize_classes_read).
Qed.
Definition rentry_big_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  word) (F : bvmap 5 word) (fc : bv 32)
   (lo : Z) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists a1 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) (Z_to_bv 64
      131052) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x16b50) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma rentry_big_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5 t6 : word) F fc (m : mem) (lo n : Z),
  a0 = Z_to_bv 64 n -> MMAP_THRESHOLD <= n < 2^32 ->
  stk psegs m lo (bv_unsigned sp) -> Symbols.Ubsan.Seg.top <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv psegs m ->
  evt psegs (rentry_big_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
    fc lo m n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rmalloc_entry) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rentry_big_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    Symbols.Ubsan.Seg.top (proj1 P9_facts_P9b.p9l_impl_code_P) (proj2 P9_facts_P9b.p9l_impl_code_P)).
Qed.
End CANSEC1.
End RF_malloc_entry.
