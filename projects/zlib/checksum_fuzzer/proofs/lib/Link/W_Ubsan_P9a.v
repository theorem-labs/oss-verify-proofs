(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 11 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_small.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W2.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W11.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W4.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W12.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W13.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W14.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W15.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W16.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_bigw.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W17.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W18.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W19.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W3.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module; a
   Require of a text that is now in another link file names that link file; the lemmas no other file uses removed; the
   walked functions' lemmas are proved from the walk lemmas of zshared/P9.v and zshared/P9c.v (by `exact` over this
   build's code facts), numbers are written as their Symbols names, and the ground facts and record projections that two
   or more modules use are stated once in module P9_facts_P9a; removed, as no kept text uses them: rhalve_big_walk,
   land2_half_parity, rhalve_even_loop and rhalve_even_walk (module RASlot_W11), rstc_q_eq (RASlot_W12), lor_192
   (RASlot_W13), sx32_congr, unsigned_mod32_pred_sxv, unsigned_mod32_swrap_add_not and land224_m32 (RASlot_W14),
   rbounce_walk and rseq_walk (RASlot_W15), rj2c_walk, rred_walk and rusage1_walk (RASlot_W16), ras_ret (RASlot_W2),
   lw_slli52_srli58_sc, rspan_loop_walk, ai_byte_land224 and rspan_tail_walk (RASlot_W3), and rzeros_bytes_at,
   lor_land_2048_4064 and rbig_word_eq (RF_malloc_bigw). *)
(* Modified by Theorem Labs, 2026-12: its 2 redefinitions of mem_after_store made Local; a name for
   the later body it gives mem_after_store; 18 Local redefinitions of tactics from Stdlib's Zify,
   PreOmega and Lia, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P9a.v, sha256
   a09402af58a121d42812ed02577778e56fef4fc0dc571c95fd16034711abb8aa,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays; the names W_Plain_<n> are W_Ubsan_<n>); its
   first comment is new, and the comments that say reloc14 are left out; its tactic mem_after_store_of_w_plain_p9a is
   left out, and the later of its 2 Local redefinitions of mem_after_store names the same tactic of
   Malloc/F_malloc_free.v, which it loads, mem_after_store_of_f_malloc_free; it takes the place of the removed files
   PlainUT/RASlot_W2.v, RASlot_W3.v, RASlot_W4.v, RASlot_W11.v, RASlot_W12.v, RASlot_W13.v, RASlot_W14.v, RASlot_W15.v,
   RASlot_W16.v, RASlot_W17.v, RASlot_W18.v, RASlot_W19.v, RF_malloc_bigw.v and RF_malloc_small.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(** The UBSan build's alloc_slot and alloc_group (modules RASlot_W2 to RASlot_W4 and RASlot_W11 to RASlot_W19) and the
    parts of malloc for small and for mapped blocks (RF_malloc_small and RF_malloc_bigw): the walks of zshared/P9.v and
    zshared/P9c.v at this build's addresses.
    Link/W_Plain_P9a.v holds the same for the plain build. *)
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_0a.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_P9b.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RF_malloc_join.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require F_malloc_free.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require HeapAllocSlot_SlotW0.







From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RF_mm_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RF_ntf_A.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RASlot_I.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RMallocKit_A3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ASlot_W11.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require
  HeapAllocSlot_SlotW13AndSlotW12.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ASlot_W14.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require HeapAllocSlot_SlotW16.


From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ASlot_W18.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P9.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P9c.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Module P9_facts_P9a.
Import Stdlib.ZArith.BinInt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9c stdpp.base
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Arr
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.RunConst
  MachineStepsAndNumberGoals.Step Stdlib.Lists.List.ListNotations
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem Corelib.Numbers.BinNums.
Lemma p9l_ZIMG : (0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZORD_alloc_slot : (((RMLOCK + 8 =? RCTX) && (0x1e000 <=? RCTX) && (RCTX + 928 <=?
    Symbols.Ubsan.Seg.top) && (0x1e000 <=? RMLOCK) && (RMLOCK + 4 <=? Symbols.Ubsan.Seg.top) &&
    (0x1e000 <=? RLIBC + 3) && (RLIBC + 4 <=? Symbols.Ubsan.Seg.top) && (0x1e000 <=? RPAGE_SIZE) && (RPAGE_SIZE + 8 <=?
      Symbols.Ubsan.Seg.top) && (0x1e000 <=?
    RGOT_SSP) && (RGOT_SSP + 8 <=? Symbols.Ubsan.Seg.top) && (0x1e000 <=? RSSP_GUARD) &&
    (RSSP_GUARD + 8 <=? Symbols.Ubsan.Seg.top))%Z)%bool = true.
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
Lemma p9l_ZRG_s___malloc_context : (0x10000 <= RCTX /\ RCTX + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZRG_s___malloc_lock : (0x10000 <= RMLOCK /\ RMLOCK + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_ZRG_s___stack_chk_guard : (0x10000 <= RSSP_GUARD /\ RSSP_GUARD + 0x1000 <= 0x5f7000)%Z.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma p9l_alloc_slot_code_P : (code_ok psegs Symbols.Ubsan.s_alloc_slot (alloc_slot_items RGOT_SSP RMLOCK RDEBRUIJN
    RSIZE_CLASSES ralloc_meta_entry RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry
    Symbols.Ubsan.s___stack_chk_fail_local))%Z.
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Lemma p9l_impl_code_P : (code_ok psegs rmalloc_entry (p9_malloc_impl_items Symbols.Ubsan.s____errno_location RMLOCK
    rmmap_entry RNEED_LOCKS rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry
    ralloc_slot_entry renframe_entry))%Z.
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Lemma p9l_unlock_code_P : (code_ok psegs runlock_entry p9_unlock_items)%Z.
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Section P9L. Context {rc : runConstT}.
Lemma p9l_actives : (forall st m, rmrep st m -> u64arr psegs m (RCTX + 80) (actives st))%Z.
Proof. intros st m H. destruct H as (_ & (_ & G & _) & _). exact G. Qed.
Lemma p9l_bouncess : (forall st m, rmrep st m -> u8arr psegs m (RCTX + 880) (bouncess st))%Z.
Proof. intros st m H. destruct H as (_ & (_ & _ & _ & _ & G & _) & _). exact G. Qed.
Lemma p9l_ctxhead : (forall st m, rmrep st m -> rw_cells psegs m RCTX (rctx_head_cells st))%Z.
Proof. intros st m H. destruct H as (_ & (G & _) & _). exact G. Qed.
Lemma p9l_ctxtail : (forall st m, rmrep st m -> rw_cells psegs m (RCTX + 912) (ctx_tail_cells st))%Z.
Proof. intros st m H. destruct H as (_ & (_ & _ & _ & _ & _ & G) & _). exact G. Qed.
Lemma p9l_guard : (forall st m, rmrep st m -> rw_cells psegs m RSSP_GUARD [C8 CAN])%Z.
Proof. intros st m H. destruct H as (_ & _ & (_ & _ & _ & _ & G) & _). exact G. Qed.
Lemma p9l_shadow_wr : (forall st m rid r, rmrep st m -> s_regions st !! rid = Some r -> r_kind r = RKGroup -> wr_at
    psegs m (r_base r) (round_up_pg (r_len r)))%Z.
Proof. intros st m rid r H Hr Hk. destruct H as (_ & _ & _ & _ & _ & S). exact (proj1 (S rid r Hr Hk)). Qed.
Lemma p9l_unmap_seqs : (forall st m, rmrep st m -> u8arr psegs m (RCTX + 848) (unmap_seqs st))%Z.
Proof. intros st m H. destruct H as (_ & (_ & _ & _ & G & _) & _). exact G. Qed.
Lemma p9l_usages : (forall st m, rmrep st m -> u64arr psegs m (RCTX + 464) (usages st))%Z.
Proof. intros st m H. destruct H as (_ & (_ & _ & G & _) & _). exact G. Qed.
Lemma p9l_wf : (forall st m, rmrep st m -> rregions_wf st)%Z.
Proof. intros st m H. exact (proj1 H). Qed.
Lemma p9l_wf_dj : (forall st, rregions_wf st -> forall rid1 r1 rid2 r2, s_regions st !! rid1 = Some r1 -> s_regions st
    !! rid2 = Some r2 -> rid1 <> rid2 -> r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg
    (r_len r2) <= lr_lo r1)%Z.
Proof. intros st H. destruct H as (_ & _ & G & _). exact G. Qed.
End P9L.
End P9_facts_P9a.

Module RF_malloc_small.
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
  HeapMalloc_MallocJoinAndMallocEnf.F_malloc_enf
  HeapMalloc_MallocJoinAndMallocEnf.F_malloc_join
  HeapMalloc_MallocSmallAndMallocCore.F_malloc_small
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  UbsanHeapStateAndMalloc.RMallocKit_A
  UbsanHeapStateAndMalloc.RMalloc_fp.
Import W_Ubsan_P9b.RF_malloc_enf.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface.
Import W_Ubsan_P9b.RF_malloc_entry.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_malloc_join.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma p9l_ZRG_s_bss_p10150 : 0x10000 <= RATP /\ RATP + 0x1000 <= 0x5f7000.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Local Unset Keyed Unification.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma p9l_lock : forall st m, rmrep st m -> rw_cells psegs m RMLOCK [C4 (wz 0)].
Proof. intros st m H. destruct H as (_ & _ & (G & _) & _). exact G. Qed.
Definition rcoarse_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' : word) (F : bvmap 5 word)
  (fc : bv 32)
    (m : mem) (st : mstate) (n sc' : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3,
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3
      a4 a5 a6 a7
                  (pw st (active st sc')) (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                    (Z_to_bv 64 0x16da4) fc None m (seg_rom psegs)
    /\ a0 = wz (sxv (match active st sc' with Some g => m_avail (get_meta_rec st g) | None => 0 end)).

Section COARSE.
Variables (st : mstate) (LB : list block) (m1 : mem) (t : N).
Let st1 := set_tick t st.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR : rmrep st1 m1.
Hypothesis MI : mem_inv psegs m1.
Lemma ractive_ptr_facts sc g : active st sc = Some g -> 0 < conc st1 g /\ conc st1 g + 40 <= ATOP /\ meta_slot st1 g
  /\ (exists b, m_mem (get_meta_rec st g) = Some b)
  /\ 0 <= m_avail (get_meta_rec st g) < 2^32 /\ 0 <= m_freed (get_meta_rec st g) < 2^32
  /\ 0 <= m_last_idx (get_meta_rec st g) + 32 * m_freeable (get_meta_rec st g) + 64 * m_sizeclass (get_meta_rec st g) +
    4096 * m_maplen (get_meta_rec st g) < 2^64.
Proof using rc st LB m1 t MF MR.
  exact (p9_ractive_ptr_facts psegs 0x10000 0x1e000 Symbols.Ubsan.Seg.top rmrep ref_reserved
    UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts st LB m1 t MF MR sc g).
Qed.
Lemma rcoarse_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
  F fc (n sc : Z),
  0 <= sc < 48 -> (sc < 32 -> 0 <= Z.lor sc 1 < 48) ->
  evt psegs (rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n (coarse_sc
    st sc))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4
        a5 a6 a7
               s2 (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16ce8) fc
                 None m1 (seg_rom psegs)).
Proof using rc st LB m1 t MF MR.
  exact (p9_rcoarse_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P) P9_facts_P9a.p9l_ZORD_malloc rmrep
      ref_reserved P9_facts_P9a.p9l_actives P9_facts_P9a.p9l_usages
    UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts st LB m1 t MF MR).
Qed.
End COARSE.
End CANSEC1.
Local Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          let E := fresh "EQ" m' in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:E;
          clear HB; try rename H' into H
        end
    end
  end.

Section CANSEC2.
Context {rc : runConstT}.
Lemma mul_srliw27_sxv k : 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (bv_unsigned (wz (sxv (2 ^ k))) * rDB32)))) 27) = rdbi k.
Proof using .
  exact (p9_mul_srliw27_sxv rDB32 rdbi (fun k => eq_refl) k).
Qed.
Definition rfc_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' nw gw s4v : word) (F : bvmap 5
  word) (fc : bv 32)
   (m : word -> option byte) (G avail k : Z) (prev next memw : word) (freed mword : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m3,
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
                  gw (wz k) s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x16e00) fc None m3 (seg_rom psegs)
    /\ m3 = write_to_mem m (wa (G + 24)) (le4 (wz (avail - 2 ^ k)))
    /\ munch [(G + 24, G + 28)]%Z m m3 /\ wmono psegs m m3 /\ mem_inv psegs m3
    /\ rw_cells psegs m3 (bv_unsigned gw) [C8 prev; C8 next; C8 memw; C4 (wz (avail - 2 ^ k)); C4 (wz freed); C8 (wz
      mword)].

Lemma rfast_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw gw prev
  next memw : word) F fc m
    (G avail k freed mword : Z),
  bv_unsigned gw = G ->
  rw_cells psegs m (bv_unsigned gw) [C8 prev; C8 next; C8 memw; C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  mem_inv psegs m -> (G + 40 <= 0x10000 \/ Symbols.Ubsan.Seg.top <= G) ->
  0 < avail < 2^32 -> 0 <= freed < 2^32 -> 0 <= mword < 2^64 ->
  0 <= k < 32 -> lowbit avail = 2 ^ k ->
  evt psegs (rfc_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' nw gw s4v F fc m G avail k
    prev next memw freed mword)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz (sxv avail)) a1 a2 a3
        a4 a5 a6 a7
               gw (Z_to_bv 64 RDEBRUIJN) s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16da4) fc None m
                 (seg_rom psegs)).
Proof using .
  exact (p9_rfast_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RGOT_SSP RSSP_GUARD 0x10000 0x5f7000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2
      P9_facts_P9a.p9l_impl_code_P)
    P9_facts_P9a.p9l_ZRG_g___stack_chk_guard P9_facts_P9a.p9l_ZRG_s___stack_chk_guard
      P9_facts_P9a.p9l_ZRG_s___malloc_lock P9_facts_P9a.p9l_ZRG_s___malloc_context
    P9_facts_P9a.p9l_ZIMG rDB32 rdbi eq_refl (fun k => eq_refl) W_Ubsan_P9b.RF_malloc_entry.rdebruijn_read
      W_Ubsan_P9b.RF_malloc_entry.rdbi_range RATP
    p9l_ZRG_s_bss_p10150).
Qed.
End CANSEC2.
Local Ltac mem_after_store ::= F_malloc_free.mem_after_store_of_f_malloc_free.

Section CANSEC3.
Context {rc : runConstT}.
Lemma rcore0_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw :
  word) F fc (m : mem),
  evt psegs (fun ms' => exists a1', ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64
    RMLOCK) (wz (sxv 0)) a1' a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16ddc) fc None m
                                        (seg_rom psegs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz (sxv 0)) a1 a2 a3 a4 a5
        a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16da4) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rcore0_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P)).
Qed.
Section FASTCORE.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (o m0 : mem) (st : mstate) (LB : list block) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t
  : N).
Hypothesis HENF : renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Hypothesis MF : RMFACTS st LB.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48.
Hypothesis N0 : 0 <= n.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.
Let st1 := set_tick t st.
Lemma rfast_core_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra' : word) (sc : Z) (g : aptr),
  let mr := get_meta_rec st g in
  let mask := m_avail mr in
  let first := lowbit mask in
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  active st sc = Some g -> 0 < mask -> n + 4 <= 16 * size_class sc ->
  rimplT o (K (upd_meta g (m_set_avail (mask - first)) st1) (Some (g, ctz32 first))) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) (wz (sxv
          mask)) a1 a2 a3 a4 a5 a6 a7
                 (pw st1 (Some g)) (Z_to_bv 64 RDEBRUIJN) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16da4)
                   fc None m1 (seg_rom psegs)).
Proof using rc R K o m0 st LB s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo t HENF MF TP CLO LO
  N0 NT BL. ltac2:(PinC.pin_clear [@rc; @R; @K; @o; @m0; @st; @LB; @s; @Q; @ra; @sp; @gp; @tp; @s5; @s6; @s7; @s8; @s9;
  @s10; @s11; @s0v; @s1v; @s2v; @s3v; @s4v; @F; @fc; @n; @lo; @t; @HENF; @MF; @TP; @CLO; @LO; @N0; @NT; @BL; @MR; @MI;
  @st1; @m1]).
  intros until g. intros mr mask first MR TK UA MI ST FR ERR AUX PE ACT AV NFIT.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  atop_facts.
  pose proof (mf_active _ _ MF) as FA. change (fact_active (strip st)) with (fact_active st) in FA.
  destruct (FA sc g ACT) as (SC48 & GSC & _). change (get_meta_rec st g) with mr in GSC.
  pose proof (mf_gmeta _ _ MF) as FG0.
  assert (AVr : 0 <= mask < 2^32 /\ 0 <= m_freed mr < 2^32 /\ 0 <= m_last_idx mr < 32 /\ 0 <= m_freeable mr < 2 /\ 0 <=
    m_sizeclass mr < 64 /\ 0 <= m_maplen mr < 2^19).
  { change (fact_gmeta (strip st)) with (fact_gmeta st) in FG0.
    destruct (m_mem mr) as [b|] eqn:Hm.
    - specialize (FG0 g b Hm). change (get_meta_rec st g) with mr in FG0. cbv zeta in FG0.
      destruct FG0 as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _). subst mask. clear - A1 A2 A3 A4 A5 A6 GSC SC48. lia.
    - exfalso. destruct (FA sc g ACT) as (_ & _ & NN). apply NN. exact Hm. }
  destruct AVr as (AVr & FRr & LIr & FBr & SCr & MPr).
  destruct (lowbit_facts mask ltac:(lia)) as (k & K32 & LBK). fold first in LBK.
  assert (P2k : 0 < 2 ^ k <= mask).
  { split; [apply Z.pow_pos_nonneg; lia|]. destruct (lowbit_pow2 mask AV) as (k' & _ & E' & LE'). unfold first, lowbit
    in LBK.
    rewrite LBK in E'. rewrite E'. exact LE'. }
  destruct (rfast_slot_ok st LB sc n g k t MF ACT AV ltac:(lia) LBK N0 NFIT) as (b & r & SO & SPANFP & _ & Hmem & Hr).
  fold mr st1 in SO. change (get_meta_rec st g) with mr in Hmem.
  pose proof (mf_ctx _ _ MF) as FC. change (fact_ctx (strip st)) with (fact_ctx st) in FC. destruct FC as (CTR & SEC &
    INI & _).
  assert (MSL : meta_slot st1 g) by (exact (so_mslot _ _ _ _ _ _ SO)).
  pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (MM & G0 & GC & GI1 & GI2 & GDJ & (rid0 & r0 & Hr0 & Hk0 & GR0 &
    GR1)). atop_facts.
  set (G := conc st1 g) in *.
  change (get_meta_rec st1 g) with mr in MM. unfold meta_cells in MM. fold mask in MM. unfold meta_word in MM.
  riprefixT.
  eapply evt_mono.
  { eapply (rfast_walk sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' (Z_to_bv 64 n)
    (pw st1 (Some g))
              (pw st1 (m_prev mr)) (pw st1 (m_next mr)) (pw st1 (m_mem mr)) F fc m1 G mask k (m_freed mr)
              (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)).
    all: lazymatch goal with
         | |- rw_cells _ _ (bv_unsigned (pw _ _)) _ => unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia;
           exact MM
         | |- mem_inv _ _ => exact MI
         | |- bv_unsigned (pw _ _) = _ => unfold pw; cbn [oconc]; fold G; apply wz_unsigned; lia
         | |- _ => idtac end.
    all: try lia. all: try assumption. }
  intros ms' PO. cbv beta in PO. unfold rfc_post in PO.
  destruct PO as (v0 & v1 & v2 & v3 & m3 & -> & E3 & MU & WM & MI' & MM').
  pose proof (ctz32_pow2 k ltac:(lia)) as CTZ.
  replace (ctz32 first) with k by (rewrite LBK; symmetry; exact CTZ).
  replace (mask - first) with (mask - 2 ^ k) by (rewrite LBK; reflexivity).
  set (st2 := upd_meta g (m_set_avail (mask - 2 ^ k)) st1) in *.
  change (pw st1 (Some g)) with (pw st2 (Some g)).
  assert (RB0 : forall rid r1, (s_regions st1) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1)
    <= ATOP).
  { intros rid r1 H1. pose proof (rregion_facts st1 m1 rid r1 MR H1) as (X1 & _ & X2 & _). atop_facts. lia. }
  assert (RB : forall rid r1, (s_regions st1) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1)
    <= 2^64).
  { intros rid r1 H1. pose proof (RB0 rid r1 H1). lia. }
  eapply (HENF st2 g b r k m3 s errv).
  - rewrite E3. unfold st2. apply rmrep_meta_set_avail; [exact MR| exact MSL| lia].
  - apply ticks_ok_upd_meta. exact TK.
  - eapply unk_agree_munch; [| exact MU | |].
    + eapply unk_agree_ext; [exact UA| reflexivity| intros; reflexivity| reflexivity].
    + intros rid r1 H1 K1. change (s_regions st2) with (s_regions st1) in H1.
      pose proof (GDJ rid r1 H1 K1). pose proof (RB0 rid r1 H1). cbn. lia.
    + intros rid r1 H1. exact (RB rid r1 H1).
  - exact MI'.
  - eapply stk_transport; [exact ST| exact MU| exact WM|]. cbn. lia.
  - eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. cbn. lia.
  - eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. subst tp. unfold RATP. rewrite unsigned_lit by lia.
    cbn. lia.
  - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    unfold RAUXV_CELL. constructor; [cbn; lia|]. constructor.
  - eapply rpres_except_munch_frame; [| exact MU| exact WM|].
    + eapply rpres_except_mono; [exact PE|]. intros a Ha. eapply rmalloc_fp_mono; [|exact Ha].
      intros rid r1 H1. exists r1. repeat split; auto. lia.
    + intros x Hx NC. cbn. split; [|exact I].
      intros HX. apply NC. left. right. right. right. exists rid0, r0. split; [exact Hr0|]. split; [exact Hk0|]. lia.
  - intros a Ha. right. right. left. apply SPANFP.
    replace (get_stride (get_meta_rec st2 g)) with (get_stride mr) in Ha; [exact Ha|].
    unfold st2. rewrite get_meta_rec_upd_same. reflexivity.
  - exact CTR.
  - exact SO.
  - intros [X|X]; [exfalso; lia|]. exfalso. change (s_regions st1) with (s_regions st) in Hr. rewrite X in Hr. rewrite
    lookup_empty in Hr. discriminate.
  - apply mrel_same; reflexivity.
  - exact BL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
End FASTCORE.
Section ASCALL.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (bail : Malloc.M R) (o m0 : mem) (st : mstate) (LB : list
  block) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t
  : N).
Variables (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop) (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop).
Hypothesis RAS : ralloc_slot_stmt as_pre as_inv.
Hypothesis HENF : renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Hypothesis HFAIL : rfail_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc lo.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR0 : rmrep st m0.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48 - RAS_STACK 0.
Hypothesis N0 : 0 <= n < 2^32.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.
Let st1 := set_tick t st.
Lemma ras_call_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2r t3 t4 t5 t6 ra' : word) (sc : Z),
  as_pre st st1 sc n FUEL ->
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  0 <= sc < 48 ->
  rimplT o (alloc_slot full_lay FUEL st1 sc n
             (fun st2 idx => if idx <? 0 then K st2 None
                             else match active st2 sc with
                                  | Some gp => K st2 (Some (gp, idx))
                                  | None => SVis (EUndef UBadPtr) (fun _ => bail)
                                  end) bail) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3
          a4 a5 a6 a7
                 s2r (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16ddc)
                   fc None m1 (seg_rom psegs)).
Proof using rc R K bail o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo t as_pre as_inv RAS
  HENF HFAIL MR0 TP CLO LO NT BL.
  exact (p9_ras_call_implT psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_context
      P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_malloc rmrep P9_facts_P9a.p9l_actives
    p9l_lock RATP p9l_ZRG_s_bss_p10150 (@rimplT _) rpres_except rauxv_ok rmalloc_fp RAS_STACK
    (@rimplT_from_evt _) RAllocSlot_iface.RAS_STACK_ge RAllocSlot_iface.RAS_STACK_mono
      UbsanHeapStateAndMalloc.RMalloc_fp.rregion_facts
    RMallocTree.rauxv_ok_weaken RF_malloc_join.rframe_after_call RF_malloc_join.rauxv_ok_malloc_fp
    RMallocTree.rpres_except_trans RMallocTree.rpres_except_mono RF_malloc_join.rmalloc_fp_sp_mono
    RF_malloc_join.rmalloc_fp_st_mono UbsanHeapStateAndMalloc.RMalloc_fp.rmalloc_fp_mono
    (p9_unlock_walk psegs runlock_entry RMLOCK (proj1 P9_facts_P9a.p9l_unlock_code_P) (proj2
      P9_facts_P9a.p9l_unlock_code_P)) K bail o m0 st s Q
    ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo t as_pre as_inv RAS HENF HFAIL MR0 TP CLO LO NT
    BL).
Qed.
End ASCALL.
Section SMALL.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (bail : Malloc.M R) (o m0 : mem) (st : mstate) (LB : list
  block) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t
  : N).
Variables (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop) (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop).
Hypothesis RAS : ralloc_slot_stmt as_pre as_inv.
Hypothesis HENF : renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Hypothesis HFAIL : rfail_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc lo.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR0 : rmrep st m0.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48 - RAS_STACK 0.
Hypothesis N0 : 0 <= n < 2^32.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.
Let st1 := set_tick t st.
Lemma rmalloc_small_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2r t3 t4 t5 t6 ra' : word) (sc : Z),
  sc = size_to_class n -> 0 <= sc < 48 -> n + 4 <= 16 * size_class sc ->
  (forall sc', 0 <= sc' < 48 -> n + 4 <= 16 * size_class sc' -> as_pre st st1 sc' n FUEL) ->
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  rimplT o (malloc_small_ctrl full_lay st1 n K bail) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3
          a4 a5 a6 a7
                 s2r (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16ce8)
                   fc None m1 (seg_rom psegs)).
Proof using rc R K bail o m0 st LB s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo t as_pre as_inv
  RAS HENF HFAIL MF MR0 TP CLO LO N0 NT BL. ltac2:(PinC.pin_clear [@rc; @R; @K; @bail; @o; @m0; @st; @LB; @s; @Q; @ra;
  @sp; @gp; @tp; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @s0v; @s1v; @s2v; @s3v; @s4v; @F; @fc; @n; @lo; @t; @as_pre;
  @as_inv; @RAS; @HENF; @HFAIL; @MF; @MR0; @TP; @CLO; @LO; @N0; @NT; @BL; @MR; @MI; @st1; @m1]).
  intros until sc. intros SCE SC48 NFIT ASP MR TK UA MI ST FR ERR AUX PE.
  pose proof (RAS_STACK_ge 0) as ASG. unfold st1 in *.
  rewrite malloc_small_ctrl_eq. rewrite <- SCE. change (coarse_sc (set_tick t st) sc) with (coarse_sc st sc). cbv zeta.
  pose proof (coarse_sc_cases st sc SC48) as CC.
  assert (SC48' : 0 <= coarse_sc st sc < 48) by (destruct CC as [-> | (-> & H4 & EV)]; [lia| apply lor1_range; lia]).
  assert (NFIT' : n + 4 <= 16 * size_class (coarse_sc st sc)).
  { destruct CC as [-> | (E & H4 & EV)]; [lia|]. rewrite E. pose proof (size_class_lor1 sc H4 EV). lia. }
  set (sc' := coarse_sc st sc) in *.
  change (active (set_tick t st) sc') with (active st sc').
  riprefixT. eapply evt_cut.
  { eapply (rcoarse_walk st LB m1 t MF MR); [exact SC48| intros; apply lor1_range; lia]. }
  fold sc'. intros ms' (a0' & a1' & a2' & a3' & -> & HA0).
  change (active (set_tick t st) sc') with (active st sc') in HA0 |- *.
  destruct (active st sc') as [g|] eqn:ACT'.
  - cbn iota. change (get_meta_rec (set_tick t st) g) with (get_meta_rec st g) in HA0 |- *. subst a0'.
    destruct (Z.eq_dec (m_avail (get_meta_rec st g)) 0) as [AZ|ANZ].
    +
      rewrite AZ, lowbit_0. cbn.
      eapply evt_cut. { apply rcore0_walk. }
      intros ms'' (a1'' & ->). apply evt_done.
      eapply ras_call_implT; try eassumption; try lia. apply ASP; [exact SC48'| exact NFIT'].
    +
      apply evt_done.
      destruct (ractive_ptr_facts st LB m1 t MF MR sc' g ACT') as (_ & _ & _ & _ & AVr & _).
      destruct (lowbit_facts (m_avail (get_meta_rec st g)) ltac:(lia)) as (k & K32 & LBK).
      assert (P2 : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
      replace (lowbit (m_avail (get_meta_rec st g)) =? 0) with false by (rewrite LBK; symmetry; apply Z.eqb_neq; lia).
      cbn [negb]. cbv iota.
      change (pw (set_tick t st) (Some g)) with (pw (set_tick t st) (Some g)).
      eapply rfast_core_implT; try eassumption; try lia.
  - cbn iota. subst a0'.
    eapply evt_cut. { change (pw (set_tick t st) None) with (pw (set_tick t st) (@None aptr)). apply rcore0_walk. }
    intros ms'' (a1'' & ->). apply evt_done.
    eapply ras_call_implT; try eassumption; try lia. apply ASP; [exact SC48'| exact NFIT'].
Qed.
End SMALL.
End CANSEC3.
End RF_malloc_small.

Module RASlot_W2.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW0.ASlot_W2
  HeapAllocSlot_SlotW0.ASlot_W3
  HeapAllocSlot_SlotW0.ASlot_W4
  HeapAllocSlot_SlotW0.ASlot_W5
  HeapAllocSlot_SlotW0.ASlot_W6
  HeapAllocSlot_SlotW0.ASlot_W7
  HeapAllocSlot_SlotW0.ASlot_W8
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp.
Import W_Ubsan_P9b.RF_malloc_entry.
Import RF_malloc_small.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3.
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
Definition rta_frame (junk : list byte) (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) : list cell :=
  [CB 48 junk; C8 CAN; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].

Section FIN.
Variables (st : mstate) (m : mem) (g : aptr) (mask : Z) (lo : Z).
Let G := conc st g.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis MASK : 0 < mask < 2^32.
Hypothesis CLO : ATOP <= lo.
Lemma rfin_walk :
  forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 gw : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc junk,
  bv_unsigned gw = G ->
  rw_cells psegs m (bv_unsigned sp + -144) (rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk psegs m lo (bv_unsigned sp + -144) -> lo <= bv_unsigned sp - 144 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' a3' : word) m' k,
      0 <= k < 32 /\ lowbit mask = 2 ^ k /\
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz k) a1' a2' a3' a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11
        t3 t4 t5 t6)
              F (ret_pc rav) fc None m' (seg_rom psegs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ rmrep (upd_meta g (m_set_avail (mask - lowbit mask)) st) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 gw (wz (sxv mask)) a2 a3 a4 a5 a6 a7 s2 s3
      (Z_to_bv 64 RSSP_GUARD) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1a0) fc None m (seg_rom psegs)).
Proof using rc st m g mask lo MR MSL MASK CLO.
  exact (p9_rfin_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_g___stack_chk_guard
      P9_facts_P9a.p9l_ZRG_s___stack_chk_guard P9_facts_P9a.p9l_ZRG_s___malloc_lock
    P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG rmrep rDB32 rdbi eq_refl P9_facts_P9a.p9l_guard
      RMallocRep.rmrep_transport_high
    RMallocKit_B.rmrep_put_meta_frame UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts
      W_Ubsan_P9b.RF_malloc_entry.rdebruijn_read
    W_Ubsan_P9b.RF_malloc_entry.rdbi_range RF_malloc_small.mul_srliw27_sxv st m g mask lo MR MSL MASK CLO).
Qed.
End FIN.
End CANSEC1.
End RASlot_W2.

Module RASlot_W11.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W11.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3.
Import RASlot_W2.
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
Lemma p9l_pgsz : forall st m, rmrep st m -> rw_cells psegs m RPAGE_SIZE [C8 (wz 4096)].
Proof. intros st m H. destruct H as (_ & _ & (_ & _ & G & _) & _). exact G. Qed.
Definition rsmall_cnt_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RSMALL_CNT 27 with Some bs => bs | None => [] end).

Definition rmed_cnt_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RMED_CNT 4 with Some bs => bs | None => [] end).

Lemma rsmall_cnt_ro : forall m, mem_inv psegs m -> ro_cells psegs m RSMALL_CNT [CB 27 rsmall_cnt_bytes].
Proof using . ltac2:(PinC.pin_clear [@m]). intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute;
  reflexivity | unfold RSMALL_CNT; lia | unfold RSMALL_CNT; cbn; lia]. Qed.
Lemma rmed_cnt_ro : forall m, mem_inv psegs m -> ro_cells psegs m RMED_CNT [CB 4 rmed_cnt_bytes].
Proof using . ltac2:(PinC.pin_clear [@m]). intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute;
  reflexivity | unfold RMED_CNT; lia | unfold RMED_CNT; cbn; lia]. Qed.
Lemma rsmall_cnt_read : forall m sc i, mem_inv psegs m -> 0 <= sc < 9 -> 0 <= i < 3 ->
  ov_read_bytes psegs m (wa (RSMALL_CNT + 3 * sc + i)) 1 = Some [b8 (small_cnt sc i)].
Proof using . ltac2:(PinC.pin_clear [@m; @sc]).
  intros m sc i MI Hsc Hi.
  destruct (rsmall_cnt_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  replace (RSMALL_CNT + 3 * sc + i) with (RSMALL_CNT + (3 * sc + i)) by lia.
  rewrite (bytes_at_read psegs m RSMALL_CNT rsmall_cnt_bytes (3 * sc + i) 1 B) by (cbn; lia).
  assert (Hs : exists n, sc = Z.of_nat n /\ (n < 9)%nat) by (exists (Z.to_nat sc); lia). destruct Hs as (n & -> & Hn).
  assert (Hi' : exists k, i = Z.of_nat k /\ (k < 3)%nat) by (exists (Z.to_nat i); lia). destruct Hi' as (k & -> & Hk).
  replace (Z.to_nat (3 * Z.of_nat n + Z.of_nat k)) with (3 * n + k)%nat by lia.
  unfold small_cnt. rewrite !Nat2Z.id.
  Ltac solve_bytes := vm_compute; f_equal; repeat first [ reflexivity | apply f_equal2; [apply bv_eq; reflexivity|] ].
  do 9 (destruct n as [|n]; [do 3 (destruct k as [|k]; [solve_bytes|]); lia |]). lia.
Qed.
Lemma rmed_cnt_read : forall m i, mem_inv psegs m -> 0 <= i < 4 ->
  ov_read_bytes psegs m (wa (RMED_CNT + i)) 1 = Some [b8 (med_cnt i)].
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros m i MI Hi.
  destruct (rmed_cnt_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite (bytes_at_read psegs m RMED_CNT rmed_cnt_bytes i 1 B) by (cbn; lia).
  assert (C : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
  destruct C as [->|[->|[->| ->]]]; (vm_compute; f_equal; f_equal; apply bv_eq; reflexivity).
Qed.
Section HALVE.
Variables (usage size : Z).
Hypothesis UR : 0 <= usage < 2^60.
Hypothesis SZ : 16 <= size < 2^18.
Definition rcnt_regs (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (wz usage) (wz 4096) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz size) s9 s10 s11 t3 t4 t5
    t6.

End HALVE.
Section COUNT.
Variables (st : mstate) (m : mem) (sc : Z).
Hypothesis MR : rmrep st m.
Hypothesis SC : 0 <= sc < 48.
Hypothesis UR : 0 <= usage st sc < 2^60.
Let u := usage st sc.
Let size := size_class sc * UNIT.
Let cnt0 := if sc <? 9 then small_cnt_pick sc u else halve_big 8%nat (halve_even 8%nat (med_cnt (Z.land sc 3)) u) size.
Lemma rcnt0_range : 0 <= cnt0 <= 32.
Proof using st sc SC.
  exact (p9_rcnt0_range st sc SC).
Qed.
Lemma rcount_walk :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11 t3 t4 t5 t6 x1 gmw rqw : word) Fr fc,
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' a3' a4',
      ms' = MS (rcnt_regs u size x1 sp gp tp t0 t1 t2 (Z_to_bv 64 sc) gmw a2' a3' a4' a5 a6 a7 rqw (wz cnt0) (Z_to_bv 64
        RSSP_GUARD) s5 (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5
        t6)
              Fr (Z_to_bv 64 0x170f0) fc None m (seg_rom psegs))
    (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 sc) gmw a0 a1 a2 a3 a4 a5 a6 a7 rqw (Z_to_bv 64 (sc * 2)) (Z_to_bv 64
      RSSP_GUARD) s5 (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc))
             (wz (size_class sc)) (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p204) fc None m (seg_rom psegs)).
Proof using rc st m sc MR SC UR.
  exact (p9_rcount_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZORD_alloc_slot rmrep RMallocKit_B.rmrep_usage_read
      p9l_pgsz rsmall_cnt_read rmed_cnt_read
    st m sc MR SC UR).
Qed.
End COUNT.
Section CNT2.
Variables (u size cnt0 : Z).
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis C0 : 0 <= cnt0 <= 32.
Let cnt1 := if (cnt0 =? 1) && (size * cnt0 + UNIT <=? PGSZ / 2) then 2 else cnt0.
Let big := PGSZ / 2 <? size * cnt1 + UNIT.
Lemma rcnt2_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc m,
  mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rcnt_regs u size ra sp gp tp t0 t1 t2 s0 s1 (wz (size + 16)) (wz 2048) (wz (size * cnt1)) (wz (size *
        cnt1 + 16)) a6 a7 s2 (wz cnt1) s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (if big then Symbols.Ubsan.s_alloc_slot_p2cc else Symbols.Ubsan.s_alloc_slot_p310)) fc None
                m (seg_rom psegs))
    (MS (rcnt_regs u size ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 (wz cnt0) s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 0x170f0) fc None m (seg_rom psegs)).
Proof using u size cnt0 SZ C0.
  exact (p9_rcnt2_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) u size cnt0 SZ C0).
Qed.
End CNT2.
End CANSEC1.
End RASlot_W11.

Module RASlot_W4.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW0.ASlot_W2
  HeapAllocSlot_SlotW0.ASlot_W3
  HeapAllocSlot_SlotW0.ASlot_W4
  HeapAllocSlot_SlotW0.ASlot_W5
  HeapAllocSlot_SlotW0.ASlot_W6
  HeapAllocSlot_SlotW0.ASlot_W7
  HeapAllocSlot_SlotW0.ASlot_W8
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp.
Import W_Ubsan_P9b.RF_malloc_entry.
Import RF_malloc_small.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3.
Import RASlot_W2.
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
Lemma p9l_got : forall st m, rmrep st m -> rw_cells psegs m RGOT_SSP [C8 (wz RSSP_GUARD)].
Proof. intros st m H. destruct H as (_ & _ & (_ & _ & _ & G & _) & _). exact G. Qed.
Section ENTRY.
Variables (st : mstate) (m : mem) (sc : Z) (lo : Z).
Hypothesis MR : rmrep st m.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CLO : ATOP <= lo.
Hypothesis AMS : forall g, active st sc = Some g -> meta_slot st g.
Lemma ras_entry_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  a0 = Z_to_bv 64 sc ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 144 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' : word) m' junk,
      ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 CAN a1' (pw st (active st
        sc)) a3 a4 a5 a6 a7
                   a1 s3 (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX + 80 + 8 * sc)) (Z_to_bv 64 RMLOCK) (Z_to_bv 64
                     (RMLOCK + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (match active st sc with None => Symbols.Ubsan.s_alloc_slot_p1e0 | Some _ => 0x16eb0 end))
                fc None m' (seg_rom psegs)
      /\ rw_cells psegs m' (bv_unsigned sp + -144) (rta_frame junk s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ stk psegs m' lo (bv_unsigned sp + -144)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep st m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs)).
Proof using rc st m sc lo MR SC CLO AMS.
  exact (p9_ras_entry_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_g___stack_chk_guard
      P9_facts_P9a.p9l_ZRG_s___stack_chk_guard P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    P9_facts_P9a.p9l_guard p9l_got RMallocRep.rmrep_transport_high RMallocKit_B.rmrep_active_read
      RMallocKit_B.rmeta_slot_bounds st
    m sc lo MR SC CLO AMS).
Qed.
End ENTRY.
Section T1.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis AVR : 0 <= m_avail mr < 2^32.
Hypothesis FRR : 0 <= m_freed mr < 2^32.
Definition rt1_regs (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX +
    80 + 8 * sc))
      (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6.

Lemma rt1_fin_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr <> 0 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) (wz (sxv (m_avail mr))) (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2
        s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1a0) fc None m (seg_rom psegs))
    (MS (rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x16eb0) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL AVR.
  exact (p9_rt1_fin_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)
      rmrep
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk st m g sc MR MSL AVR).
Qed.
Lemma rt1_deq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr = 0 -> m_freed mr = 0 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) (wz 0) (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9
        s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x16ed4) fc None m (seg_rom psegs))
    (MS (rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x16eb0) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL.
  exact (p9_rt1_deq_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)
      rmrep
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk st m g sc MR MSL).
Qed.
Lemma rt1_next_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr = 0 -> m_freed mr <> 0 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
      ms' = MS (rt1_regs ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) (wz (sxv (m_freed mr))) (Z_to_bv 64 G) a3 a4 a5 a6
        a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pc8) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (set_active sc (m_next mr) st) m')
    (MS (rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x16eb0) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL SC FRR.
  exact (p9_rt1_next_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    P9_facts_P9a.p9l_actives RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocRep.rmrep_set_active st m
      g sc MR
    MSL SC FRR).
Qed.
End T1.
Section DEQ.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis HA : active st sc = Some g.
Hypothesis AV0 : m_avail mr = 0.
Hypothesis FR0 : m_freed mr = 0.
Lemma rdeq_self_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_next mr = Some g -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (wz 0) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5
        t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1e0) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8); (G, G + 40)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs
        m'
      /\ rmrep (put_meta g (clr mr) (set_active sc None st)) m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3
      t4 t5 t6)
        F (Z_to_bv 64 0x16ed4) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL SC.
  exact (p9_rdeq_self_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    P9_facts_P9a.p9l_actives RMallocKit_B.rmrep_active_read RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk
    RMallocRep.rmrep_set_active RMallocKit_B.rmrep_put_meta_frame st m g sc MR MSL SC).
Qed.
Lemma rdeq_other_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (nx pv : aptr),
  m_next mr = Some nx -> m_prev mr = Some pv -> nx <> g -> pv <> g -> meta_slot st nx -> meta_slot st pv ->
  mem_inv psegs m ->
  let st1 := put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st in
  let st2 := put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1 in
  let st3 := set_active sc (Some nx) st2 in
  let st4 := put_meta g (clr mr) st3 in
  evt psegs (fun ms' => exists (a1' : word) m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st nx)) a1' (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8
        s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pc8) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8); (G, G + 40); (conc st pv, conc st pv + 40); (conc st nx,
        conc st nx + 40)]%Z m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep st4 m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3
      t4 t5 t6)
        F (Z_to_bv 64 0x16ed4) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL SC HA.
  exact (p9_rdeq_other_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    P9_facts_P9a.p9l_actives RMallocKit_B.rmrep_active_read RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk
    RMallocRep.rmrep_set_active RMallocKit_B.rmrep_put_meta_frame RMallocKit_A3.rconc_meta_inj st m g sc MR MSL SC HA).
Qed.
End DEQ.
Section M.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let f := m_freed mr.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis FRR : 0 <= f < 2^32.
Hypothesis MW : mw_ok mr.
Lemma rm_act_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  full_skip st g = false -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' : word),
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1' a2' (wz (sxv f)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8
        s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pf4) fc None m (seg_rom psegs))
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pc8) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL FRR MW.
  exact (p9_rm_act_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)
      rmrep
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk st m g sc MR MSL FRR MW).
Qed.
Lemma rm_skip_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (mn : aptr),
  full_skip st g = true -> m_next mr = Some mn -> meta_slot st mn ->
  0 <= m_freed (get_meta_rec st mn) < 2^32 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' : word) m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st mn)) a1' a2' (wz (sxv (m_freed (get_meta_rec st
        mn)))) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pf4) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (set_active sc (Some mn) st) m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pc8) fc None m (seg_rom psegs)).
Proof using rc st m g sc MR MSL SC FRR MW.
  exact (p9_rm_skip_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    P9_facts_P9a.p9l_actives RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocRep.rmrep_set_active st m
      g sc MR
    MSL SC FRR MW).
Qed.
End M.
End CANSEC1.
End RASlot_W4.

Module RASlot_W12.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW13AndSlotW12.ASlot_W12.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp.
Import W_Ubsan_P9b.RF_malloc_entry.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3.
Import RASlot_W2.
Import RASlot_W4.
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
Section AG1.
Variables (sc : Z).
Hypothesis SC : 0 <= sc < 48.
Lemma rag_entry_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs sc (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1f8) sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (RSIZE_CLASSES
        + sc * 2)) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (sc * 2))
                   (wz (size_class sc)) (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 ralloc_meta_entry) fc None m (seg_rom psegs))
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1e0) fc None m (seg_rom psegs)).
Proof using sc SC.
  exact (p9_rag_entry_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) RMallocRep.rsize_classes_read
      sc SC).
Qed.
End AG1.
Lemma rag_ret_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m (gm
    : Z),
  0 <= gm < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 gm) (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
        s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (if gm =? 0 then 0x176ac else Symbols.Ubsan.s_alloc_slot_p204)) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 gm) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1f8) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rag_ret_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)).
Qed.
Section STC.
Variables (szc cnt : Z).
Hypothesis SZC : 1 <= szc <= 8191.
Hypothesis CR : 1 <= cnt <= 32.
Hypothesis SMALL : szc * 16 * cnt + 16 <= 2048.
Let n' := szc * 16 * cnt + 12.
Let j := size_to_class n'.
Lemma rnest_call_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc m,
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' a3' a4',
      ms' = MS (mkR (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p3e0) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2' a3'
        a4' a5 a6 a7 (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (wz (szc * 16 * cnt)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64
      RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p310) fc None m (seg_rom psegs)).
Proof using szc cnt SZC CR SMALL.
  exact (p9_rnest_call_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) rDB32 rdbi eq_refl
      W_Ubsan_P9b.RF_malloc_entry.rdebruijn_read
    W_Ubsan_P9b.RF_malloc_entry.rdbi_range RMallocRep.rsize_classes_read rclz_v4 rclz_pow (fun x => eq_refl) (fun x =>
      eq_refl)
    W_Ubsan_P9b.RF_malloc_entry.rclz_pow_eq W_Ubsan_P9b.RF_malloc_entry.mul_srliw27 szc cnt SZC CR SMALL).
Qed.
End STC.
Lemma rnest_ret_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m
    (idx : Z),
  -1 <= idx < 32 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
        t4 t5 t6)
              F (Z_to_bv 64 (if idx =? -1 then Symbols.Ubsan.s_alloc_slot_p458 else Symbols.Ubsan.s_alloc_slot_p3e4)) fc
                None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p3e0) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rnest_ret_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)).
Qed.
End CANSEC1.
End RASlot_W12.

Module RASlot_W13.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW13AndSlotW12.ASlot_W13
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W14.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RASlot_W2.
Import RASlot_W4.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma p9l_enframe_code_P : code_ok psegs renframe_entry (p9_enframe_items RSIZE_CLASSES).
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Section CANSEC1.
Context {rc : runConstT}.
Section ENF.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx j : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P := B + 16 + stride * idx.
Let N := UNIT * size_class j - IB.
Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis J : 0 <= j < 48.
Hypothesis HA : active st j = Some g.
Hypothesis MSL : meta_slot st g.
Hypothesis MW : mw_ok mr.
Hypothesis SCg : m_sizeclass mr = j.
Hypothesis STR : stride = UNIT * size_class j.
Hypothesis SO : slot_ok st g b r idx N.
Hypothesis TK : ticks_ok st.
Lemma rnenf_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc,
  0 <= c_mmap_counter (ctx st) < 2^32 -> mem_inv psegs m1 ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) m',
      ms' = MS (mkR (Z_to_bv 64 0x1725c) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 P) a1' a2' a3' a4' a5' a6' a7'
                   (Z_to_bv 64 (RSIZE_CLASSES + j * 2)) s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 (Z_to_bv 64 RSIZE_CLASSES)
                     s10 s11 t3' t4' t5' t6')
              F (Z_to_bv 64 0x1725c) fc None m' (seg_rom psegs)
      /\ munch [(P - 3, P)]%Z m1 m' /\ wmono psegs m1 m' /\ mem_inv psegs m'
      /\ rmrep (enf0_st st g b idx) m' /\ ticks_ok (enf0_st st g b idx))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 j) s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p3e4) fc None m1 (seg_rom psegs)).
Proof using rc st m1 o g b r idx j MR UA J HA MSL MW SCg STR SO TK.
  exact (p9_rnenf_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock P9_facts_P9a.p9l_ZORD_alloc_slot
      rmrep rctx_head_cells P9_facts_P9a.p9l_ctxhead
    (fun st => eq_refl) RMallocKit_B.rmrep_active_read UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts
      RMallocRep.rsize_classes_read
    (p9_renframe_walk psegs renframe_entry RSIZE_CLASSES (proj1 p9l_enframe_code_P) (proj2 p9l_enframe_code_P)
      RMallocRep.rsize_classes_read)
    UbsanHeapStateAndMalloc.RMalloc_fp.renframe_mrep UbsanHeapStateAndMalloc.RMalloc_fp.rslot_facts st m1 o g b r idx j
      MR UA J HA MSL MW SCg STR SO TK).
Qed.
Lemma renfD_walk :
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (mt : aptr)
    (cnt : Z) mC,
  meta_slot st mt -> mw_ok (get_meta_rec st mt) -> 1 <= cnt <= 32 ->
  rmrep (enf0_st st g b idx) mC -> ticks_ok (enf0_st st g b idx) -> mem_inv psegs mC ->
  evt psegs (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st mt)) (Z_to_bv 64 P) (Z_to_bv 64 (cnt + 1)) (Z_to_bv 64
        (P + 12)) a3 a4 a5 a6 a7
                   s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x17284) fc None m' (seg_rom psegs)
      /\ munch [(conc st mt, conc st mt + 40); (P - 3, P - 2)]%Z mC m' /\ wmono psegs mC m' /\ mem_inv psegs m'
      /\ rmrep (wr8 (fst b, snd b + (16 + stride * idx) + -3) (Z.lor (Z.land idx 31) 192)
                 (put_meta mt (m_set_maplen 0 (get_meta_rec st mt)) (enf0_st st g b idx))) m'
      /\ ticks_ok (wr8 (fst b, snd b + (16 + stride * idx) + -3) (Z.lor (Z.land idx 31) 192)
                 (put_meta mt (m_set_maplen 0 (get_meta_rec st mt)) (enf0_st st g b idx))))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st mt)) (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1725c) fc None mC (seg_rom psegs)).
Proof using rc st m1 g b r idx j MR J SO TK.
  exact (p9_renfD_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local 0x10000
    0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2
      P9_facts_P9a.p9l_alloc_slot_code_P)
    rmrep P9_facts_P9a.p9l_shadow_wr RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk
      RMallocKit_B.rmrep_put_meta_frame
    UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts UbsanHeapStateAndMalloc.RMalloc_fp.rregion_facts
      RMallocRep.rmrep_shadow_read RMallocRep.rmrep_wr8 st m1 g b
    r idx j MR SO TK).
Qed.
Lemma rzero_loop_walk : forall k (i szc cnt : Z) stz mC0 mC
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  Z.of_nat k = cnt + 1 - i -> 0 <= i <= cnt -> 1 <= szc -> 0 <= cnt < 4096 -> 16 + 16 * szc * cnt <= stride ->
  s_regions stz = s_regions st -> s_groups stz = s_groups st ->
  rmrep stz mC -> ticks_ok stz -> mem_inv psegs mC ->
  munch [(P + 12, P + 12 + 16 * szc * cnt + 1)]%Z mC0 mC -> wmono psegs mC0 mC ->
  evt psegs (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 (cnt - 1)) a3 a4 a5 a6 a7
                   s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 (Z_to_bv 64 (16 * szc)) (Z_to_bv 64 cnt) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x17554) fc None m' (seg_rom psegs)
      /\ munch [(P + 12, P + 12 + 16 * szc * cnt + 1)]%Z mC0 m' /\ wmono psegs mC0 m' /\ mem_inv psegs m'
      /\ rmrep (zero_hdrs (pp st g b idx) (16 * szc) i k stz) m' /\ ticks_ok (zero_hdrs (pp st g b idx) (16 * szc) i k
        stz)
      /\ s_regions (zero_hdrs (pp st g b idx) (16 * szc) i k stz) = s_regions st /\ s_groups (zero_hdrs (pp st g b idx)
        (16 * szc) i k stz) = s_groups st
      /\ (forall x, (forall j, i <= j <= cnt -> bv_unsigned x <> P + 12 + 16 * szc * j) -> m' x = mC x))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (cnt + 1 - i)) (Z_to_bv 64 (P + 12 + 16 * szc * i)) a3 a4 a5 a6
      a7
             s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 (Z_to_bv 64 (16 * szc)) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x17284) fc None mC (seg_rom psegs)).
Proof using rc st m1 g b r idx j MR SO.
  exact (p9_rzero_loop_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local 0x10000
    0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2
      P9_facts_P9a.p9l_alloc_slot_code_P)
    rmrep rregions_wf P9_facts_P9a.p9l_wf P9_facts_P9a.p9l_shadow_wr UbsanHeapStateAndMalloc.RMalloc_fp.rregion_facts
      RMallocRep.rgroup_conc
      RMallocRep.rmrep_wr8 st m1
    g b r idx j MR SO).
Qed.
End ENF.
End CANSEC1.
End RASlot_W13.

Module RASlot_W14.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW0.ASlot_W3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W14.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RASlot_W2.
Import RASlot_W4.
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
Section TAIL.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr) (r : region).
Let G := conc stT mt.
Let P := conc stT p.
Let AV := mask_upto ai.
Let FR := mask_upto (cnt - 1) - mask_upto ai.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml < 2^52.
Hypothesis MST : meta_slot stT mt.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis Hr : (s_regions stT) !! (fst p) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis P0 : 0 <= snd p.
Hypothesis P16 : snd p mod 16 = 0.
Hypothesis PEND : snd p + 16 <= round_up_pg (r_len r).
Hypothesis GNONE : (s_groups stT) !! p = None.
Hypothesis NOGRP : forall b' gh, (s_groups stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <=
  snd b'.
Hypothesis OLD12 : forall o v t, snd p <= o < snd p + 12 ->
  (r_cells (get_shadow stT (fst p))) !! o = Some (v, t) -> (t < s_tick stT)%N.
Hypothesis UR : 0 <= usage stT sc < 2^60.
Hypothesis ACT : active stT sc = None.
Hypothesis TK : ticks_ok stT.
Definition rtailW : list (Z * Z) :=
  [(RCTX + 464 + 8 * sc, RCTX + 464 + 8 * sc + 8); (G, G + 40); (P, P + 9); (RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc +
    8)]%Z.

Lemma rtail_walk :
  forall (ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s8 s10 s11 t3 t4 t5 t6 : word) F fc mC,
  rmrep stT mC -> mem_inv psegs mC ->
  evt psegs (fun ms' => exists (s0' a1' a2' a3' a4' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0' (Z_to_bv 64 G) (Z_to_bv 64 0) a1' a2' a3' a4' a5 a6 a7
                   s2 s3 s4 (Z_to_bv 64 (RCTX + 80 + 8 * sc)) s6 (Z_to_bv 64 (RMLOCK + 8 * sc)) s8 (Z_to_bv 64 cnt) s10
                     s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x176ac) fc None m' (seg_rom psegs)
      /\ munch rtailW mC m' /\ wmono psegs mC m' /\ mem_inv psegs m'
      /\ rmrep (stFin stT sc cnt ai ml mt p) m' /\ ticks_ok (stFin stT sc cnt ai ml mt p))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G) (Z_to_bv 64 P) (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 ai)
      a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 (RCTX + 80 + 8 * sc)) s6 (Z_to_bv 64 (RMLOCK + 8 * sc)) s8 (Z_to_bv 64 cnt) s10 s11 t3
               t4 t5 t6)
        F (Z_to_bv 64 0x17554) fc None mC (seg_rom psegs)).
Proof using rc stT sc cnt ai ml mt p r SC CNT AI ML MST REC Hr Hk P0 P16 PEND GNONE NOGRP OLD12 UR ACT TK.
  exact (p9_rtail_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    rregions_wf rrepfoot P9_facts_P9a.p9l_actives P9_facts_P9a.p9l_usages P9_facts_P9a.p9l_wf P9_facts_P9a.p9l_wf_dj
      P9_facts_P9a.p9l_shadow_wr (fun st a => eq_refl)
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocRep.rmrep_set_active
    RMallocKit_B.rmrep_put_meta_frame UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts
      UbsanHeapStateAndMalloc.RMalloc_fp.rregion_facts RMallocRep.rmrep_hdr_havoc
    RMallocKit_B.rmrep_usage_read RMallocKit_B3.rmrep_set_usage RMallocRep.rwr_at_bytes_exist
    RMallocKit_B.rmrep_transport_unowned RMallocKit_A2.rmrep_put_group_new RMallocRep.rarea_conc
    RMallocRep.rarea_lr_lo RMallocRep.rregions_wf_restatics RMallocRep.rgroup_conc stT sc cnt ai ml mt p r SC CNT AI
    ML MST REC Hr Hk P0 P16 PEND GNONE NOGRP OLD12 ACT TK).
Qed.
End TAIL.
End CANSEC1.
End RASlot_W14.

Module RASlot_W15.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_bigw.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW16.ASlot_W15.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RASlot_W2.
Import RASlot_W4.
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
Section SEQ.
Variables (sc : Z).
Hypothesis SC : 0 <= sc < 48.
Definition rseqW : list (Z * Z) := [(RCTX + 848, RCTX + 913)]%Z.

Lemma rmm_seq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st :
    mstate) (m : mem),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 -> (forall i, 0 <= bounces st i < 256) -> (forall i, 0 <= unmap_seq st i <
    256) ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists (t0' t1' a3' a6' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3' a4 (Z_to_bv 64 31) a6' a7' s2 s3 s4 s5
        (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x173f8) fc None m' (seg_rom psegs)
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ rmrep (step_seq (account_bounce sc st)) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9
      s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p2cc) fc None m (seg_rom psegs)).
Proof using rc sc SC.
  exact (p9_rmm_seq_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    rctx_head_cells P9_facts_P9a.p9l_bouncess (fun st => eq_refl) RMallocKit_B.rmrep_bounces_read
      RMallocKit_A3.rmrep_set_bounce
    P9_facts_P9a.p9l_unmap_seqs P9_facts_P9a.p9l_ctxtail RMallocKit_B.rmrep_seq_read RMallocKit_B3.rmrep_set_seq
      RMallocKit_B.rmrep_ctx_frameW
    sc SC).
Qed.
End SEQ.
End CANSEC1.
End RASlot_W15.

Module RASlot_W16.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W11
  HeapAllocSlot_SlotW16.ASlot_W15
  HeapAllocSlot_SlotW16.ASlot_W16.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3.
Import RASlot_W2.
Import RASlot_W4.
Import RASlot_W11.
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
Section MMC.
Variables (sc size req : Z) (nos : bool).
Hypothesis SC : 0 <= sc < 48.
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis RQ : 0 <= req < 2^32.
Definition rmmc_post (ra sp gp tp t1 t2 s0 s1 s2 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv
  32) (m : mem)
    (res : Z * Z) : machine_state -> Prop :=
  fun ms' => exists (t0' a0' a1' a2' a3' a4' a5' a6' a7' : word),
    ms' = MS (mkR ra sp gp tp t0' t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 (wz (snd res)) s4 s5 s6 s7 s8 (wz (fst
      res)) s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x174dc) fc None m (seg_rom psegs).

Lemma rmmc_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a6 a7 s4 s5 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) m (cnt u0 : Z),
  rmrep st m -> 1 <= cnt <= 32 -> 0 <= u0 < 2^60 -> (forall i, 0 <= usage st i < 2^60) ->
  evt psegs (rmmc_post ra sp gp tp t1 t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 req) s4 s5 (Z_to_bv 64 RMLOCK) (Z_to_bv 64
    (RMLOCK + 8 * sc)) (wz size) s10 s11 t3 t4 t5 t6 F fc m
               (mm_final size req (mm_usage1 st sc u0) (mm_cnt_red sc size cnt (mm_usage1 st sc u0) nos) nos))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (wz u0) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) (wz
      (size * cnt)) (Z_to_bv 64 31) a6 a7
             (Z_to_bv 64 req) (wz cnt) s4 s5 (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) (wz size) s9 s10 s11 t3
               t4 t5 t6)
        F (Z_to_bv 64 0x173f8) fc None m (seg_rom psegs)).
Proof using rc sc size req nos SC SZ RQ.
  exact (p9_rmmc_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x1e000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZORD_alloc_slot rmrep RMallocKit_B.rmrep_usage_read sc
      size req nos SC SZ RQ).
Qed.
End MMC.
End CANSEC1.
End RASlot_W16.

Module RF_malloc_bigw.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_bigw.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_mm_syscalls
  UbsanHeapStateAndMalloc.RMallocKit_A
  UbsanHeapStateAndMalloc.RMalloc_fp
  UbsanHeapStateAndMalloc.RF_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).
Ltac raw_store_finishR A bs' FR ST MU WM SOK :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa, RCTX; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame psegs mX _ _ A bs') in FR; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <-
      L; unfold RCTX; cbn [cells_size csize Nat.add]; lia];
    apply (stk_write psegs mX _ _ A bs') in ST; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia];
    apply (munch_write _ _ mX A bs') in MU; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <- L; unfold
      RCTX; cbn [inside]; lia];
    apply (wmono_write psegs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv psegs mX |- _ =>
      apply (mem_inv_store psegs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa, RCTX; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma p9l_need_locks : forall st m, rmrep st m -> rw_cells psegs m RNEED_LOCKS [C1 (b8 0)].
Proof. intros st m H. destruct H as (_ & _ & (_ & G & _) & _). exact G. Qed.
Lemma p9l_shadow : forall st m, rmrep st m -> forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup ->
    wr_at psegs m (r_base r) (round_up_pg (r_len r)) /\ (forall o v, 0 <= o < round_up_pg (r_len r) -> cell_read
    (get_shadow st rid) o = Known v -> bytes_at psegs m (r_base r + o) [b8 v] /\ 0 <= v < 256).
Proof. intros st m H rid r Hr Hk. destruct H as (_ & _ & _ & _ & _ & S). exact (S rid r Hr Hk). Qed.
Lemma p9l_wf_regs : forall st, rregions_wf st -> forall rid r, s_regions st !! rid = Some r -> 0 < r_base r /\ r_base
    r mod 4096 = 0 /\ 0 <= r_len r /\ r_base r + round_up_pg (r_len r) <= ATOP /\ ranges_free ref_reserved (r_base r)
    (round_up_pg (r_len r)) = true.
Proof. intros st H. destruct H as (_ & G & _). exact G. Qed.
Lemma le4_swrap_succ c0 : 0 <= c0 < 2^32 -> le4 (Z_to_bv 64 (bv_swrap 32 c0 + 1)) = le4 (wz (u32 (c0 + 1))).
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros Hc. apply le4_congr. rewrite unsigned_lit_wrap. rewrite (wz_unsigned (u32 (c0 + 1))) by (unfold u32;
    Z.div_mod_to_equations; lia).
  unfold u32, bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
  Z.div_mod_to_equations. lia.
Qed.
Lemma rbig_fail1_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw rav s0v s1v s2v s3v s4v
    : word) F fc (m : mem) (lo : Z),
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> 48 <= bv_unsigned sp ->
  evt psegs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6)
                                F (ret_pc rav) fc None m (seg_rom psegs)
                        /\ stk psegs m lo (bv_unsigned sp))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (-1)) a1 a2 a3
        a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16b74) fc None m (seg_rom
                 psegs)).
Proof using .
  exact (p9_rbig_fail1_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P)).
Qed.
Lemma rbig_fail2b_walk :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw s1w rav s0v s1v
    s2v s3v s4v : word) F fc (m : mem) (lo : Z),
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> 48 <= bv_unsigned sp ->
  evt psegs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6)
                                F (ret_pc rav) fc None m (seg_rom psegs)
                        /\ stk psegs m lo (bv_unsigned sp))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw s1w a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16d40) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rbig_fail2b_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P)).
Qed.
Lemma rbig_fail2a_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw xw ndw : word) F fc (m :
    mem),
  rw_cells psegs m RMLOCK [C4 (wz 0)] ->
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 0x16d40) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw
    (Z_to_bv 64 RMLOCK) xw ndw a2 a3 a4 a5 a6 a7
                                     s2 ndw xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 rmunmap_entry) fc None
                                       m (seg_rom psegs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz 0) a1 a2 a3 a4 a5 a6 a7
               s2 ndw xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x16c68) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rbig_fail2a_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_context
      P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_malloc
    (p9_unlock_walk psegs runlock_entry RMLOCK (proj1 P9_facts_P9a.p9l_unlock_code_P) (proj2
      P9_facts_P9a.p9l_unlock_code_P))).
Qed.
Definition rseq_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v s3v
  s4v : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (st' : mstate) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists (a0 a1 : word) m',
    ms' = MS (mkR (Z_to_bv 64 0x16c68) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK)
                  a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 ralloc_meta_entry) fc None m' (seg_rom psegs)
    /\ munch [(RCTX + 848, RCTX + 880); (RCTX + 912, RCTX + 913)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
    /\ rmrep st' m'.

Lemma rbig_seq_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw xw rav
  s0v s1v s2v s3v s4v : word) F fc (m : mem)
    (lo n : Z) (st : mstate),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 ->
  bv_unsigned xw <> 2^64 - 1 ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> ATOP <= lo -> mem_inv psegs m ->
  evt psegs (rseq_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v s3v
    s4v F fc lo (step_seq st) m n)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK)
               xw a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x16b74) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_rbig_seq_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_context
      P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_malloc rmrep rctx_head_cells
    P9_facts_P9a.p9l_unmap_seqs P9_facts_P9a.p9l_ctxtail p9l_need_locks (fun st => eq_refl) RMallocKit_B3.rmrep_set_seq
    RMallocKit_B.rmrep_ctx_frameW).
Qed.
Section SUCC.
Variables (st : mstate) (m : mem) (g : aptr) (rid : N) (x n c lo : Z).
Let G := conc st g.
Hypothesis MR : rmrep st m.
Hypothesis TK : ticks_ok st.
Hypothesis G0 : get_meta_rec st g = meta0.
Hypothesis MSL : meta_slot st g.
Hypothesis RR : (s_regions st) !! rid = Some (mkRegion RKGroup x (n + IB + UNIT)).
Hypothesis GN : forall off, (s_groups st) !! (rid, off) = None.
Hypothesis AN : forall off, (s_areas st) !! (rid, off) = None.
Hypothesis SHN : (s_shadow st) !! rid = None.
Hypothesis HC : c_mmap_counter (ctx st) = c.
Hypothesis CR : 0 <= c < 2^32.
Hypothesis NR : MMAP_THRESHOLD <= n < 2^32.
Hypothesis CLO : ATOP <= lo.
Lemma rbig_succ_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' gw s0v s1v s2v s3v s4v rav :
    word) F fc,
  bv_unsigned gw = G ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a0' a1' : word) m',
      ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                   a0' a1' a2 a3 a4 a5 a6 a7 gw (wz 0) (wz x) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x16e00) fc None m' (seg_rom psegs)
      /\ munch [(G, G + 40); (x, x + 8); (RCTX + 12, RCTX + 16)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp + -48)
      /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
      /\ rmrep (big_st st g rid n (u32 (c + 1))) m' /\ ticks_ok (big_st st g rid n (u32 (c + 1))))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
             gw a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (n + 20)) (wz x) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x16c68) fc None m (seg_rom psegs)).
Proof using rc st m g rid x n c lo MR TK G0 MSL RR GN AN SHN HC CR NR CLO.
  exact (p9_rbig_succ_walk psegs rmalloc_entry Symbols.Ubsan.s____errno_location RMLOCK rmmap_entry RNEED_LOCKS
    rlock_entry RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry runlock_entry rmunmap_entry ralloc_slot_entry renframe_entry
    RCTX RPAGE_SIZE RGOT_SSP RSSP_GUARD 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top
    (proj1 P9_facts_P9a.p9l_impl_code_P) (proj2 P9_facts_P9a.p9l_impl_code_P) P9_facts_P9a.p9l_ZRG_g___stack_chk_guard
      P9_facts_P9a.p9l_ZRG_s___stack_chk_guard
    P9_facts_P9a.p9l_ZRG_s___malloc_lock P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG
      P9_facts_P9a.p9l_ZORD_malloc rmrep rregions_wf rrepfoot rctx_head_cells
    ref_reserved P9_facts_P9a.p9l_ctxhead P9_facts_P9a.p9l_wf p9l_shadow p9l_wf_regs P9_facts_P9a.p9l_wf_dj (fun st =>
      eq_refl) (fun st a => eq_refl)
    UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts UbsanHeapStateAndMalloc.RMalloc_fp.rreserved_disjoint2
      RMallocKit_B.rmrep_put_meta_frame
    RMallocRep.rmrep_hdr_havoc RMallocKit_B.rmrep_transport_unowned RMallocRep.rarea_conc RMallocRep.rarea_lr_lo
    RMallocRep.rgroup_conc RMallocKit_A2.rmrep_put_group_new RMallocKit_A2.rmrep_set_mmap_counter st m g rid x n c lo
    MR TK G0 MSL RR GN AN SHN HC CR NR CLO).
Qed.
End SUCC.
End CANSEC1.
End RF_malloc_bigw.

Module RASlot_W17.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW16.ASlot_W17.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RF_malloc_bigw.
Import RASlot_W2.
Import RASlot_W4.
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
Lemma rmm_call_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  evt psegs (fun ms' =>
      ms' = MS (mkR (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p6b0) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) s3 (Z_to_bv 64
        3) (Z_to_bv 64 34) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 a7
                   (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x174dc) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rmm_call_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)).
Qed.
Lemma rmm_ret_fail_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  evt psegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7
        s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x17624) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9
      s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p6b0) fc None m (seg_rom psegs)).
Proof using .
  exact (p9_rmm_ret_fail_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES
    ralloc_meta_entry RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)).
Qed.
Section MMOK.
Variables (st2 : mstate) (sc cnt size nd xa c : Z) (mt : aptr).
Let G := conc st2 mt.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis ND : 16 <= nd < 2^40.
Hypothesis NDA : nd mod 4096 = 0.
Hypothesis XA : 0 < xa.
Hypothesis XA2 : xa + nd <= ATOP.
Hypothesis MST : meta_slot st2 mt.
Hypothesis REC : get_meta_rec st2 mt = meta0.
Hypothesis HC : c_mmap_counter (ctx st2) = c.
Hypothesis CR : 0 <= c < 2^32.
Lemma rmm_ret_ok_walk :
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s7 s10 s11 t3 t4 t5 t6 : word) F fc m,
  rmrep st2 m -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a3' a4' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G)
                   (Z_to_bv 64 xa) (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 (mm_ai cnt size)) a3' a4' a5 a6 a7
                   (Z_to_bv 64 (-1)) (wz nd) s4 s5 (Z_to_bv 64 RMLOCK) s7 (wz size) (wz cnt) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x17554) fc None m' (seg_rom psegs)
      /\ munch [(G, G + 40); (RCTX + 12, RCTX + 16)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (mm_st4 st2 nd mt) m' /\ c_mmap_counter (ctx (mm_st4 st2 nd mt)) = u32 (c + 1))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G) (Z_to_bv 64 xa) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (-1)) (wz nd) s4 s5 (Z_to_bv 64 RMLOCK) s7 (wz size) (wz cnt) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p6b0) fc None m (seg_rom psegs)).
Proof using rc st2 sc cnt size nd xa c mt SC CNT SZ ND NDA XA XA2 MST REC HC CR.
  exact (p9_rmm_ret_ok_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    rctx_head_cells P9_facts_P9a.p9l_ctxhead (fun st => eq_refl) RMallocKit_B.rmeta_slot_bounds
      RMallocRep.rmrep_meta_chunk
    RMallocKit_B.rmrep_put_meta_frame RMallocKit_A2.rmrep_set_mmap_counter st2 sc cnt size nd xa c mt CNT SZ ND NDA XA
    XA2 MST REC HC CR).
Qed.
End MMOK.
End CANSEC1.
End RASlot_W17.

Module RASlot_W18.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_entry
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_malloc_enframe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocFacts_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W18.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A.
Import RASlot_W2.
Import RASlot_W4.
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
Lemma rmrep_set_free_head : forall st m v,
  rmrep st m ->
  rmrep (upd_ctx (set_free_meta_head v) st) (write_to_mem m (wa (RCTX + 16)) (le8 (pw st v))).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @st]).
  intros st m v MR. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le8 (pw st v)) as L8.
  pose proof (munch_write [(RCTX + 16, RCTX + 24)] m m (RCTX + 16) (le8 (pw st v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L8; unfold RCTX; lia) ltac:(rewrite L8; cbn [inside]; lia)) as MU.
  pose proof (wmono_write psegs m m (wa (RCTX + 16)) (le8 (pw st v)) (wmono_refl psegs m)) as WM.
  eapply (rmrep_ctx_frameW st (upd_ctx (set_free_meta_head v) st) m _ _ MR MU WM); try reflexivity.
  - intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia.
  - left.
    pose proof (rw_cells_write psegs m RCTX (rctx_head_cells st) 16 (C8 (pw st (c_free_meta_head (ctx st)))) (C8 (pw st
      v)) X1 eq_refl eq_refl I) as W.
    cbn [cbytes cell_upd rctx_head_cells Nat.eqb Z.of_nat Pos.of_succ_nat Pos.succ] in W.
    unfold rctx_head_cells, rsecw, ctx in *. cbn [s_ctx upd_ctx set_free_meta_head c_secret c_init_done c_mmap_counter
      c_free_meta_head c_avail_meta
      c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail
        c_avail_meta_areas].
    exact W.
  - right. split; [reflexivity| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
  - right. split; [reflexivity| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
  - right. split; [reflexivity| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
  - right. split; [reflexivity| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx upd_ctx set_free_meta_head c_seq c_brk]. reflexivity.
Qed.
Lemma rmrep_extW : forall stX stY m,
  rmrep stX m ->
  s_regions stY = s_regions stX -> ctx stY = ctx stX -> (forall q, get_meta_rec stY q = get_meta_rec stX q) ->
  s_areas stY = s_areas stX -> s_groups stY = s_groups stX -> (forall rid, get_shadow stY rid = get_shadow stX rid) ->
  s_statics stY = s_statics stX ->
  rmrep stY m.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros stX stY m (WF & CX & GL & AR & GR & SH) ER EC EM EA EG ES ERs.
  assert (Hconc : forall q, conc stY q = conc stX q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  split; [|split; [|split; [exact GL|split; [|split]]]].
  - exact (rregions_wf_restatics stX stY ER EA EG ERs WF).
  - eapply rmrep_ctx_ext; [exact EC| exact Hconc| exact CX].
  - intros a ar Ha. rewrite EA in Ha. eapply rarea_rep_ext; [exact Hconc| intros; apply EM| exact (AR a ar Ha)].
  - intros b gh Hb. rewrite EG in Hb. eapply rgroup_rep_ext; [exact Hconc| exact (GR b gh Hb)].
  - intros rid r Hr Hk. rewrite ER in Hr. eapply rshadow_rep_ext; [apply ES| exact (SH rid r Hr Hk)].
Qed.
End CANSEC1.
Section CANSEC2.
Context {rc : runConstT}.
Section FAILM.
Variables (st : mstate) (mt : aptr).
Let G := conc st mt.
Hypothesis MST : meta_slot st mt.
Hypothesis FL : forall h, c_free_meta_head (ctx st) = Some h ->
  meta_slot st h /\ h <> mt /\ exists p, m_prev (get_meta_rec st h) = Some p /\ meta_slot st p /\ p <> mt.
Definition rfailW (spv : Z) : list (Z * Z) :=
  (spv - 144, spv) :: (G, G + 40) :: (RCTX + 16, RCTX + 24)
  :: match c_free_meta_head (ctx st) with
     | Some h => (conc st h, conc st h + 40)
                 :: match m_prev (get_meta_rec st h) with Some p => [(conc st p, conc st p + 40)] | None => [] end
     | None => []
     end.

Lemma rfailm1_walk :
  forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc m junk,
  rmrep st m -> mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned sp + -144) (rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  ATOP <= bv_unsigned sp - 144 ->
  evt psegs (fun ms' => exists (a1' s6' : word) m' junk',
      ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) (Z_to_bv 64 (-1)) a1' a2 a3
        a4 a5 a6 a7 s2 s3 s4 s5 s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x176ac) fc None m' (seg_rom psegs)
      /\ rw_cells psegs m' (bv_unsigned sp + -144) (rta_frame junk' s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav)
      /\ munch (rfailW (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (as_fm_st st mt) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p458) fc None m (seg_rom psegs)).
Proof using rc st mt MST FL.
  exact (p9_rfailm1_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    rctx_head_cells P9_facts_P9a.p9l_ctxhead (fun st => eq_refl) RMallocRep.rmrep_transport_high
      RMallocKit_B.rmeta_slot_bounds
    RMallocRep.rmrep_meta_chunk RMallocKit_B.rmrep_put_meta_frame rmrep_set_free_head rmrep_extW st mt MST FL).
Qed.
Lemma rfailm2_walk :
  forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc m junk,
  rmrep st m -> mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned sp + -144) (rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  ATOP <= bv_unsigned sp - 144 ->
  evt psegs (fun ms' => exists (s6' : word) m' junk',
      ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) (Z_to_bv 64 (-1)) a1 a2 a3
        a4 a5 a6 a7 s2 s3 s4 s5 s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x176ac) fc None m' (seg_rom psegs)
      /\ rw_cells psegs m' (bv_unsigned sp + -144) (rta_frame junk' s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav)
      /\ munch (rfailW (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (as_fm_st st mt) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x17624) fc None m (seg_rom psegs)).
Proof using rc st mt MST FL.
  exact (p9_rfailm2_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    rctx_head_cells P9_facts_P9a.p9l_ctxhead (fun st => eq_refl) RMallocRep.rmrep_transport_high
      RMallocKit_B.rmeta_slot_bounds
    RMallocRep.rmrep_meta_chunk RMallocKit_B.rmrep_put_meta_frame rmrep_set_free_head rmrep_extW st mt MST FL).
Qed.
End FAILM.
End CANSEC2.
End RASlot_W18.

Module RASlot_W19.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I.
Import RASlot_W2.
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
Lemma ras_ret0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word)
    (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc (m : word -> option byte) (junk : list byte) (st' :
      mstate) (lo : Z),
  rmrep st' m -> mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned sp + -144) (rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk psegs m lo (bv_unsigned sp + -144) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  evt psegs (fun ms' => exists (a1' a2' : word),
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v a0 a1' a2' a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11 t3
        t4 t5 t6)
              F (ret_pc rav) fc None m (seg_rom psegs)
      /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64
      RSSP_GUARD) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x176ac) fc None m (seg_rom psegs)).
Proof using rc.
  exact (p9_ras_ret0 psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD
    (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) rmrep P9_facts_P9a.p9l_guard).
Qed.
End CANSEC1.
End RASlot_W19.

Module RASlot_W3.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.P9.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_AB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_A3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocKit_B3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.MallocModel_B.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.Malloc_fp
  HeapRepresentationAndInvariant.MallocNat
  HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_W1
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.ASlot_I
  HeapAllocSlot_SlotW0.ASlot_W2
  HeapAllocSlot_SlotW0.ASlot_W3
  HeapAllocSlot_SlotW0.ASlot_W4
  HeapAllocSlot_SlotW0.ASlot_W5
  HeapAllocSlot_SlotW0.ASlot_W6
  HeapAllocSlot_SlotW0.ASlot_W7
  HeapAllocSlot_SlotW0.ASlot_W8
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc.F_ntf_C.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocTree.
Import W_Ubsan_0a.RF_get_meta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A2
  UbsanHeapStateAndMalloc.RMalloc_fp.
Import W_Ubsan_P9b.RF_malloc_entry.
Import RF_malloc_small.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RF_ntf_A
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RAllocSlot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RASlot_I
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMallocKit_A3.
Import RASlot_W2.
Import RASlot_W4.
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
Lemma p9l_groups : forall st m, rmrep st m -> forall b gh, s_groups st !! b = Some gh -> exists w8 : byte, rw_cells
    psegs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8] /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Proof. intros st m H. destruct H as (_ & _ & _ & _ & G & _). exact G. Qed.
Section AVZ.
Variables (st : mstate) (m : mem) (g b : aptr) (gh : ghdr) (sc0 : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let f := m_freed mr.
Let ai := g_active_idx gh.
Let act := mask_upto ai.
Let mask := Z.land f act.
Let st4 := upd_meta g (fun r => m_set_avail (Z.land f act) (m_set_freed (Z.ldiff f act) r)) st.
Let st5 := decay_bounces (m_sizeclass mr) st4.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis AV0 : m_avail mr = 0.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hgh : (s_groups st) !! b = Some gh.
Hypothesis AI : 0 <= ai <= 31.
Hypothesis FR32 : 0 <= f < 2^32.
Hypothesis MW : mw_ok mr.
Hypothesis MASK : mask <> 0.
Hypothesis BNC : forall i, 0 <= bounces st i < 256.
Hypothesis SC0 : 0 <= sc0 < 48.
Lemma ravz_pre_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 gw : word) F fc,
  bv_unsigned gw = G -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p128) fc None m (seg_rom psegs))
    (MS (rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p11c) fc None m (seg_rom psegs)).
Proof using rc st m g sc0 MR MSL AV0.
  exact (p9_ravz_pre_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)
      rmrep
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk st m g sc0 MR MSL AV0).
Qed.
Lemma ravz_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 gw : word) F fc,
  bv_unsigned gw = G -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a2' a3' a4' a5' a6' a7' : word) m',
      ms' = MS (rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw (wz (sxv mask)) a2' a3' a4' a5' a6' a7' s2 s3 s8 s9 s10 s11 t3
        t4 t5 t6)
              F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p1a0) fc None m' (seg_rom psegs)
      /\ munch [(G, G + 40); (RCTX + 880, RCTX + 912)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep st5 m')
    (MS (rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p128) fc None m (seg_rom psegs)).
Proof using rc st m g b gh sc0 MR MSL AV0 Hmem Hgh AI FR32 MW MASK BNC SC0.
  exact (p9_ravz_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_g___stack_chk_guard
      P9_facts_P9a.p9l_ZRG_s___stack_chk_guard P9_facts_P9a.p9l_ZRG_s___malloc_lock
    P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
      P9_facts_P9a.p9l_bouncess RMallocKit_B.rmeta_slot_bounds
    RMallocRep.rmrep_meta_chunk RMallocKit_B.rmrep_put_meta_frame RMallocRep.rmrep_group_read
    RMallocKit_B.rmrep_bounces_read RMallocKit_A3.rmrep_set_bounce st m g b gh sc0 MR MSL AV0 Hmem Hgh AI FR32 MW MASK
    BNC SC0).
Qed.
End AVZ.
Section ACT.
Variables (st : mstate) (m : mem) (g b : aptr) (gh : ghdr) (sc mask : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let ai0 := g_active_idx gh.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hgh : (s_groups st) !! b = Some gh.
Hypothesis AI0 : 0 <= ai0 <= 31.
Hypothesis MASKR : 0 <= mask < 2^32.
Lemma ract_skip_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc,
  Z.land mask (mask_upto ai0) <> 0 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' a3' a4' : word),
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1' a2' a3' a4' a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5
        t6)
              Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p11c) fc None m (seg_rom psegs))
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 (wz (sxv mask)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9
      s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pf4) fc None m (seg_rom psegs)).
Proof using rc st m g b gh sc mask MR MSL Hmem Hgh AI0 MASKR.
  exact (p9_ract_skip_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)
      rmrep
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocRep.rmrep_group_read RMallocKit_B.rgroup_bounds
    st m g b gh sc mask MR MSL Hmem Hgh AI0 MASKR).
Qed.
Lemma ract_next_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc (mn : aptr),
  Z.land mask (mask_upto ai0) = 0 -> m_next mr = Some mn -> mn <> g -> meta_slot st mn -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' a3' a4' : word) m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st mn)) a1' a2' a3' a4' a5 a6 a7 s2 s3 s8 s9 s10
        s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p11c) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (set_active sc (Some mn) st) m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 (wz (sxv mask)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9
      s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pf4) fc None m (seg_rom psegs)).
Proof using rc st m g b gh sc mask MR MSL SC Hmem Hgh AI0.
  exact (p9_ract_next_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    RLIBC 0x10000 0x5f7000 0x1e000 Symbols.Ubsan.Seg.top (proj1
      P9_facts_P9a.p9l_alloc_slot_code_P)
    (proj2 P9_facts_P9a.p9l_alloc_slot_code_P) P9_facts_P9a.p9l_ZRG_s___malloc_lock
      P9_facts_P9a.p9l_ZRG_s___malloc_context P9_facts_P9a.p9l_ZIMG P9_facts_P9a.p9l_ZORD_alloc_slot rmrep
    P9_facts_P9a.p9l_actives RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocRep.rmrep_set_active
    RMallocKit_A3.rconc_meta_inj RMallocRep.rmrep_group_read RMallocKit_B.rgroup_bounds st m g b gh sc mask MR MSL SC
    Hmem Hgh AI0).
Qed.
Lemma ract_span_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc,
  Z.land mask (mask_upto ai0) = 0 -> m_next mr = Some g -> mw_ok mr -> 1 <= m_sizeclass mr < 48 ->
  (forall o, 0 <= o < 9 -> exists h, cell_read (get_shadow st (fst b)) (snd b + o) = Unknown h) ->
  g_meta gh = Some g -> m_avail mr = 0 ->
  mem_inv psegs m ->
  let sc' := m_sizeclass mr in
  let cnt := ai0 + 2 in
  let size := size_class sc' * UNIT in
  let span := UNIT + size * cnt in
  let cnt1 := span_loop 300 cnt span size in
  let cnt2 := if m_last_idx mr + 1 <? cnt1 then m_last_idx mr + 1 else cnt1 in
  evt psegs (fun ms' => exists (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 G) a1' a2' a3' a4' a5' a6' a7' s2 s3 (Z_to_bv
        64 RSSP_GUARD) (Z_to_bv 64 (RCTX + 80 + 8 * sc))
                   (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_p128) fc None m' (seg_rom psegs)
      /\ munch [(conc st b, conc st b + 9)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (set_group_active_idx b (cnt2 - 1) st) m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 (wz (sxv mask)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9
      s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 Symbols.Ubsan.s_alloc_slot_pf4) fc None m (seg_rom psegs)).
Proof using rc st m g b gh sc mask MR MSL Hmem Hgh AI0.
  exact (p9_ract_span_walk psegs Symbols.Ubsan.s_alloc_slot RGOT_SSP RMLOCK RDEBRUIJN RSIZE_CLASSES ralloc_meta_entry
    RPAGE_SIZE RSMALL_CNT RMED_CNT renframe_entry rmmap_entry Symbols.Ubsan.s___stack_chk_fail_local RSSP_GUARD RCTX
    0x10000 Symbols.Ubsan.Seg.top (proj1 P9_facts_P9a.p9l_alloc_slot_code_P) (proj2 P9_facts_P9a.p9l_alloc_slot_code_P)
      rmrep p9l_groups
    RMallocKit_B.rmeta_slot_bounds RMallocRep.rmrep_meta_chunk RMallocRep.rmrep_group_read RMallocKit_B.rgroup_bounds
    RMallocKit_A3.rmrep_set_group_ai RMallocRep.rsize_classes_read st m g b gh sc mask MR MSL Hmem Hgh AI0).
Qed.
End ACT.
End CANSEC1.
End RASlot_W3.
