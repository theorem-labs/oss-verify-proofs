(*                             (          for           ): D17b/DUA/Tr2/D6A/RtCellsA.v = 11-15 D17b/D6A/RtCellsA.v (md5         )
   retargeted to the r2 ASan pin          from           's relabel e3; hand reads: the layout .got base (UNMAPPED-NOSYM) =
   AddrA.a___asan_memcpy_3; kHighMemEnd (BIGLIT) kept as 2^47 - 1, to confirm. *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan statement layer, r1,           , after g-residue's        question; r1 after mmap-port's        note:
   + rt_layoutA, the cells __asan_region_is_poisoned / MemToShadow read on __asan_memcpy / __asan_memset's slow path,
   and rt_asan_mem's text moved here from D6A/Callee6a r2 unchanged, so that Callee6a r3 can import this file): the
   runtime's static cells every ASan walk reads, as one predicate: the shadow base (shbase_ok's .got slot and
   variable), the use-after-return flag (StackA.uar_on) and the .got slot through which every prologue reads it, the
   cells __asan_memcpy / __asan_memset read (rt_asan_mem), and the memory layout's cells (rt_layoutA: the .got slots
   [a1115] .. [a1115] and kHighMemEnd / kMidMemBeg / kMidMemEnd at [a1115], the u2h-s16 F_rip premises rt_got /
   rt_layout, conjuncts of ABase.artcells). The .got slot [a1115] is in both shbase_ok and rt_layoutA, with the same
   value. All lie below img_hi, so a walk whose writes stay at or above img_hi keeps them with one disjointness fact
   each. Statements only. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
Import ListNotations.
Local Open Scope Z_scope.

(* the .got slot holding &__asan_option_detect_stack_use_after_return ([a1115]) *)
Definition A_UARGOT : Z := AddrA.a___asan_stack_malloc_0_2.

(* the cells __asan_memcpy / __asan_memset read before the checks and the call: replace_intrin_cached through its .got
   slot, and the REAL slots (Callee6a r2's text, moved) *)
Definition rt_asan_mem (mem : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrA.a___asan_memcpy_1 8
    AddrA.d__ZN6__asan21replace_intrin_cachedE
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrA.d__ZN6__asan21replace_intrin_cachedE 1 1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrA.d__ZN14__interception11real_memcpyE 8 AddrA.f_memcpy
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrA.d__ZN14__interception11real_memsetE 8 AddrA.f_memset.

(* the .got slots of the runtime's layout variables, and kHighMemEnd = 2^47 - 1, kMidMemBeg = kMidMemEnd = 0 *)
Definition rt_layoutA (m : word -> option byte) : Prop :=
  (* zlib 1.4 (                 ): the six .got slots are at [a1115] .. [a1115] and hold common_flags [a1115],
     asan_flags [a1115], __asan_shadow_memory_dynamic_address [a1115], kMidMemBeg [a1115], kMidMemEnd [a1115],
     kHighMemEnd [a1115] (each slot read back from the 1.4 ELF; the targets by name from its symbol table); the
     same cells as AsanW/ABase.artcells' conjuncts 2 and 8. The 1.3.1 text ([a1115] / [a1115]) was carried. *)
  (* r2: the six slots are contiguous from AddrA.a___asan_memcpy_3, the .got slot holding &common_flags_dont_use (         
                        over       AddrA: one slot per target, at +0x0 .. +0x28 from it) *)
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m AddrA.a___asan_memcpy_3
    [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemBegE);
     C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan11kHighMemEndE)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m AddrA.d__ZN6__asan11kHighMemEndE
       (* r2 start-up value: to confirm (          ): kHighMemEnd = 2^47 - 1, kMidMemBeg = kMidMemEnd = 0, the 11-15 values *)
       [C8 (Z_to_bv 64 (2^47 - 1)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].

Definition rt_cellsA (m : word -> option byte) : Prop :=
  shbase_ok s6a_segs m /\ uar_on s6a_segs m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m A_UARGOT [C8 (Z_to_bv 64 A_UAR)]
  /\ rt_asan_mem m
  /\ rt_layoutA m.
