(*      (                             ): the 11-15 hex spelling of the ASan layout constants (0x7fff7000, 0x7fff8000, 0x10007fff8000, 0x7fffffffffff, 0x1e00010000, 0x101010101010101,         ) is restored where my retarget map had rewritten it as decimal (                against the       source); the terms are unchanged; non-addresses keep their form with             rows where addr-audit asks. *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                             ,                
   11-15 ASan+UBSan text D17b/Both/D6A/RtCellsA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* b4 (seat of             ), the BOTH twin: the comments below are the ASan text's and may name ASan numbers; the numbers outside comments are the both image's (                 ). *)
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
           ..         and kHighMemEnd / kMidMemBeg / kMidMemEnd at        , the u2h-s16 F_rip premises rt_got /
   rt_layout, conjuncts of ABase.artcells). The .got slot         is in both shbase_ok and rt_layoutA, with the same
   value. All lie below img_hi, so a walk whose writes stay at or above img_hi keeps them with one disjointness fact
   each. Statements only. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Import ListNotations.
Local Open Scope Z_scope.

(* the .got slot holding &__asan_option_detect_stack_use_after_return (       ) *)
Definition A_UARGOT : Z := AddrAU.a___asan_stack_malloc_0_2.

(* the cells __asan_memcpy / __asan_memset read before the checks and the call: replace_intrin_cached through its .got
   slot, and the REAL slots (Callee6a r2's text, moved) *)
Definition rt_asan_mem (mem : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrAU.a___asan_memcpy_1 8
    AddrAU.d__ZN6__asan21replace_intrin_cachedE
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrAU.d__ZN6__asan21replace_intrin_cachedE 1 1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrAU.d__ZN14__interception11real_memcpyE 8 AddrAU.f_memcpy
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs mem AddrAU.d__ZN14__interception11real_memsetE 8 AddrAU.f_memset.

(* the .got slots of the runtime's layout variables, and kHighMemEnd = 2^47 - 1, kMidMemBeg = kMidMemEnd = 0 *)
Definition rt_layoutA (m : word -> option byte) : Prop :=
  (* zlib 1.4 (                 ): the six .got slots are at         ..         and hold common_flags         ,
     asan_flags        , __asan_shadow_memory_dynamic_address        , kMidMemBeg        , kMidMemEnd        ,
     kHighMemEnd         (each slot read back from the 1.4 ELF; the targets by name from its symbol table); the
     same cells as AsanW/ABase.artcells' conjuncts 2 and 8. The 1.3.1 text (        /        ) was carried. *)
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m (addr! (AddrAU.sec_got_lo + 0x50))
    [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE);
     C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m AddrAU.d__ZN6__asan11kHighMemEndE
       [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].

Definition rt_cellsA (m : word -> option byte) : Prop :=
  shbase_ok s6a_segs m /\ uar_on s6a_segs m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m A_UARGOT [C8 (Z_to_bv 64 A_UAR)]
  /\ rt_asan_mem m
  /\ rt_layoutA m.
