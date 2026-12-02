(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/RtCells.v (                                                   md5                                 ), base            relabel e3. Hand rows:                                            *)
(* reloc14 23e9c8ee66d669dad195c18da0ec7f41 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma no_image_asan : forall s1 s2, AddrA.img_hi <= s1 -> no_image asegs s1 s2.
Proof. intros s1 s2 H z Hz. apply ref_find_segment_none; lia. Qed.

(* [comment removed for export] *)
End CANSEC1.
Notation rt_got m :=
  (rw_cells asegs m (addr! (AddrA.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan11kHighMemEndE)]).
(* [comment removed for export] *)
Notation rt_got_ric m := (rw_cells asegs m (addr! (AddrA.sec_got_lo + 0xbc8)) [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)]).
(* [comment removed for export] *)
(* r2 start-up value: to confirm (          ): rt_shbase (KLOW), rt_inited (1, 1), rt_layout (2^47 - 1, 0, 0) keep
   the 11-15 values (the ASan runtime's code is 11-15's up to relocation). rt_got / rt_got_ric: r2 .got slots found
   by content; rt_real_*: r2 .data initial values, checked. *)
Notation rt_shbase m := (rw_cells asegs m AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 (addr! KLOW))]).
(* [comment removed for export] *)
Notation rt_inited m := (rw_cells asegs m AddrA.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
(* [comment removed for export] *)
Notation rt_layout m := (rw_cells asegs m AddrA.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 (addr! (2^47 - 1))); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
(* [comment removed for export] *)
Notation rt_real_mem m := (rw_cells asegs m AddrA.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrA.f_memcpy); C8 (Z_to_bv 64 AddrA.f_memset)]).
Notation rt_real_wcslen m := (rw_cells asegs m AddrA.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrA.f_memchr)]).
Notation rt_real_read m := (rw_cells asegs m AddrA.d__ZN14__interception9real_readE [C8 (Z_to_bv 64 AddrA.f_read)]).
(*           fix1 (          , mmap-port's        finding): the set-16 ELF's .data holds REAL(vfprintf) = vfprintf
   [a1115] and REAL(vsnprintf) = vsnprintf [a1115] at [a1115] (objdump -s); the relocated pair [[a1115]; [a1115]] named
   the u2 link's slot order, and [a1115] is no function entry. The other cells above were checked against the ELF. *)
Notation rt_real_printf m := (rw_cells asegs m AddrA.d__ZN14__interception13real_vfprintfE [C8 (Z_to_bv 64 AddrA.f_vfprintf); C8 (Z_to_bv 64 AddrA.f_vsnprintf)]).
