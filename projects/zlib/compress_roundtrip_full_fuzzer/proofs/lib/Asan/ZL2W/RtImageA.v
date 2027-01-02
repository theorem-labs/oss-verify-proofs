(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtImageA — the round-trip harness's ASan 1.3.1 image (zlib-98kb's Tgt_compress_roundtrip_full_fuzzer
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      _asan,         ) for the walks of the harness's own code (G-W;           ,           ).  A walk of this image
      says [Notation psegs := RtImageA.rta_psegs].  ASan's checks load a shadow byte at (a >> 3) + SHB, SHB read
      through the GOT cell [rta_got_shadow] from [rta_shadow_dyn]; a poisoned byte calls a report function, so each
      walk's premises give the accessed ranges as [A.Shadow.acc]. *)

From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.

Definition rta_psegs : list Segment := Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments.

(** The harness's functions in this image (                             ; rt_zfree is the copy right after
    rt_zalloc). *)
Definition rta_zalloc_entry := (symaddr Symbols.Asan.s_rt_zalloc)%Z.
Definition rta_zfree_entry := (symaddr Symbols.Asan.s_rt_zfree)%Z.
Definition rta_u16_entry := (symaddr Symbols.Asan.s_rt_u16)%Z.
Definition rta_settings_decode_entry := 0x85360%Z.
Definition rta_piece_entry := (symaddr Symbols.Asan.s_rt_piece)%Z.
Definition rta_entry_entry := (symaddr Symbols.Asan.s_LLVMFuzzerTestOneInput)%Z.
Definition rta_run_init_entry := (symaddr Symbols.Asan.s_run_init)%Z.
Definition rta_deflate_step_entry := (symaddr Symbols.Asan.s_deflate_step)%Z.
Definition rta_stream_done_entry := (symaddr Symbols.Asan.s_stream_done)%Z.
Definition rta_run_end_entry := (symaddr Symbols.Asan.s_run_end)%Z.
Definition rta_inflate_call_entry := (symaddr Symbols.Asan.s_inflate_call)%Z.
Definition rta_module_ctor_entry := (symaddr Symbols.Asan.s_asan_module_ctor)%Z.
Definition rta_module_dtor_entry := (symaddr Symbols.Asan.s_asan_module_dtor)%Z.

(** Callees outside the harness, and the shadow offset's cells, in this image. *)
Definition rta_malloc := (symaddr Symbols.Asan.s___interceptor_trampoline_malloc)%Z.
Definition rta_free := (symaddr Symbols.Asan.s___interceptor_trampoline_free)%Z.
Definition rta_got_shadow := (symaddr (Symbols.Asan.Sec.s_got + 0x60)%Z)%Z.
Definition rta_shadow_dyn := (symaddr Symbols.Asan.s___asan_shadow_memory_dynamic_address)%Z.
