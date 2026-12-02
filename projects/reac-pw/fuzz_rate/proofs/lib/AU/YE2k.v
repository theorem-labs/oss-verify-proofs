(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AE2k.v, with its module paths changed and its addresses moved to libreac/fuzz_scene's ASan build; the sink's path, mode, "rwa" and trailer strings (A_PATH, A_WB, A_RWA, A_TRAILER) and the fopen and fclose cells (FF_pc_wrap_, FF_real_ and FF_got_ of both, and their two tfib_icells rows) are removed, as fuzz_scene.asan holds none of them (it links no fopen or fclose and writes no file), so tfib_K's four string fields are 0; FF_got_fflush is real_fflush's cell in that build (__interception::real_fflush + 0); FF_got_canary and FF_got_shadow are that build's .got cells of __stack_chk_guard and __asan_shadow_memory_dynamic_address; and tfib_owned is the sink's own static cells (ak_owned). *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_scene/lib/A/AE2k.v (donor image sha256 43654a025fd0), with its module paths changed and its addresses moved to reac-pw/fuzz_rate's ASan build. *)
(* Modified by Theorem Labs, 2026-10: proofs/reac-pw/fuzz_rate/lib/A/AE2k.v, derived by derive_y.py: addresses moved from reac-pw/fuzz_rate's asan image (image A) to its asan-ubsan image (image B), the image module Asan -> AsanUbsan; the Modified-by lines above describe how lib/A/AE2k.v was made and quote that file's image-A values; the code below carries image B's values. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: the FF_mask comment gives where this library holds the constant, 0x103c8 in this asan-ubsan image and 0x103c0 in the asan one, where it gave fuzz_scene's 0x103a0 for both images, and a Theorem Labs lane stands for internal names; the 2026-10 line that says the file was copied from cgif_file_fuzzer's A/AE2k.v with its addresses moved to libreac/fuzz_scene's ASan build is, word for word, a 2026-10 line of fuzz_scene's A/AE2k.v and describes that file, from which this library's A/AE2k.v was copied with fuzz_rate's addresses, as the line after it says, and this file derived from that one with its asan-ubsan addresses, as the derive_y line says. *)
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.Reusable Require Import YI16 YE00.
Import ListNotations.
Open Scope Z_scope.
Definition FF_pc_wrap_strchr : Z := 0x421f8.
Definition FF_pc_wrap_fwrite : Z := 0x42210.
Definition FF_pc_wrap_fflush : Z := 0x4224c.
Definition FF_real_strchr : Z := 0x95758.
Definition FF_real_fwrite : Z := 0x91810.
Definition FF_real_fflush : Z := 0x912a4.
Definition FF_got_strchr : Z := 0x9de80.
Definition FF_got_fwrite : Z := 0x9deb0.
Definition FF_got_fflush : Z := 0x9df18.
Definition FF_meta_ptr : Z := 0xa4780.
Definition FF_meta_mem : Z := 0xa4788.
Definition FF_got_cflags : Z := 0x9c160.
Definition FF_cflags : Z := 0x136a68.
Definition FF_got_shadow : Z := 0x9c170.
Definition FF_SB : Z := 0x7fff8000.
Definition A_ofl_lock : Z := 0x5f85c0.
Definition A_ofl_head : Z := 0x5f85c8.
Definition A_threaded : Z := 0x5f8161.
Definition A_need_locks : Z := 0x5f8163.
Definition A_stdio_read : Z := 0x90e34.
Definition A_stdio_write : Z := 0x90f54.
Definition A_stdio_seek : Z := 0x90f4c.
Definition A_stdio_close : Z := 0x90e08.
Definition FF_got_canary : Z := 0x9cdf8.
Definition FF_canary : Z := 0x5f7f10.
#[export] Instance tfib_sink_head : YI16.sink_head := {| YI16.sk_ofl_head := A_ofl_head |}.
Definition FF_mask : Z := 0x103c8.
Definition FF_mask_val : Z := 0xafffff00000fffff.
(* FF_mask / FF_mask_val: FF_mask is 0x103c8 in this asan-ubsan image, and its 8 bytes are 0xafffff00000fffff (const_vals of AU/YFfi.v); the asan image holds the constant at 0x103c0 (A/AE2k.v, const_vals of A/AFfi.v). The address 0x103a0 is fuzz_scene's: that unit's lib/A/AE2k.v, where this text comes from through lib/A/AE2k.v of this library, re-measured the constant on scene's pins at 0x103a0 in both of its images, an anonymous .rodata constant that scene's own code loads (a Theorem Labs lane 13:55Z; a Theorem Labs lane 14:27Z: 39 ld in 38 functions). *)
Definition tfib_icells : list (Z * Z) :=
[(FF_got_fflush, FF_real_fflush); (FF_got_fwrite, FF_real_fwrite); (FF_got_strchr, FF_real_strchr); (FF_mask, FF_mask_val)].
(* The sink's own static cells, as (address, size): __libc.threaded, __libc.need_locks, ofl_lock and __stack_chk_guard. *)
Definition tfib_owned : list (Z * Z) := [(A_threaded, 1); (A_need_locks, 1); (A_ofl_lock, 4); (FF_canary, 8)].
(* As in fuzz_scene's lib/A/AE2k.v, from which this text comes (fuzz_scene writes no file): ak_path, ak_mode, ak_rwa and ak_trailer are 0 here, and asink_strs is never stated for this sink. *)
Definition tfib_K : asink_syms :=
mkASink A_stdio_read A_stdio_write A_stdio_seek A_stdio_close 0 0 0 0 A_threaded A_need_locks A_ofl_lock FF_meta_ptr FF_meta_mem FF_got_canary FF_canary
tfib_icells tfib_owned.
Lemma tfib_K_head : ak_ofl_head tfib_K = A_ofl_head.
Proof. reflexivity. Qed.
