(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AE2k.v, with its module paths changed and its addresses moved to libreac/fuzz_scene's ASan build; the sink's path, mode, "rwa" and trailer strings (A_PATH, A_WB, A_RWA, A_TRAILER) and the fopen and fclose cells (FF_pc_wrap_, FF_real_ and FF_got_ of both, and their two tfib_icells rows) are removed, as fuzz_scene.asan holds none of them (it links no fopen or fclose and writes no file), so tfib_K's four string fields are 0; FF_got_fflush is real_fflush's cell in that build (__interception::real_fflush + 0); FF_got_canary and FF_got_shadow are that build's .got cells of __stack_chk_guard and __asan_shadow_memory_dynamic_address; and tfib_owned is the sink's own static cells (ak_owned). *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_scene/lib/A/AE2k.v (donor image sha256 43654a025fd0), with its module paths changed and its addresses moved to reac-pw/fuzz_role's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/reac-pw/fuzz_role/lib/A/AE2k.v (image sha256 614cffc0864c), with its module paths changed and its addresses moved to reac-pw/fuzz_headamp's ASan build (image sha256 f3e0669d2819) by alreloc a5c53bb2bed4; comments kept as the source has them. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: the comment on FF_mask gives this library's addresses of the constant, 0x103b8 in this asan image and 0x103c0 in the asan-ubsan image, where it gave fuzz_scene's address 0x103a0 for both, and says that the measurement it carries is fuzz_scene's, copied through fuzz_role's file; the 2026-10 lines that say the file was copied from cgif_file_fuzzer's A/AE2k.v with its addresses moved to libreac/fuzz_scene's ASan build and from fuzz_scene's A/AE2k.v with its addresses moved to reac-pw/fuzz_role's ASan build are, word for word, two 2026-10 lines of fuzz_role's A/AE2k.v and describe the copies made for fuzz_scene and for fuzz_role; the line after them says that this file was copied from fuzz_role's with fuzz_headamp's addresses and with comments kept as the source has them, which held of the copy, and a later commit put "a Theorem Labs lane" in place of the two internal lane names that its FF_mask comment had kept from fuzz_role's; this file's comments on FF_mask, as said above, and on ak_path, ak_mode, ak_rwa and ak_trailer now differ from fuzz_role's. *)
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YI16 YE00.
Import ListNotations.
Open Scope Z_scope.
Definition FF_pc_wrap_strchr : Z := 0x41ba8.
Definition FF_pc_wrap_fwrite : Z := 0x41bbc.
Definition FF_pc_wrap_fflush : Z := 0x41bf8.
Definition FF_real_strchr : Z := 0x959a8.
Definition FF_real_fwrite : Z := 0x91a64.
Definition FF_real_fflush : Z := 0x914f8.
Definition FF_got_strchr : Z := 0x9e088.
Definition FF_got_fwrite : Z := 0x9e0b0.
Definition FF_got_fflush : Z := 0x9e118.
Definition FF_meta_ptr : Z := 0xa4600.
Definition FF_meta_mem : Z := 0xa4608.
Definition FF_got_cflags : Z := 0x9c360.
Definition FF_cflags : Z := 0x1368e8.
Definition FF_got_shadow : Z := 0x9c370.
Definition FF_SB : Z := 0x7fff8000.
Definition A_ofl_lock : Z := 0x5f8440.
Definition A_ofl_head : Z := 0x5f8448.
Definition A_threaded : Z := 0x5f7fe1.
Definition A_need_locks : Z := 0x5f7fe3.
Definition A_stdio_read : Z := 0x91088.
Definition A_stdio_write : Z := 0x911a8.
Definition A_stdio_seek : Z := 0x911a0.
Definition A_stdio_close : Z := 0x9105c.
Definition FF_got_canary : Z := 0x9cff8.
Definition FF_canary : Z := 0x5f7d90.
#[export] Instance tfib_sink_head : YI16.sink_head := {| YI16.sk_ofl_head := A_ofl_head |}.
Definition FF_mask : Z := 0x103b8.
Definition FF_mask_val : Z := 0xafffff00000fffff.
(* FF_mask / FF_mask_val: in this asan image FF_mask is 0x103b8 and its 8 bytes are 0xafffff00000fffff (A/AFfi.v's const_vals); in the asan-ubsan image FF_mask is 0x103c0 (AU/YE2k.v; AU/YFfi.v's const_vals). The measurement this comment carries came with the text, through fuzz_role's lib/A/AE2k.v, from fuzz_scene's lib/A/AE2k.v: it was made on scene's pins, where the constant is at 0x103a0 in both of that unit's images, an anonymous .rodata constant that scene's own code loads (a Theorem Labs lane 13:55Z; a Theorem Labs lane 14:27Z: 39 ld in 38 functions). *)
Definition tfib_icells : list (Z * Z) :=
[(FF_got_fflush, FF_real_fflush); (FF_got_fwrite, FF_real_fwrite); (FF_got_strchr, FF_real_strchr); (FF_mask, FF_mask_val)].
(* The sink's own static cells, as (address, size): __libc.threaded, __libc.need_locks, ofl_lock and __stack_chk_guard. *)
Definition tfib_owned : list (Z * Z) := [(A_threaded, 1); (A_need_locks, 1); (A_ofl_lock, 4); (FF_canary, 8)].
(* ak_path, ak_mode, ak_rwa and ak_trailer are 0 here, as in fuzz_scene's lib/A/AE2k.v, from which this text comes (fuzz_scene writes no file); asink_strs is never stated for this sink. *)
Definition tfib_K : asink_syms :=
mkASink A_stdio_read A_stdio_write A_stdio_seek A_stdio_close 0 0 0 0 A_threaded A_need_locks A_ofl_lock FF_meta_ptr FF_meta_mem FF_got_canary FF_canary
tfib_icells tfib_owned.
Lemma tfib_K_head : ak_ofl_head tfib_K = A_ofl_head.
Proof. reflexivity. Qed.
