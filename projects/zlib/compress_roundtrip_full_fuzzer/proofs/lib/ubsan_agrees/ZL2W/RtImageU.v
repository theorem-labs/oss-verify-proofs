(** * ZL2W.RtImageU — the round-trip harness's UBSan 1.3.1 image (zlib-98kb's Tgt_compress_roundtrip_full_fuzzer
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      _ubsan,         ) for the walks of the harness's own code (G-W;           ,           ).  A walk of this image
      says [Notation psegs := RtImageU.rtu_psegs].  UBSan here is -fsanitize=undefined -fsanitize-trap=all: a failed
      check executes [unimp], so each walk's premises exclude the trapping arms. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World Require Import Tgt_compress_roundtrip_full_fuzzer_ubsan.

Definition rtu_psegs : list Segment := Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments.

(** The harness's functions in this image (located from the build's own harness.o;                               ;
    rt_zfree is the copy right after rt_zalloc). *)
Definition rtu_zalloc_entry := (symaddr Symbols.Ubsan.s_rt_zalloc)%Z.
Definition rtu_zfree_entry := (symaddr Symbols.Ubsan.s_rt_zfree)%Z.
Definition rtu_xmalloc_entry := (symaddr Symbols.Ubsan.s_rt_xmalloc)%Z.
Definition rtu_u8_entry := (symaddr Symbols.Ubsan.s_rt_u8)%Z.
Definition rtu_take_entry := (symaddr Symbols.Ubsan.s_rt_take)%Z.
Definition rtu_settings_decode_entry := (symaddr Symbols.Ubsan.s_rt_settings_decode)%Z.
Definition rtu_piece_entry := (symaddr Symbols.Ubsan.s_rt_piece)%Z.
Definition rtu_entry_entry := (symaddr Symbols.Ubsan.s_LLVMFuzzerTestOneInput)%Z.
Definition rtu_run_init_entry := (symaddr Symbols.Ubsan.s_run_init)%Z.
Definition rtu_deflate_step_entry := (symaddr Symbols.Ubsan.s_deflate_step)%Z.
Definition rtu_stream_done_entry := (symaddr Symbols.Ubsan.s_stream_done)%Z.
Definition rtu_run_end_entry := (symaddr Symbols.Ubsan.s_run_end)%Z.
Definition rtu_inflate_call_entry := (symaddr Symbols.Ubsan.s_inflate_call)%Z.

(** Callees outside the harness, in this image. *)
Definition rtu_malloc := (symaddr Symbols.Ubsan.s_default_malloc)%Z.
Definition rtu_free := (symaddr Symbols.Ubsan.s_free)%Z.
Definition rtu_abort := (symaddr Symbols.Ubsan.s_abort)%Z.
