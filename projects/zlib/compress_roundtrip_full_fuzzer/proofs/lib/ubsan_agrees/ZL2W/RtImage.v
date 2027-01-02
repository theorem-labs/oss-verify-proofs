(** * ZL2W.RtImage — the round-trip harness's plain 1.3.1 image (zlib-98kb's Src_zlib_compress_roundtrip_full_fuzzer
      _repro) for the walks of the harness's own code (G-W;           ,           ).  The walk library (Lib.Tac) is
      image-generic except for Lib.Image's [psegs]; a walk of this image says [Notation psegs := RtImage.rt_psegs]. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World Require Import SrcO_zlib_compress_roundtrip_full_fuzzer_repro.

Definition rt_psegs : list Segment := SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments.

(** The harness's functions in this image (located from the build's own harness.o;                               ). *)
Definition rt_zalloc_entry := (symaddr Symbols.Plain.s_rt_zalloc)%Z.
Definition rt_zfree_entry := (symaddr Symbols.Plain.s_rt_zfree)%Z.
Definition rt_u16_entry := (symaddr Symbols.Plain.s_rt_u16)%Z.
Definition rt_settings_decode_entry := (symaddr Symbols.Plain.s_rt_settings_decode)%Z.
Definition rt_piece_entry := (symaddr Symbols.Plain.s_rt_piece)%Z.
Definition rt_entry_entry := (symaddr Symbols.Plain.s_LLVMFuzzerTestOneInput)%Z.
Definition run_init_entry := (symaddr Symbols.Plain.s_run_init)%Z.
Definition deflate_step_entry := (symaddr Symbols.Plain.s_deflate_step)%Z.
Definition stream_done_entry := (symaddr Symbols.Plain.s_stream_done)%Z.
Definition run_end_entry := (symaddr Symbols.Plain.s_run_end)%Z.
Definition inflate_call_entry := (symaddr Symbols.Plain.s_inflate_call)%Z.
