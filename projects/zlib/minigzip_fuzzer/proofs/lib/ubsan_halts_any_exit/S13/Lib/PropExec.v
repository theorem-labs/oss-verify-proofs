(* mmap-port move297 (gzio): this copy (S13/Lib/PropExec.v, frozen 4cbdddfe after the port road) is replaced by a
   re-export of the ported main Lib/PropExec.v (which re-exports Common/PropExec and page_round_up_Z_le). The copy's
   one other name, build_stack_bytes_within_span, was REPLACED in the main line by length_entry_stack_image_launch. *)
Require Export OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.PropExec.
