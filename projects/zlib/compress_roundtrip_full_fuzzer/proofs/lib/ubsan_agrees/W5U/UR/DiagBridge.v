(* p2u-reloc (       ): W5P/P/DiagBridge.v                                  -> W5U/UR/DiagBridge.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* unit-d            (diagnostics FPR / FWX / SWF / FWR + FWXO + EMIT,           s4 /        route (B)): the round
   trip's driver statements of W5P/P/Printf_stdio_iface (         's text: the 2^29 cap, Driver_rt.s_diag) and
   W5P/P/Stdio_iface, PROVED from the round trip's printf stack (gzio's live P/ moved to the round-trip image; its
   W5P/P/G files are read only by that stack). Each statement is the G stack's own statement by conversion: the G
   files W5P's statements unfold through are W5P's own texts or differ only in definitions these statements do not
   name. *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Stdio_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_closed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.F_fprintf.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.F_vfprintf_stdout.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.G.F_fwrite.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.G.F_towrite.

(** FWX: __fwritex to stderr *)
Theorem fwritex_stderr_rt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.fwritex_stderr_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_closed.fwritex_stderr_ok. Qed.

(** SWF: __stdio_write's flush of stderr *)
Theorem stdio_write_flush_rt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.stdio_write_flush_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_closed.stdio_write_flush_ok. Qed.

(** FWXO: __fwritex to stdout (Drv_target's) *)
Theorem fwritex_stdout_rt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.fwritex_stdout_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_closed.fwritex_stdout_ok. Qed.

(** FPR: fprintf(stderr, ..) of every diagnostic, at the round trip's 2^29 cap *)
Theorem fprintf_diag_rt : forall St : Type, @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.fprintf_diag_stmt St.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.F_fprintf.fprintf_diag_proof. Qed.

(** FWR: fwrite(.., stderr) of every fixed diagnostic *)
Theorem fwrite_diag_rt : forall St : Type, @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Stdio_iface.fwrite_diag_stmt St.
Proof.
  intros St.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.G.F_fwrite.fwrite_diag_proof St
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.G.F_towrite.towrite_proof).
Qed.

(** EMIT: the harness's printf to stdout (plugin.c's emit_printf) *)
Theorem emit_printf_rt : forall (St : Type) (get_so : _ -> _) (set_so : _ -> St -> St),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.emit_printf_stmt St get_so set_so.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.F_vfprintf_stdout.emit_printf_proof. Qed.
