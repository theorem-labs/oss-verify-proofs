(** * GzM.MRelW — the related runs of Gz/GzWrite (lps-gzio-model, 2026-10-21; E0's SIM_CALL_SOUND)

    The buffer rules first: fresh buffers (gz_init's), the reads of [out] below next_out (gz_comp's writes to the
    file), deflate's output landing at next_out, the input moving forward, the input appended at its end. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Export MRelW1 MRelW2.
