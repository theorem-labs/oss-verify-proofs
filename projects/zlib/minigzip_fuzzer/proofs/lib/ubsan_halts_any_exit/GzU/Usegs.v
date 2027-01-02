(** * GzU.Usegs — U2 loop (              , 2026-11-04): the constant t3k-ue-1 called [Lib.Image.usegs].
(* u2_text_fix_mu: image module and pc module moved to minigzip-ubsan (MU) *)

    k1r's [Lib.Image] defines only [psegs]; t3k-ue-1's also defined [usegs], with exactly this body.  The UBSan corpus
    names that constant in its statements, its proofs and its KReplay scripts (by full path), so it is renamed here, ONE
    constant for one constant: [GzU.Usegs.usegs] (path length = [Lib.Image.usegs]'s, so the length-prefixed replay
    tables keep every offset).  [GzU.UImage.usegs] stays a separate constant with the same body, as it was in t3k-ue-1. *)

From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.

Definition usegs : list Segment := Tgt_minigzip_fuzzer_ubsan.M.loaded_segments.
