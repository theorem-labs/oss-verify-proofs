(** * EnoughRun_286_9_12 — the enough.c oracle cell (286, 9, 12), from EnoughCheck.v.

    SPLIT by                              one VM certificate per file,
    moved verbatim (statement and proof) so that no file builds for more than
    5 minutes.  Do not edit by hand: edit the script and re-run it. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_286_9_12 : enough_run 286 9 12 = Some (1910677623397, Some 800).
Proof. vm_cast_no_check (@eq_refl (option (Z * option Z)) (Some (1910677623397, Some 800))). Qed.
