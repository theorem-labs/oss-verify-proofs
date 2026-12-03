(* reloc-zl14g5 f5ec9a38bc9d1a44a536e446593af1e5 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition pstage : Z := (symaddr (Symbols.Plain.s_read_stage + 0x2dd0)%Z).
Definition ustage : Z := (symaddr (Symbols.Ubsan.s_read_stage + 0x3210)%Z).

Definition RSTAGE_LEN : Z := 65536.

