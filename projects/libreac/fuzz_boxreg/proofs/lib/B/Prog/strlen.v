(* Modified by Theorem Labs, 2026-10: copied from plugin-hostd/fuzz_reply to libreac/fuzz_boxreg's asan-ubsan tree lib/B: module paths changed, no other change. *)
(* Ported from: proofs/omx-clap-core/fuzz_state/lib/A/Prog/strlen.v.
   Changes (a Theorem Labs lane, 2026-10-29): module path fuzz_state -> fuzz_reply; no address numerals. *)
From OSSVerify.Proofs.libreac.fuzz_boxreg.lib.B.Prog Require Import strlen_c.
From OSSVerify.Proofs.libreac.fuzz_boxreg.lib.B Require R_strlen.

Theorem strlen_holds : strlen_contract.
Proof. exact R_strlen.strlen_spec. Qed.
