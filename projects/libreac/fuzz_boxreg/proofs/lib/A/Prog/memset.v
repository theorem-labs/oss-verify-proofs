(* Modified by Theorem Labs, 2026-10: copied from plugin-hostd/fuzz_reply to libreac/fuzz_boxreg: module paths changed, no other change. *)
(* Ported from: proofs/omx-clap-core/fuzz_state/lib/A/Prog/memset.v.
   Changes (a Theorem Labs lane, 2026-10-29): module path fuzz_state -> fuzz_reply; no address numerals. *)
From OSSVerify.Proofs.libreac.fuzz_boxreg.lib.A.Prog Require Import memset_c.
From OSSVerify.Proofs.libreac.fuzz_boxreg.lib.A Require R_memset.

Theorem memset_holds : memset_contract.
Proof. exact R_memset.memset_spec. Qed.
