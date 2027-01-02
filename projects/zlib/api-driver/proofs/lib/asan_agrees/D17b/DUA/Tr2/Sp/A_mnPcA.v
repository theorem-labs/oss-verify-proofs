(*                           (             ,                  ,            1.c /    ;           ): NEW, the r2 ASan
   (            ) twin of          's AU                             the three code constants cli.c's main family takes
   from the start-up's entry text (tree T's D17b/DUA/Sp/A_mainStmt reads them off D17b/AS/MainEntry, which r2 does not
   have). Symbol plus offset only, no literal from tree A1 or tree T:
   - AMAIN = AddrA.f_main;
   - ARA = AddrA.f_libc_start_main_stage2 + 0x44, the instruction after stage 2's call of main (tree T's MainEntry l.36,
     same offset:                     api-driver.asan libc_start_main_stage2 "equal" to 17b, 72 bytes);
   - AGP = AddrA.l___global_pointer_.
   AMAIN_eq / ARA_eq / AGP_eq tie each one to the address module's name by computation, as the AU text.
   No admitted proof, no axiom, no parameter. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Open Scope Z_scope.

(** main's entry: cli.c's main in the r2 ASan image *)
Definition AMAIN : Z := AddrA.f_main.
(** main's return address: libc_start_main_stage2 + 0x44, the instruction after its call of main *)
Definition ARA : Z := (addr! (AddrA.f_libc_start_main_stage2 + 0x44)).
(** the global pointer at main's entry *)
Definition AGP : Z := AddrA.l___global_pointer_.

Lemma AMAIN_eq : AMAIN = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.f_main.
Proof. reflexivity. Qed.

Lemma ARA_eq : ARA = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.f_libc_start_main_stage2 + 0x44.
Proof. reflexivity. Qed.

Lemma AGP_eq : AGP = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.l___global_pointer_.
Proof. reflexivity. Qed.
