(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): AMAIN = AddrAU.f_main (AUTO); ARA = (addr! (AddrAU.f_libc_start_main_stage2 + 0x44)) and AGP = AddrAU.l___global_pointer_ BY SYMBOL (their own ARA_eq / AGP_eq; BYTECMP: libc_start_main_stage2 AU == 11-15, 18/18), + the AddrEval import. *)
(*        (the both image layer,           ;             's        B2,                                  ): the three
   code constants main's family takes from the start-up's entry text, in a text of their own. A NEW text: it has no
   ASan template. In the ASan layer DUA/Sp/A_mainStmt and the main walks Require AS/MainEntry for AMAIN, ARA and AGP
   alone, and with it the whole start-up; here they Require this text, which stands on the address module only.
   - The literals are the ones of the carried Both/AS/MainEntry.v (l.26-28) in the same form.
   - AMAIN_eq, ARA_eq, AGP_eq tie each one to the address module's name by computation.
   - Both/DUA/Sp/A_j2pBase, which Requires Both/AS/MainEntry, proves the three equal to MainEntry's own: a drift
     between the two texts is a failed build there. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! (          RETARGET r1) *)
Open Scope Z_scope.

(** main's entry: cli.c's main in the both image *)
Definition AMAIN : Z := AddrAU.f_main.
(** main's return address: libc_start_main_stage2 + 0x44, the instruction after its call of main *)
Definition ARA : Z := (addr! (AddrAU.f_libc_start_main_stage2 + 0x44)).
(** the global pointer at main's entry *)
Definition AGP : Z := AddrAU.l___global_pointer_.

Lemma AMAIN_eq : AMAIN = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_main.
Proof. reflexivity. Qed.

Lemma ARA_eq : ARA = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_libc_start_main_stage2 + 0x44.
Proof. reflexivity. Qed.

Lemma AGP_eq : AGP = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.l___global_pointer_.
Proof. reflexivity. Qed.
