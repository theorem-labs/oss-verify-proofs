(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdPrimeA5.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdPrimeA5.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   every function this text walks is EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build (same size
   and instruction count; the differing instructions are PC-relative pairs forming the same objects). port_r4: no WARN / NAME /
   GONE line; retarget_r5: no image literal (output = port). Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdPrimeA5.v (b5 (                ), seat of             ,           ), handed in in
                            NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (ASan deflate, deflatePrime's whole call, part 5,           ): PRIME closed: ZdPrimeA4's statement
   with the _tr_flush_bits contract discharged by TrSmallF6a.tr_flush_bits_run6aF_ok.
                    , zlib 1.4: ZdPrimeA4's three rows of the 1.4 model (ZdPrimeA4.prime_deq14 / prime_rs14 /
   prime_rdi14: the DEQ, RS and RDI rows of Api14.deflatePrime14_m) pass through as this section's hypotheses
   (1.3.1: the one RDI row ZdRdiStmtU.RDI_PRIME; the other two were U's lemmas over the 1.3.1 row). *)
(*                               , ADDITIVE (                            ,          's ZdReset2A5 pattern): Section C's
   deflatePrime_stmtA_closed : ZdStmt2A.deflatePrime_stmtA, THE CLOSED AU deflatePrime LAW (Context {rc} only, no
   hypothesis), for            's PS_deflatePrime_stmtA and the AU site proof's PRIME. deflatePrime_stmtA_ok (Section PR)
   is unchanged. Its three 1.4 model rows are discharged by PLACED DU model lemmas, used as placed (exact checks them):
   - DEQ_P14 : ZdPrimeA4.prime_deq14 by D17b/DU/Zd/ZdRows14U.v deq_prime14_core (the same statement);
   - RS_P14 : ZdPrimeA4.prime_rs14 by D17b/DU/Zd/ZdRows14U.v RS_prime14 (over DU/Zd/ZdRdiStmtU.rdi_r4): it holds BY
     CONVERSION (rdi_r4 is ZdRepA's dsk_ranges4A /\ dsk_legalA /\ dsk_symA), no unfold beyond what `exact` typechecks;
   - RDI_P14 : ZdPrimeA4.prime_rdi14 by D17b/DU/Zd/ZdRdiPostTPU.v rdi_prime : DU/Zd/ZdRdiStmtU.RDI_PRIME (the 1.4 row). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrSmallF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U ZdRdiPostTPU.   (*               the closed law's three rows *)

Section PR.
Context {rc : runConstT}.
Hypothesis DEQ_P14 : ZdPrimeA4.prime_deq14.
Hypothesis RS_P14 : ZdPrimeA4.prime_rs14.
Hypothesis RDI_P14 : ZdPrimeA4.prime_rdi14.   (* W4c *)

Theorem deflatePrime_stmtA_ok : ZdStmt2A.deflatePrime_stmtA.
Proof.
  apply (ZdPrimeA4.deflatePrime_stmtA_of_TFB DEQ_P14 RS_P14 RDI_P14). intros fx.
  exact TrSmallF6a.tr_flush_bits_run6aF_ok.
Qed.

End PR.

(**              (                            ): the closed law, no hypothesis (see the header) *)
Section C.
Context {rc : runConstT}.

Theorem deflatePrime_stmtA_closed : ZdStmt2A.deflatePrime_stmtA.
Proof.
  apply deflatePrime_stmtA_ok.
  - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_prime14_core.
  - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.RS_prime14.
  - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime.
Qed.

End C.
