(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdPrimeA5.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdPrimeA5.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none). Same names. *)
(*              (ASan deflate, deflatePrime's whole call, part 5,           ): PRIME closed: ZdPrimeA4's statement
   with the _tr_flush_bits contract discharged by TrSmallF6a.tr_flush_bits_run6aF_ok.
                    , zlib 1.4: ZdPrimeA4's three rows of the 1.4 model (ZdPrimeA4.prime_deq14 / prime_rs14 /
   prime_rdi14: the DEQ, RS and RDI rows of Api14.deflatePrime14_m) pass through as this section's hypotheses
   (1.3.1: the one RDI row ZdRdiStmtU.RDI_PRIME; the other two were U's lemmas over the 1.3.1 row). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrSmallF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmt2A ZdPrimeA4.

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
