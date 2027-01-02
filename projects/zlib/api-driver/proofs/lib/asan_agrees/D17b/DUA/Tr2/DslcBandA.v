(*                       (             's GETD       ; the ASan twin of            's                        ): the band the
   GETD additive editions (Zd/ZdStmt2GDA, Zi/A_igdwStmtGD) write inline is ArmStmtA's dsl.c statics band, and dsl_serialize's
   ser_win lies inside it. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DslcBandA. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
Open Scope Z_scope.

(** the inline band of the GETD editions is ArmStmtA.A_DSLC_LO .. A_DSLC_HI *)
Lemma dslc_band_eqA : ArmStmtA.A_DSLC_LO = AddrA.d_fa_n /\ ArmStmtA.A_DSLC_HI = AddrA.d_environ.
Proof. split; reflexivity. Qed.

(** dsl_serialize's dictionary buffer ser_win lies inside the band *)
Lemma ser_win_in_dslcA : AddrA.d_fa_n <= AddrA.d_ser_win /\ AddrA.d_ser_win + AddrA.dz_ser_win <= AddrA.d_environ.
Proof. lia. Qed.
