(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmStmtA.
Open Scope Z_scope.

 
Lemma dslc_band_eqA : ArmStmtA.A_DSLC_LO = AddrA.d_fa_n /\ ArmStmtA.A_DSLC_HI = AddrA.d_environ.
Proof. split; reflexivity. Qed.

 
Lemma ser_win_in_dslcA : AddrA.d_fa_n <= AddrA.d_ser_win /\ AddrA.d_ser_win + AddrA.dz_ser_win <= AddrA.d_environ.
Proof. lia. Qed.
