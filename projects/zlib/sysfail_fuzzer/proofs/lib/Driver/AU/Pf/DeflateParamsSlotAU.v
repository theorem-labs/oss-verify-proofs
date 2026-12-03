(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA.

Definition hsd04 (slot:N) (z:zstrm) (ds:deflate_state) (n:Z) (d:DS) :=
  DeflatePrimeBodyA.hs09 d slot z ds n.
Definition held04 (d:DS) (slot:N) (z:zstrm) (ds:deflate_state) (n:Z) :=
  (slot<16)%N /\ nthN slot (d_h d) h_empty =
    {|h_kind:=DslZlib.K_DEF; h_p:=Some (ZO_def z ds); h_n:=n|}.
Notation room04 := DeflatePrimeBodyA.room09.
