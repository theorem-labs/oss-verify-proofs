(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a.
Local Open Scope Z_scope.

Lemma arrays_agree_out6aF : forall F m m' S s,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_arrays OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m S s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F m m' ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F x -> ~ (S + 212 <= x < S + 5881)) ->
  0 <= S -> S + 5968 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_arrays OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' S s.
Proof.
  intros F m m' S s H Hag HF HS0 HS1.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). unfold dsl_arrays.
  repeat split;
    first [ eapply cells_agree_out; [exact Hag | intros x Hx Hin; apply (HF x Hin); lia | cbn; lia | lia | lia | eassumption]
          | intros j Hj; eapply cell_agree_out; [exact Hag | intros x Hx Hin; apply (HF x Hin); cbn in Hx; lia | lia | cbn; lia | apply A6; exact Hj] ].
Qed.
