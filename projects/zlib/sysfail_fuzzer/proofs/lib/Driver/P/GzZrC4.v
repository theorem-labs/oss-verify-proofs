(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzWriteRun GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Lemma comp_lfr : forall garb g flush,
  GzRunFacts.gz_lfr garb (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).
Proof. intros garb g flush. exact (proj1 (proj2 (GzWriteRunPf.gz_write_lfr garb g flush 0 [] 0))). Qed.

Lemma zero_loop_lfr : forall garb f first g,
  GzRunFacts.gz_lfr garb (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f first g).
Proof.
  intros garb f. induction f as [|f IH]; intros first g.
  - cbn [zero_loop]. apply GzRunFacts.gz_lfr_ret.
  - cbn [zero_loop]. cbv zeta.
    apply (GzRunFacts.gz_lfr_bind garb
             (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                          (gz_set_next_in (GpBuf 0)
                             (gz_set_avail_in (if gz_skip g <? gz_size g then gz_skip g else gz_size g)
                                (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                                     (repeat 0 (Z.to_nat (if gz_skip g <? gz_size g then gz_skip g else gz_size g))))) g
                                 else g))) ZW_NO_FLUSH)).
    + apply comp_lfr.
    + intros [r g2]. cbv beta iota zeta.
      destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
      destruct (_ =? 0); [apply GzRunFacts.gz_lfr_ret| apply IH].
Qed.
