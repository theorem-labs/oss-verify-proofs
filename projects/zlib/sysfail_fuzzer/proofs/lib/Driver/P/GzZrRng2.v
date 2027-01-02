(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Open Scope Z_scope.

Lemma ranges_set_in : forall g b s s1, gz_ranges g -> gz_in g = Some (b, s) -> Forall (fun c => 0 <= c < 256) s1 ->
  gz_ranges (gz_set_in (Some (b, s1)) g).
Proof.
  intros g b s s1 Hr Ein HB. unfold gz_ranges in Hr |- *.
  destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                  & H20 & H21 & Hb & Hpb).
  do 21 (split; [assumption|]).
  split; [| exact Hpb].
  unfold gz_bytes_ok in Hb |- *. destruct Hb as (Hp & Hm & _ & Ho).
  split; [exact Hp|]. split; [exact Hm|]. split; [exact HB| exact Ho].
Qed.
