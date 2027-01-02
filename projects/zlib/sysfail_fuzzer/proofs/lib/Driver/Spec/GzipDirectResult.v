(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzWokC GzCompModelL.
Open Scope Z_scope.

Lemma direct_well_formed g ext k :
  gz_size g <> 0 -> 0 < gz_avail_in g -> 0 <= k <= gz_avail_in g -> GzWriteRun.gz_wokwc g ->
  let result := fst (GzWrite_m.in_adv (gz_set_again 0 g) ext k) in
  GzWriteRun.gz_wokwc result /\ (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw result).
Proof.
  intros size positive count (relaxed & extra) result.
  replace result with (gz_set_avail_in (gz_avail_in g - k)
    (gz_set_next_in (GzWrite_m.ptr_add (gz_next_in g) k) (gz_set_again 0 g))) by reflexivity.
  destruct (gz_next_in g) as [q|a] eqn:ptr; cbn [GzWrite_m.ptr_add].
  - split.
    + split; [|exact extra]. destruct (Z.eq_dec k (gz_avail_in g)) as [->|partial].
      * rewrite Z.sub_diag. exact (GzCompModelL.wokc_dirdone g q relaxed size ptr positive).
      * apply GzCompModelL.wokc_dir_step; [exact relaxed|exact size|exact ptr|lia|now left].
    + intros strict. destruct (Z.eq_dec k (gz_avail_in g)) as [->|partial].
      * rewrite Z.sub_diag. pose proof strict as [(mode & want & bound & dir & skip & again & reset & finish & empty & init) _].
        destruct (init size) as (sz & buf & cases & _).
        destruct cases as [[zero _]|(q' & next & offset & avail & room)]; [lia|].
        rewrite ptr in next. injection next as <-. apply GzCompModelL.wok_dirdone; try assumption; lia.
      * split; [|exact extra]. apply GzCompModelL.wok_dir_step; [exact (proj1 strict)|exact size|exact ptr|lia|now left].
  - split.
    + split; [|exact extra].
      destruct relaxed as (mode & want & bound & dir & skip & again & reset & finish & empty & init).
      refine (conj mode (conj want (conj bound (conj dir (conj skip (conj (or_introl eq_refl) (conj reset (conj finish _)))))))).
      split; [intros zero; contradiction|]. intros _. destruct (init size) as (sz & buf & _ & rest).
      refine (conj sz (conj buf (conj _ rest))). left. now exists (a + k).
    + intros [(mode & want & bound & dir & skip & again & reset & finish & empty & init) _].
      destruct (init size) as (_ & _ & [[zero _]|(q & next & _)] & _); [lia|congruence].
Qed.

 
Lemma retry_well_formed g ext k (retry : bool) :
  gz_size g <> 0 -> 0 < gz_avail_in g -> 0 <= k <= gz_avail_in g -> GzWriteRun.gz_wokwc g ->
  let result := fst (GzWrite_m.in_adv (gz_set_again (if retry then 1 else 0) g) ext k) in
  GzWriteRun.gz_wokwc result /\ (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw result).
Proof.
  intros size positive count relaxed result.
  destruct (direct_well_formed g ext k size positive count relaxed) as [[ok extra] strict].
  assert (flag : (if retry then 1 else 0) = 0 \/ (if retry then 1 else 0) = 1) by (destruct retry; auto).
  split.
  - split; [|exact extra]. destruct ok as (mode & want & bound & dir & skip & old & reset & finish & rest).
    exact (conj mode (conj want (conj bound (conj dir (conj skip (conj flag (conj reset (conj finish rest)))))))).
  - intros previous. destruct (strict previous) as [(mode & want & bound & dir & skip & old & reset & finish & rest) extra'].
    split; [|exact extra']. exact (conj mode (conj want (conj bound (conj dir (conj skip (conj flag (conj reset (conj finish rest)))))))).
Qed.
