(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 125 of its 217 lines of code are new or changed and 529 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzM/MStdio.v of this fuzz target, with its module paths changed. *)
(** * GzM.MStdio — the source's stdio specs for any state and any assertion that bounds stdout's buffer


    The source proves its stdio model safe at [PState] with its allocator invariant ([Spec.ModelInv]'s
    [wv_body_GI] .. [stderr_fwrite_GI]).  The proofs use only two facts of that invariant: it bounds stdout's
    buffer ([so_ok]) and it survives setting stdout to a bounded buffer.  Here they are stated for any state
    [St] with stdout's getter / setter and any assertion [R] with those two facts, so the gz model side uses them
    on [GzSt.GSt] with its own assertions (the driver's, with and without read_all's fd).  The stdio system calls
    leave lps's model as it was ([Lib.Decode.nstep_dec_writev], [nstep_dec_ioctl]), so [R] needs nothing about
    the model. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Stdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(** [so_ok] of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v: stdout's buffer in range. *)
Definition so_ok (so : stdout_st) : Prop := zlength (so_buf so) <= STDOUT_BUFSIZ.

(** The list arithmetic of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v. *)
Lemma ms_zlength_app {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma ms_zlength_skipn_le : forall {A} n (l : list A), zlength (skipn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite length_skipn. lia. Qed.
Lemma ms_zlength_firstn_le : forall {A} n (l : list A), zlength (firstn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite length_firstn. lia. Qed.
Lemma ms_zlength_zdrop : forall n (l : list Z), 0 <= n <= zlength l -> zlength (zdrop n l) = zlength l - n.
Proof. intros. unfold zdrop, zlength in *. rewrite length_skipn. lia. Qed.
Lemma ms_length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma ms_zlength_concat_to_bytes : forall iovs,
  Z.of_nat (length (concat (map to_bytes iovs))) = iov_total iovs.
Proof.
  intros iovs. unfold iov_total, zlength. induction iovs as [|a iovs IH]; cbn [map concat]; [reflexivity|].
  rewrite !length_app, ms_length_to_bytes. lia.
Qed.

Lemma ms_iov_total_nonneg : forall iovs, 0 <= iov_total iovs.
Proof. intros. unfold iov_total, zlength. lia. Qed.

Lemma ms_iov_total_cons : forall a rest, iov_total (a :: rest) = zlength a + iov_total rest.
Proof. intros. unfold iov_total. cbn [concat]. rewrite ms_zlength_app. reflexivity. Qed.
Lemma ms_iov_total_nil : iov_total [] = 0.
Proof. reflexivity. Qed.

Lemma ms_iov_total_advance : forall iovs k, (length iovs <= 2)%nat -> 0 <= k < iov_total iovs ->
  iov_total (iov_advance iovs k) = iov_total iovs - k /\ (length (iov_advance iovs k) <= 2)%nat.
Proof.
  intros [|a [|b [|c rest]]] k Hn Hk; cbn [length] in Hn; try lia.
  - rewrite ms_iov_total_nil in Hk. lia.
  - unfold iov_advance. rewrite ms_iov_total_cons, ms_iov_total_nil in *.
    destruct (Z.ltb_spec (zlength a) k); [lia|].
    rewrite ms_iov_total_cons, ms_iov_total_nil. rewrite ms_zlength_zdrop; [|lia]. cbn [length]. lia.
  - unfold iov_advance. rewrite !ms_iov_total_cons, ms_iov_total_nil in *.
    assert (0 <= zlength b) by (unfold zlength; lia). assert (0 <= zlength a) by (unfold zlength; lia).
    destruct (Z.ltb_spec (zlength a) k).
    + rewrite ms_iov_total_cons, ms_iov_total_nil. rewrite ms_zlength_zdrop; [|lia]. cbn [length]. lia.
    + rewrite !ms_iov_total_cons, ms_iov_total_nil. rewrite ms_zlength_zdrop; [|lia]. cbn [length]. lia.
Qed.

Section StdioR.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable R : @assn St.
Hypothesis R_so : forall s mo, R s mo -> so_ok (get_so s).
Hypothesis R_set : forall s mo v, R s mo -> so_ok v -> R (set_so v s) mo.
Hypothesis get_set : forall v s, get_so (set_so v s) = v.

Lemma wv_body_R : forall fd iovs, iov_total iovs < 2^63 -> (length iovs <= 2)%nat ->
  mspec R (wv_body fd iovs)
        (fun r s mo => R s mo /\
           match r with
           | inl iovs' => iov_total iovs' < iov_total iovs /\ 0 <= iov_total iovs' /\ (length iovs' <= 2)%nat
           | inr _ => True
           end).
Proof.
  intros fd iovs Hlen Hn. unfold wv_body.
  apply mspec_bind with (Q1 := fun k s mo => R s mo /\ ((iov_total iovs = 0 /\ k = 0) \/ 1 <= k <= iov_total iovs)).
  - apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (ms_iov_total_nonneg iovs) as Hnn.
    assert (Hb : Z.of_nat (length (concat (map to_bytes iovs))) < 2^64) by (rewrite ms_zlength_concat_to_bytes; lia).
    pose proof (nstep_dec_writev fd _ mo rsp mo' evs Hb Hst) as (-> & k & Hdec & Hk & Hk0 & _).
    rewrite ms_zlength_concat_to_bytes in Hdec. exists (Z.of_nat k). split; [exact Hdec|].
    split; [exact Ho|].
    pose proof (ms_zlength_concat_to_bytes iovs) as Ht.
    destruct (Nat.eq_dec k 0) as [->|NE].
    + left. split; [|reflexivity]. destruct Hk0 as [Hk0 _]. rewrite (Hk0 eq_refl) in Ht. cbn in Ht. lia.
    + right. lia.
  - intros k. apply mspec_if; intros C.
    + apply mspec_ret. intros s mo [Ho _]. split; [exact Ho| exact I].
    + apply Z.eqb_neq in C. apply mspec_ret. intros s mo [Ho Hk]. split; [exact Ho|].
      destruct Hk as [[H0 ->]|Hk]; [lia|].
      destruct (ms_iov_total_advance iovs k Hn ltac:(lia)) as [E Hn']. rewrite E. splits; lia.
Qed.

Lemma stdio_writev_R : forall fd buf bs, zlength buf + zlength bs < 2^63 ->
  mspec R (stdio_writev fd buf bs) (fun _ => R).
Proof.
  intros fd buf bs Hlen. unfold stdio_writev.
  assert (Ht : iov_total (iov_start buf bs) = zlength buf + zlength bs /\ (length (iov_start buf bs) <= 2)%nat).
  { unfold iov_start. destruct buf; rewrite ?ms_iov_total_cons, ?ms_iov_total_nil; cbn [length]; split; try lia.
    change (zlength (@nil Z)) with 0. lia. }
  destruct Ht as [Ht Hn].
  eapply mspec_pre.
  - apply (mspec_loop (wv_body fd)
             (fun iovs st mo => R st mo /\ iov_total iovs <= zlength buf + zlength bs /\ 0 <= iov_total iovs
                                /\ (length iovs <= 2)%nat)
             (fun _ => R) (fun iovs => Z.to_nat (iov_total iovs))).
    + intros iovs. apply mspec_pointwise. intros s0 mo0 (Ho & Hle & Hnn & Hn2).
      eapply mspec_conseq; [apply wv_body_R; [lia| exact Hn2]| intros s' mo' [-> ->]; exact Ho|].
      intros [iovs'|[]] s' mo' [Ho' Hr]; [|exact Ho'].
      split; [splits; [exact Ho'| lia | lia | lia]| lia].
    + unfold WV_FUEL. lia.
  - intros s0 mo Ho. split; [exact Ho|]. rewrite Ht. pose proof (ms_iov_total_nonneg (iov_start buf bs)).
    splits; [lia| lia| exact Hn].
Qed.

Lemma upd_so_R : forall f,
  mspec (fun s mo => R s mo /\ so_ok (f (get_so s))) (upd_so get_so set_so f)
        (fun _ s mo => R s mo /\ exists so0, get_so s = f so0).
Proof.
  intros f. unfold upd_so. apply mspec_upd'. intros s mo [Ho Hok].
  split; [apply R_set; [exact Ho| exact Hok]|]. exists (get_so s). apply get_set.
Qed.

Lemma rd_so_R : forall (P : @assn St), mspec P (rd_so get_so) (fun so s mo => P s mo /\ so = get_so s).
Proof.
  intros P. unfold rd_so. eapply mspec_bind; [apply mspec_get|]. intros s0. apply mspec_ret.
  intros s mo [-> Ho]. split; [exact Ho| reflexivity].
Qed.

Lemma stdout_stdio_write_R : forall s, zlength s < 2^62 ->
  mspec R (stdout_stdio_write get_so set_so s) (fun _ s mo => R s mo /\ so_buf (get_so s) = []).
Proof.
  intros s Hs. unfold stdout_stdio_write. eapply mspec_bind; [apply rd_so_R|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. pose proof (R_so _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  eapply mspec_seq. { eapply mspec_pre; [apply stdio_writev_R; unfold zlength in *; lia|]. intros s' mo' [-> ->]; exact Ho. }
  intros _. eapply mspec_conseq; [apply upd_so_R| |].
  - intros s' mo' Ho'. split; [exact Ho'|]. unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s' mo' [Ho' [so0 E]]. split; [exact Ho'|]. rewrite E. reflexivity.
Qed.

Lemma stdout_writefn_R : forall s, zlength s < 2^62 ->
  mspec R (stdout_writefn get_so set_so s) (fun _ s mo => R s mo /\ so_buf (get_so s) = []).
Proof.
  intros s Hs. unfold stdout_writefn. eapply mspec_bind; [apply rd_so_R|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->].
  eapply mspec_seq with (R := R).
  - destruct (so_first (get_so s1)).
    + eapply mspec_seq.
      { eapply mspec_conseq; [apply upd_so_R| |];
          [intros s' mo' [-> ->]; split; [exact Ho| exact (R_so _ _ Ho)]| intros [] s' mo' [H _]; exact H]. }
      intros _. eapply mspec_bind with (Q1 := fun r s mo => R s mo /\ match r with SErr _ => True | SVal _ => False end).
      * apply mspec_sys. intros s' mo' Ho'. split; [exact I|]. intros rsp mo'' evs Hst.
        pose proof (nstep_dec_ioctl 1 TIOCGWINSZ mo' rsp mo'' evs Hst) as (Hdec & -> & _).
        eexists. split; [exact Hdec|]. split; [exact Ho'| exact I].
      * intros [e|v]; [| intros s' mo' [_ []]].
        eapply mspec_conseq; [apply upd_so_R| |];
          [intros s' mo' [H _]; split; [exact H| exact (R_so _ _ H)]| intros [] s' mo' [H _]; exact H].
    + apply mspec_ret. intros s' mo' [-> ->]; exact Ho.
  - intros _. apply stdout_stdio_write_R. exact Hs.
Qed.

Lemma stdout_towrite_R : mspec R (stdout_towrite get_so set_so) (fun _ => R).
Proof.
  unfold stdout_towrite. eapply mspec_conseq; [apply upd_so_R| |].
  - intros s mo Ho. split; [exact Ho|]. pose proof (R_so _ _ Ho) as Hok. destruct (so_active (get_so s)); [exact Hok|].
    unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s mo [H _]; exact H.
Qed.

Lemma stdout_fwritex_R : forall s, zlength s < 2^62 ->
  mspec R (stdout_fwritex get_so set_so s) (fun _ => R).
Proof.
  intros s Hs. unfold stdout_fwritex.
  eapply mspec_seq; [apply stdout_towrite_R|]. intros _.
  eapply mspec_bind; [apply rd_so_R|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. pose proof (R_so _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  apply mspec_if; intros C1.
  { eapply mspec_conseq; [apply stdout_writefn_R; exact Hs| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H]. }
  apply Z.ltb_ge in C1.
  destruct (so_lbf_nl (get_so s1)).
  - set (i := after_last_nl s).
    eapply mspec_seq with (R := fun s' mo => R s' mo /\ zlength (so_buf (get_so s')) + zlength (skipn (Z.to_nat i) s) <= STDOUT_BUFSIZ).
    + destruct (0 <? i).
      * eapply mspec_conseq; [apply stdout_writefn_R; pose proof (ms_zlength_firstn_le (Z.to_nat i) s); lia
                             | intros s' mo' [-> ->]; exact Ho|].
        intros [] s' mo' [H Hb]. split; [exact H|]. rewrite Hb. pose proof (ms_zlength_skipn_le (Z.to_nat i) s).
        unfold zlength, STDOUT_BUFSIZ in *; cbn; lia.
      * apply mspec_ret. intros s' mo' [-> ->]. split; [exact Ho|]. pose proof (ms_zlength_skipn_le (Z.to_nat i) s).
        unfold STDOUT_BUFSIZ in *; lia.
    + intros _. eapply mspec_conseq; [apply upd_so_R| |]; [| intros [] s' mo' [H _]; exact H].
      intros s' mo' [H Hb]. split; [exact H|]. unfold so_ok. cbn. rewrite ms_zlength_app. exact Hb.
  - eapply mspec_conseq; [apply upd_so_R| |]; [| intros [] s' mo' [H _]; exact H].
    intros s' mo' [-> ->]. split; [exact Ho|]. unfold so_ok. cbn. rewrite ms_zlength_app. unfold STDOUT_BUFSIZ in *; lia.
Qed.

Lemma out_pieces_R : forall ps, Forall (fun p => zlength p < 2^62) ps ->
  mspec R (out_pieces get_so set_so ps) (fun _ => R).
Proof.
  intros ps Hps. induction Hps as [|p ps Hp Hps IH]; cbn [out_pieces].
  - apply mspec_ret. intros s mo H; exact H.
  - eapply mspec_seq; [apply stdout_fwritex_R; exact Hp|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_R : forall ps, Forall (fun p => zlength p < 2^62) ps ->
  mspec R (stdout_vprintf get_so set_so ps) (fun _ => R).
Proof.
  intros ps Hps. unfold stdout_vprintf. eapply mspec_seq; [apply stdout_towrite_R|]. intros _. apply out_pieces_R. exact Hps.
Qed.

Lemma stdout_exit_flush_R : mspec R (stdout_exit_flush get_so set_so) (fun _ => R).
Proof.
  unfold stdout_exit_flush. eapply mspec_bind; [apply rd_so_R|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. destruct (0 <? _).
  - eapply mspec_conseq; [apply stdout_writefn_R; unfold zlength; cbn; lia| intros s' mo' [-> ->]; exact Ho
                         | intros [] s' mo' [H _]; exact H].
  - apply mspec_ret. intros s' mo' [-> ->]; exact Ho.
Qed.

Lemma stderr_pieces_R : forall ps buf, zlength buf <= INTERNAL_BUFSIZ -> Forall (fun p => zlength p < 2^62) ps ->
  mspec R (stderr_pieces buf ps) (fun buf' s mo => R s mo /\ zlength buf' <= INTERNAL_BUFSIZ).
Proof.
  intros ps. induction ps as [|p ps IH]; intros buf Hbuf Hps; cbn [stderr_pieces].
  - apply mspec_ret. intros s mo H. auto.
  - inversion Hps; subst. unfold INTERNAL_BUFSIZ in *. apply mspec_if; intros C.
    + eapply mspec_seq; [apply stdio_writev_R; unfold zlength in *; lia|]. intros _.
      apply IH; [unfold zlength; cbn; lia| assumption].
    + apply Z.ltb_ge in C. apply IH; [rewrite ms_zlength_app; lia| assumption].
Qed.

Lemma stderr_fprintf_R : forall ps, Forall (fun p => zlength p < 2^62) ps ->
  mspec R (stderr_fprintf ps) (fun _ => R).
Proof.
  intros ps Hps. unfold stderr_fprintf.
  eapply mspec_bind; [apply stderr_pieces_R; [unfold zlength, INTERNAL_BUFSIZ; cbn; lia| exact Hps]|].
  intros buf. apply mspec_pointwise. intros s1 mo1 [Ho Hb]. unfold INTERNAL_BUFSIZ in Hb.
  eapply mspec_pre; [apply stdio_writev_R; unfold zlength in *; cbn; lia|]. intros s mo [-> ->]; exact Ho.
Qed.

Lemma stderr_fwrite_R : forall s, zlength s < 2^62 -> mspec R (stderr_fwrite s) (fun _ => R).
Proof.
  intros s Hs. unfold stderr_fwrite. apply mspec_if; intros _; [|apply mspec_ret; intros s0 mo H; exact H].
  apply stdio_writev_R. unfold zlength in *; cbn; lia.
Qed.

End StdioR.
