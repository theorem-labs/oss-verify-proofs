(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDetStdio.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 157 of its 284 lines of code are new or changed and 115 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/ubsan_agrees_alloc_forced_only/PlainE0/GzEq/PDStdio.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzCanon PDW PDNodes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma evw_app : forall fd l1 l2, evw fd (l1 ++ l2) = evw fd l1 ++ evw fd l2.
Proof. intros. unfold evw. apply map_app. Qed.

Lemma concat_iov_start : forall buf s, concat (iov_start buf s) = buf ++ s.
Proof. intros [|b buf] s; cbn; [rewrite app_nil_r; reflexivity| rewrite app_nil_r; reflexivity]. Qed.

Lemma length_iov_start : forall buf s, (length (iov_start buf s) <= 2)%nat.
Proof. intros [|b buf] s; cbn; lia. Qed.

Lemma zlen_app : forall {A} (l1 l2 : list A), zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. intros. unfold zlength. rewrite length_app. lia. Qed.

Lemma iov_advance_concat : forall iovs k, (length iovs <= 2)%nat -> 0 < k < zlength (concat iovs) ->
  concat (iov_advance iovs k) = skipn (Z.to_nat k) (concat iovs) /\ (length (iov_advance iovs k) <= 2)%nat.
Proof.
  intros [|a [|b [|c rest]]] k Hn Hk; cbn [length] in Hn; try lia.
  - cbn in Hk. unfold zlength in Hk. cbn in Hk. lia.
  - cbn [concat] in *. rewrite app_nil_r in *. unfold iov_advance.
    destruct (Z.ltb_spec (zlength a) k); [lia|]. cbn [concat length]. rewrite app_nil_r. split; [reflexivity| lia].
  - cbn [concat] in *. rewrite app_nil_r in *. unfold iov_advance.
    destruct (Z.ltb_spec (zlength a) k).
    + cbn [concat length]. rewrite app_nil_r. unfold zdrop. split; [|lia].
      unfold zlength in *. rewrite skipn_app. rewrite (skipn_all2 (n := Z.to_nat k) a) by lia. cbn [app].
      f_equal. lia.
    + cbn [concat length]. unfold zdrop. rewrite app_nil_r. split; [|lia].
      unfold zlength in *. rewrite skipn_app. replace (Z.to_nat k - length a)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma evw_firstn_skipn : forall fd n l, evw fd (firstn n l) ++ evw fd (skipn n l) = evw fd l.
Proof. intros. rewrite <- evw_app, firstn_skipn. reflexivity. Qed.

Section Stdio.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable X : list event -> Prop.

Local Notation mspecG := (mspecW no_enomemG X).

Lemma wv_body_W : forall fd iovs T (Kt : St -> Model -> list bool -> Prop),
  (length iovs <= 2)%nat -> zlength (concat iovs) < 2^62 ->
  mspecG (fun s mo w tr => Kt s mo w /\ tr ++ evw fd (concat iovs) = T) (wv_body fd iovs)
    (fun r s mo w tr => Kt s mo w /\ match r with
       | inr _ => tr = T
       | inl iovs' => tr ++ evw fd (concat iovs') = T /\ (length iovs' <= 2)%nat /\ zlength (concat iovs') < 2^62
       end).
Proof.
  intros fd iovs T Kt Hn Hl. unfold wv_body.
  eapply mspecW_bind with (Q1 := fun k s mo w tr => Kt s mo w /\ ((iov_total iovs = 0 /\ k = 0) \/ 1 <= k <= iov_total iovs)
                                   /\ tr ++ evw fd (skipn (Z.to_nat k) (concat iovs)) = T).
  { apply msysW_plain; [exact I| reflexivity|].
    intros s mo w tr rsp mo' evs k [HK HT] Hst Hd.
    destruct (stepG_writev fd iovs mo w rsp mo' evs k ltac:(lia) Hst Hd) as (-> & Hk & ->).
    split; [exact HK|]. split; [exact Hk|]. rewrite <- app_assoc, evw_firstn_skipn. exact HT. }
  intros k. apply mspecW_if; intros Hc.
  - apply mspecW_ret. intros s mo w tr (HK & _ & HT). split; [exact HK|]. apply Z.eqb_eq in Hc.
    rewrite Hc in HT. unfold iov_total, zlength in HT. rewrite Nat2Z.id, skipn_all, app_nil_r in HT. exact HT.
  - apply mspecW_ret. intros s mo w tr (HK & Hk & HT). split; [exact HK|]. apply Z.eqb_neq in Hc.
    assert (Hk' : 0 < k < zlength (concat iovs)) by (unfold iov_total in *; lia).
    destruct (iov_advance_concat iovs k Hn Hk') as [Hc' Hn']. rewrite Hc'. split; [exact HT|]. split; [exact Hn'|].
    unfold zlength in *. rewrite length_skipn. lia.
Qed.

Lemma stdio_writev_W : forall fd buf bs tr0 (Kt : St -> Model -> list bool -> Prop),
  zlength (buf ++ bs) < 2^62 ->
  mspecG (fun s mo w tr => Kt s mo w /\ tr = tr0) (stdio_writev fd buf bs)
               (fun _ s mo w tr => Kt s mo w /\ tr = tr0 ++ evw fd (buf ++ bs)).
Proof.
  intros fd buf bs tr0 Kt Hl. unfold stdio_writev.
  eapply mspecW_pre.
  - apply (mspecW_loop no_enomemG X (wv_body fd)
             (fun iovs s mo w tr => Kt s mo w /\ tr ++ evw fd (concat iovs) = tr0 ++ evw fd (buf ++ bs)
                                  /\ (length iovs <= 2)%nat /\ zlength (concat iovs) < 2^62)
             (fun _ s mo w tr => Kt s mo w /\ tr = tr0 ++ evw fd (buf ++ bs))).
    intros iovs. apply mspecW_pointwise. intros s mo w tr (HK & HT & Hn & Hz).
    eapply mspecW_conseq; [apply (wv_body_W fd iovs (tr0 ++ evw fd (buf ++ bs)) Kt Hn Hz)| |].
    + intros s' mo' w' tr' (-> & -> & -> & ->). split; assumption.
    + intros [iovs'|[]] s' mo' w' tr' (HK' & H'); [destruct H' as (H1 & H2 & H3); auto| auto].
  - intros s mo w tr [HK ->]. rewrite concat_iov_start. split; [exact HK|]. split; [reflexivity|].
    split; [apply length_iov_start| exact Hl].
Qed.

Lemma stderr_pieces_W : forall ps buf T (Kt : St -> Model -> list bool -> Prop),
  zlength buf <= INTERNAL_BUFSIZ -> Forall (fun p => zlength p < 2^61) ps ->
  mspecG (fun s mo w tr => Kt s mo w /\ tr ++ evw 2 (buf ++ concat ps) = T) (@stderr_pieces St buf ps)
               (fun buf' s mo w tr => Kt s mo w /\ tr ++ evw 2 buf' = T /\ zlength buf' <= INTERNAL_BUFSIZ).
Proof.
  induction ps as [|p ps IH]; intros buf T Kt Hb Hps; cbn [stderr_pieces].
  - apply mspecW_ret. intros s mo w tr [HK HT]. rewrite app_nil_r in HT. auto.
  - inversion Hps as [|p' ps' Hp Hps' E1]; subst p' ps'. unfold INTERNAL_BUFSIZ in *. apply mspecW_if; intros C.
    + apply Z.ltb_lt in C. apply mspecW_pointwise. intros s0 mo0 w0 tr0 [HK HT].
      eapply mspecW_seq.
      { eapply mspecW_pre; [apply (stdio_writev_W 2 buf p tr0 (fun s mo w => Kt s mo w /\ s = s0))|].
        - rewrite zlen_app. lia.
        - intros s mo w tr (-> & -> & -> & ->). auto. }
      intros _. eapply mspecW_pre; [apply IH; [unfold zlength; cbn; lia| exact Hps']|].
      intros s mo w tr ((HK' & _) & ->). split; [exact HK'|]. cbn [app]. rewrite <- app_assoc, <- evw_app. cbn [concat] in HT.
      rewrite <- app_assoc. exact HT.
    + apply Z.ltb_ge in C. eapply mspecW_pre; [apply IH; [rewrite zlen_app; lia| exact Hps']|].
      intros s mo w tr [HK HT]. split; [exact HK|]. rewrite <- app_assoc. cbn [concat] in HT. exact HT.
Qed.

Lemma stderr_fprintf_W : forall ps tr0 (Kt : St -> Model -> list bool -> Prop),
  Forall (fun p => zlength p < 2^61) ps ->
  mspecG (fun s mo w tr => Kt s mo w /\ tr = tr0) (@stderr_fprintf St ps)
               (fun _ s mo w tr => Kt s mo w /\ tr = tr0 ++ evw 2 (concat ps)).
Proof.
  intros ps tr0 Kt Hps. unfold stderr_fprintf.
  eapply mspecW_bind; [eapply mspecW_pre; [apply (stderr_pieces_W ps [] (tr0 ++ evw 2 (concat ps)) Kt); [unfold zlength, INTERNAL_BUFSIZ; cbn; lia| exact Hps]|]|].
  { intros s mo w tr [HK ->]. split; [exact HK| reflexivity]. }
  intros buf. apply mspecW_pointwise. intros s0 mo0 w0 tr1 (HK & HT & Hb).
  eapply mspecW_conseq; [apply (stdio_writev_W 2 buf [] tr1 (fun s mo w => Kt s mo w /\ s = s0 /\ mo = mo0))| |].
  - rewrite app_nil_r. unfold INTERNAL_BUFSIZ in Hb. lia.
  - intros s mo w tr (-> & -> & -> & ->). auto.
  - intros _ s mo w tr ((HK' & _ & _) & ->). split; [exact HK'|]. rewrite app_nil_r. exact HT.
Qed.

Lemma stderr_fwrite_W : forall bs tr0 (Kt : St -> Model -> list bool -> Prop),
  zlength bs < 2^61 ->
  mspecG (fun s mo w tr => Kt s mo w /\ tr = tr0) (@stderr_fwrite St bs)
               (fun _ s mo w tr => Kt s mo w /\ tr = tr0 ++ evw 2 bs).
Proof.
  intros bs tr0 Kt Hbs. unfold stderr_fwrite. apply mspecW_if; intros C.
  - eapply mspecW_post; [apply (stdio_writev_W 2 [] bs tr0 Kt); cbn [app]; lia|]. intros _ s mo w tr [HK ->]. auto.
  - apply mspecW_ret. intros s mo w tr [HK ->]. split; [exact HK|]. apply Z.ltb_ge in C.
    destruct bs; [rewrite app_nil_r; reflexivity| unfold zlength in C; cbn in C; lia].
Qed.

Hypothesis get_set : forall v s, get_so (set_so v s) = v.

Lemma upd_so_W : forall f (P : assnW (St:=St)) (Q : unit -> assnW),
  (forall s mo w tr, P s mo w tr -> Q tt (set_so (f (get_so s)) s) mo w tr) -> mspecG P (upd_so get_so set_so f) Q.
Proof. intros f P Q H s mo w tr HP. exact (H s mo w tr HP). Qed.

(** A frame on the rest of the state, kept when only stdout's state changes. *)
Variable Ks : St -> Prop.
Hypothesis Ks_set : forall v s, Ks s -> Ks (set_so v s).

(** stdout's state is [so], the trace [tr0]; [Km] is a frame on lps's model and the word. *)
Definition SoA (Km : Model -> list bool -> Prop) (so : stdout_st) (tr0 : list event) : assnW (St:=St) :=
  fun s mo w tr => Ks s /\ Km mo w /\ get_so s = so /\ tr = tr0.

Lemma rd_so_SoA : forall {B} Km so tr0 (f : stdout_st -> Monad.M St B) (Q : B -> assnW),
  mspecG (SoA Km so tr0) (f so) Q -> mspecG (SoA Km so tr0) (mbind (rd_so get_so) f) Q.
Proof.
  intros B Km so tr0 f Q H s mo w tr HP. pose proof HP as (_ & _ & Hso & _).
  change (twfW no_enomemG X (f (get_so s) s) mo w tr (fun p mo' w' tr' => Q (fst p) (snd p) mo' w' tr')). rewrite Hso.
  exact (H s mo w tr HP).
Qed.

Lemma upd_so_SoA : forall {B} h Km so tr0 (f : unit -> Monad.M St B) (Q : B -> assnW),
  mspecG (SoA Km (h so) tr0) (f tt) Q -> mspecG (SoA Km so tr0) (mbind (upd_so get_so set_so h) f) Q.
Proof.
  intros B h Km so tr0 f Q H s mo w tr (HKs & HK & Hso & ->). apply H. split; [apply Ks_set; exact HKs|].
  split; [exact HK|]. split; [|reflexivity].
  rewrite get_set, Hso. reflexivity.
Qed.

Lemma upd_so_SoA_last : forall h Km so tr0,
  mspecG (SoA Km so tr0) (upd_so get_so set_so h) (fun _ => SoA Km (h so) tr0).
Proof.
  intros h Km so tr0 s mo w tr (HKs & HK & Hso & ->). split; [apply Ks_set; exact HKs|]. split; [exact HK|].
  split; [|reflexivity]. cbn. rewrite get_set, Hso. reflexivity.
Qed.

Lemma ioctl_SoA : forall {B} Km so tr0 (f : sret -> Monad.M St B) (Q : B -> assnW),
  mspecG (SoA Km so tr0) (f (SErr ENOTTY)) Q ->
  mspecG (SoA Km so tr0) (mbind (msys (NIoctl 1 TIOCGWINSZ) dec_ioctl) f) Q.
Proof.
  intros B Km so tr0 f Q H.
  eapply mspecW_bind with (Q1 := fun a s mo w tr => SoA Km so tr0 s mo w tr /\ a = SErr ENOTTY).
  - apply msysW_plain; [exact I| reflexivity|].
    intros s mo w tr rsp mo' evs a HP Hst Hd. destruct (stepG_ioctl 1 TIOCGWINSZ mo w rsp mo' evs a Hst Hd) as (-> & -> & ->).
    rewrite app_nil_r. auto.
  - intros a. apply mspecW_pointwise. intros s mo w tr [HP ->]. eapply mspecW_pre; [exact H|].
    intros s' mo' w' tr' (-> & -> & -> & ->). exact HP.
Qed.

Lemma stdout_stdio_write_W : forall Km so bs tr0,
  zlength (so_buf so ++ bs) < 2^62 ->
  mspecG (SoA Km so tr0) (stdout_stdio_write get_so set_so bs)
               (fun _ => SoA Km (mkStdout true [] (so_lbf_nl so) (so_first so)) (tr0 ++ evw 1 (so_buf so ++ bs))).
Proof.
  intros Km so bs tr0 Hl. unfold stdout_stdio_write. apply rd_so_SoA.
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (stdio_writev_W 1 (so_buf so) bs tr0 (fun s mo w => Ks s /\ Km mo w /\ get_so s = so)); exact Hl|].
    intros s mo w tr (HKs & HK & Hso & ->). auto. }
  intros _. apply upd_so_W. intros s mo w tr ((HKs & HK & Hso) & ->). split; [apply Ks_set; exact HKs|]. split; [exact HK|].
  split; [rewrite get_set, Hso; reflexivity| reflexivity].
Qed.

Lemma stdout_writefn_W : forall Km so bs tr0,
  zlength (so_buf so ++ bs) < 2^62 ->
  mspecG (SoA Km so tr0) (stdout_writefn get_so set_so bs)
               (fun _ => SoA Km (mkStdout true [] (if so_first so then false else so_lbf_nl so) false) (tr0 ++ evw 1 (so_buf so ++ bs))).
Proof.
  intros Km so bs tr0 Hl. unfold stdout_writefn. apply rd_so_SoA.
  destruct (so_first so) eqn:Ef.
  - eapply mspecW_seq with (R := SoA Km (mkStdout (so_active so) (so_buf so) false false) tr0).
    + apply upd_so_SoA. apply ioctl_SoA. apply upd_so_SoA_last.
    + intros _. eapply mspecW_post; [apply stdout_stdio_write_W; cbn [so_buf]; exact Hl|]. cbn [so_lbf_nl so_first so_buf]. auto.
  - eapply mspecW_seq with (R := SoA Km so tr0); [apply mspecW_ret; auto|].
    intros _. eapply mspecW_post; [apply stdout_stdio_write_W; exact Hl|]. rewrite Ef. auto.
Qed.

Lemma fwritex_lbf_nonl : forall Km buf fst p tr0,
  zlength buf + zlength p <= STDOUT_BUFSIZ -> after_last_nl p = 0 ->
  mspecG (SoA Km (mkStdout true buf true fst) tr0) (stdout_fwritex get_so set_so p)
               (fun _ => SoA Km (mkStdout true (buf ++ p) true fst) tr0).
Proof.
  intros Km buf fst p tr0 Hl Hnl. unfold stdout_fwritex, stdout_towrite. apply upd_so_SoA. cbn [so_active]. apply rd_so_SoA.
  cbn [so_buf so_lbf_nl]. destruct (Z.ltb_spec (STDOUT_BUFSIZ - zlength buf) (zlength p)); [lia|].
  rewrite Hnl. cbn [Z.ltb Z.compare]. eapply mspecW_seq with (R := SoA Km (mkStdout true buf true fst) tr0); [apply mspecW_ret; auto|].
  intros _. apply upd_so_SoA_last.
Qed.

Lemma fwritex_buffered : forall Km buf fst p tr0,
  zlength buf + zlength p <= STDOUT_BUFSIZ ->
  mspecG (SoA Km (mkStdout true buf false fst) tr0) (stdout_fwritex get_so set_so p)
               (fun _ => SoA Km (mkStdout true (buf ++ p) false fst) tr0).
Proof.
  intros Km buf fst p tr0 Hl. unfold stdout_fwritex, stdout_towrite. apply upd_so_SoA. cbn [so_active]. apply rd_so_SoA.
  cbn [so_buf so_lbf_nl]. destruct (Z.ltb_spec (STDOUT_BUFSIZ - zlength buf) (zlength p)); [lia|].
  apply upd_so_SoA_last.
Qed.

(** The last piece of a first line: "\n" after [buf] (no newline in it) writes [buf ++ "\n"] and sets full
    buffering. *)
Lemma fwritex_first_nl : forall Km buf tr0,
  zlength buf + 1 <= STDOUT_BUFSIZ ->
  mspecG (SoA Km (mkStdout true buf true true) tr0) (stdout_fwritex get_so set_so [10])
               (fun _ => SoA Km (mkStdout true [] false false) (tr0 ++ evw 1 (buf ++ [10]))).
Proof.
  intros Km buf tr0 Hl. unfold stdout_fwritex, stdout_towrite. apply upd_so_SoA. cbn [so_active]. apply rd_so_SoA.
  cbn [so_buf so_lbf_nl]. destruct (Z.ltb_spec (STDOUT_BUFSIZ - zlength buf) (zlength [10])); [unfold zlength in *; cbn in *; lia|].
  change (after_last_nl [10]) with 1. change (0 <? 1) with true. cbv iota. change (firstn (Z.to_nat 1) [10]) with [10].
  eapply mspecW_seq; [apply stdout_writefn_W; rewrite zlen_app; unfold zlength in *; cbn in *; unfold STDOUT_BUFSIZ in *; lia|].
  intros _. cbn [so_first so_buf so_lbf_nl so_active]. apply upd_so_SoA_last.
Qed.

Lemma stdout_emit_first_0 : forall Km tr0,
  mspecG (SoA Km stdout_init tr0) (stdout_vprintf get_so set_so pieces_emit_0)
               (fun _ => SoA Km (mkStdout true [] false false) (tr0 ++ evw 1 [48; 10])).
Proof.
  intros Km tr0. unfold stdout_vprintf, pieces_emit_0, stdout_init. cbn [out_pieces].
  unfold stdout_towrite at 1. apply upd_so_SoA. cbn [so_active so_lbf_nl so_first].
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  cbn [app].
  eapply mspecW_seq; [apply fwritex_first_nl; unfold zlength, STDOUT_BUFSIZ; cbn; lia|].
  intros _. apply mspecW_ret. intros s mo w tr H. exact H.
Qed.

Lemma stdout_emit_first_m1 : forall Km tr0,
  mspecG (SoA Km stdout_init tr0) (stdout_vprintf get_so set_so pieces_emit_m1)
               (fun _ => SoA Km (mkStdout true [] false false) (tr0 ++ evw 1 [45; 49; 10])).
Proof.
  intros Km tr0. unfold stdout_vprintf, pieces_emit_m1, stdout_init. cbn [out_pieces].
  unfold stdout_towrite at 1. apply upd_so_SoA. cbn [so_active so_lbf_nl so_first].
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  eapply mspecW_seq; [apply fwritex_lbf_nonl; [unfold zlength, STDOUT_BUFSIZ; cbn; lia| reflexivity]|]. intros _.
  cbn [app].
  eapply mspecW_seq; [apply fwritex_first_nl; unfold zlength, STDOUT_BUFSIZ; cbn; lia|].
  intros _. apply mspecW_ret. intros s mo w tr H. exact H.
Qed.

Lemma stdout_emit_next_0 : forall Km buf tr0,
  zlength buf + 2 <= STDOUT_BUFSIZ ->
  mspecG (SoA Km (mkStdout true buf false false) tr0) (stdout_vprintf get_so set_so pieces_emit_0)
               (fun _ => SoA Km (mkStdout true (buf ++ [48; 10]) false false) tr0).
Proof.
  intros Km buf tr0 Hl. unfold stdout_vprintf, pieces_emit_0. cbn [out_pieces].
  unfold stdout_towrite at 1. apply upd_so_SoA. cbn [so_active].
  eapply mspecW_seq; [apply fwritex_buffered; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  apply mspecW_ret. intros s mo w tr H. rewrite !app_nil_r, <- !app_assoc in H. exact H.
Qed.

Lemma stdout_emit_next_m1 : forall Km buf tr0,
  zlength buf + 3 <= STDOUT_BUFSIZ ->
  mspecG (SoA Km (mkStdout true buf false false) tr0) (stdout_vprintf get_so set_so pieces_emit_m1)
               (fun _ => SoA Km (mkStdout true (buf ++ [45; 49; 10]) false false) tr0).
Proof.
  intros Km buf tr0 Hl. unfold stdout_vprintf, pieces_emit_m1. cbn [out_pieces].
  unfold stdout_towrite at 1. apply upd_so_SoA. cbn [so_active].
  eapply mspecW_seq; [apply fwritex_buffered; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  eapply mspecW_seq; [apply fwritex_buffered; rewrite !zlen_app; unfold zlength in *; cbn [length]; lia|]. intros _.
  apply mspecW_ret. intros s mo w tr H. rewrite !app_nil_r, <- !app_assoc in H. exact H.
Qed.

Lemma stdout_exit_flush_W : forall Km so tr0,
  zlength (so_buf so) < 2^62 ->
  mspecG (SoA Km so tr0) (stdout_exit_flush get_so set_so)
               (fun _ s mo w tr => Km mo w /\ tr = tr0 ++ evw 1 (so_buf so)).
Proof.
  intros Km so tr0 Hl. unfold stdout_exit_flush. apply rd_so_SoA. apply mspecW_if; intros C.
  - eapply mspecW_post; [apply stdout_writefn_W; rewrite app_nil_r; exact Hl|]. intros _ s mo w tr (HKs & HK & _ & ->).
    rewrite app_nil_r. auto.
  - apply mspecW_ret. intros s mo w tr (HKs & HK & _ & ->). split; [exact HK|]. apply Z.ltb_ge in C.
    destruct (so_buf so); [rewrite app_nil_r; reflexivity| unfold zlength in C; cbn in C; lia].
Qed.

End Stdio.
