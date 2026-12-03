(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDetTarget.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Prog Canon.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target TargetSafe TargetSafeR.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw Target.ops lib_free_opt].
Ltac difE := match goal with |- mspecE _ _ _ (if ?b then _ else _) _ => destruct b end; cbv beta iota.

Section TargetE.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable za : zapiF.
Hypothesis ZOK : zapiF_ok za.

Let ops : target_ops (Monad.M PState) bptr := Target.ops raw_malloc raw_free ps_so set_so_ps.

Lemma mspecE_ret_ops {A} (a : A) (P : assnE PState) (Q : A -> assnE PState) :
  (forall s mo tr, P s mo tr -> Q a s mo tr) -> mspecE sel X P (ret ops a) Q.
Proof. intros H. cbn. apply mspecE_ret. exact H. Qed.

Lemma mspecE_bind_ops {A B} (m : Monad.M PState A) (f : A -> Monad.M PState B) P Q1 Q :
  mspecE sel X P m Q1 -> (forall a, mspecE sel X (Q1 a) (f a) Q) -> mspecE sel X P (bind ops m f) Q.
Proof. intros. cbn. eapply mspecE_bind; eauto. Qed.

Lemma size_ok : forall n, n < 2^62 -> Malloc.size_overflows n = false.
Proof. intros n H. unfold Malloc.size_overflows. apply Z.leb_gt. lia. Qed.

Definition Km_ok (Km : Model -> Prop) : Prop := forall mo mo', Km mo -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> Km mo'.

Lemma SoA_fstable : forall Km so tr0, Km_ok Km -> fstable (SoA ps_so Km so tr0).
Proof.
  intros Km so tr0 HKm s mo tr s' mo' (H1 & H2 & H3) Hso Hfd Hfs. split; [eapply HKm; eauto|]. split; [congruence| exact H3].
Qed.

Section Stable.
Variable K : assnE PState.
Hypothesis HK : fstable K.

Lemma malloc_ops_E : forall n, n < 2^62 ->
  mspecE sel X K (lib_malloc ops n) (fun r s mo tr => K s mo tr /\ r <> None).
Proof. intros n Hn. red_ops. apply raw_malloc_E; [exact HK| apply size_ok; exact Hn]. Qed.

Lemma free_ops_E : forall p, mspecE sel X K (lib_free ops p) (fun _ => K).
Proof. intros [p|]; red_ops; [apply raw_free_E; exact HK| apply mspecE_ret; auto]. Qed.

Lemma zsizesE : zf_dstate za < 2^62 /\ zf_dwin za < 2^62 /\ zf_dprev za < 2^62 /\ zf_dhead za < 2^62 /\ zf_dpend za < 2^62
                /\ zf_isize za < 2^62 /\ zf_wsize za < 2^62.
Proof.
  pose proof (zfo_sizes za ZOK) as H.
  repeat (match type of H with Forall _ (_ :: _) => let a := fresh "Ha" in let b := fresh "Hb" in inversion H as [|? ? a b]; subst; clear H; rename b into H end).
  repeat split; lia.
Qed.

Lemma deflate_init_E : mspecE sel X K (deflate_initF ops za) (fun r s mo tr => K s mo tr /\ r <> None).
Proof.
  destruct zsizesE as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initF.
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H1|]. intros s0. apply mspecE_pure. intros N0. destruct s0 as [sp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H2|]. intros w0. apply mspecE_pure. intros Nw. destruct w0 as [wp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H3|]. intros p0. apply mspecE_pure. intros Np. destruct p0 as [pp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H4|]. intros h0. apply mspecE_pure. intros Nh. destruct h0 as [hp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H5|]. intros b0. apply mspecE_pure. intros Nb. destruct b0 as [bp|]; [|contradiction].
  apply mspecE_ret_ops. intros s mo tr H. split; [exact H| discriminate].
Qed.

Lemma deflate_end_E : forall b, mspecE sel X K (deflate_endF ops b) (fun _ => K).
Proof.
  intros [[[[sp wp] pp] hp] bp]. unfold deflate_endF.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro. apply free_ops_E.
Qed.
End Stable.

Section Out.
Variable Km : Model -> Prop.
Hypothesis HKm : Km_ok Km.

(* the harness's stderr lines: the trace gains exactly their bytes (large's err_E / fw_E) *)
Lemma err_E : forall so tr0 bs, zlength bs < 2^61 ->
  mspecE sel X (SoA ps_so Km so tr0) (out_stderr ops bs) (fun _ => SoA ps_so Km so (tr0 ++ evw 2 bs)).
Proof.
  intros so tr0 bs Hb. red_ops.
  eapply mspecE_conseq; [apply (stderr_fprintf_E sel X [bs] tr0 (fun s mo => Km mo /\ ps_so s = so)); constructor; [exact Hb| constructor]| |].
  - intros s mo tr (H1 & H2 & H3). auto.
  - intros a s mo tr ((H1 & H2) & H3). cbn [concat] in H3. rewrite app_nil_r in H3. split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma fw_E : forall so tr0 bs, zlength bs < 2^61 ->
  mspecE sel X (SoA ps_so Km so tr0) (out_stderr_fw ops bs) (fun _ => SoA ps_so Km so (tr0 ++ evw 2 bs)).
Proof.
  intros so tr0 bs Hb. red_ops.
  eapply mspecE_conseq; [apply (stderr_fwrite_E sel X bs tr0 (fun s mo => Km mo /\ ps_so s = so)); exact Hb| |].
  - intros s mo tr (H1 & H2 & H3). auto.
  - intros a s mo tr ((H1 & H2) & H3). split; [exact H1|]. split; [exact H2| exact H3].
Qed.

(* test_flush prints what test_flush_pure says and returns its comprLen and compr buffer *)
Lemma test_flush_E : forall so tr0 d8 cl,
  mspecE sel X (SoA ps_so Km so tr0) (test_flushM ops za d8 cl)
    (fun r s mo tr => SoA ps_so Km so (tr0 ++ evw 2 (fst (fst (test_flush_pure za d8 cl)))) s mo tr
                      /\ r = (snd (fst (test_flush_pure za d8 cl)), snd (test_flush_pure za d8 cl))).
Proof.
  intros so tr0 d8 cl. pose proof (SoA_fstable Km so tr0 HKm) as HK. unfold test_flushM, test_flush_pure.
  eapply mspecE_bind_ops; [apply (deflate_init_E _ HK)|]. intros r. apply mspecE_pure. intros Nr. destruct r as [blk|]; [|contradiction].
  cbv beta iota zeta.
  match goal with |- context [df_deflate ?a ?b ?c ?d ?e ?f] =>
    destruct (df_deflate a b c d e f) as [[[[ds1 ai1] ao1] bs1] rc1] end. cbv beta iota.
  difE.
  { eapply mspecE_bind_ops; [apply err_E; apply msg_err_short; wshort|]. intro.
    apply mspecE_ret_ops. intros s mo tr H. cbn [fst snd]. split; [exact H| reflexivity]. }
  match goal with |- context [df_deflate ?a ?b ?c ?d ?e ?f] =>
    destruct (df_deflate a b c d e f) as [[[[ds2 ai2] ao2] bs2] rc2] end. cbv beta iota.
  difE.
  { eapply mspecE_bind_ops; [apply err_E; apply msg_err_short; wshort|]. intro.
    apply mspecE_ret_ops. intros s mo tr H. cbn [fst snd]. split; [exact H| reflexivity]. }
  eapply mspecE_bind_ops; [apply (deflate_end_E _ HK)|]. intro. cbv beta iota.
  difE.
  - eapply mspecE_bind_ops; [apply err_E; apply msg_err_short; wshort|]. intro.
    apply mspecE_ret_ops. intros s mo tr H. cbn [fst snd]. split; [exact H| reflexivity].
  - apply mspecE_ret_ops. intros s mo tr H. cbn [fst snd evw map]. rewrite app_nil_r. split; [exact H| reflexivity].
Qed.

(* test_sync prints what test_sync_pure says: every allocation succeeds here, so both window flags are true *)
Lemma test_sync_E : forall so tr0 comp clen ulen,
  mspecE sel X (SoA ps_so Km so tr0) (test_syncM ops za comp clen ulen)
    (fun _ => SoA ps_so Km so (tr0 ++ evw 2 (test_sync_pure za comp clen ulen))).
Proof.
  intros so tr0 comp clen ulen. pose proof (SoA_fstable Km so tr0 HKm) as HK.
  destruct zsizesE as (_ & _ & _ & _ & _ & HI & HW). unfold test_syncM, test_sync_pure.
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); exact HI|]. intros s0. apply mspecE_pure. intros Ns. destruct s0 as [sp|]; [|contradiction].
  cbv beta iota zeta.
  eapply mspecE_bind_ops with (Q1 := fun r1 s mo tr => SoA ps_so Km so tr0 s mo tr
                                        /\ (if_wants_window za comp (if_init za) 2 ulen Z_NO_FLUSH = true -> r1 <> None)).
  { destruct (if_wants_window za comp (if_init za) 2 ulen Z_NO_FLUSH).
    - eapply mspecE_post; [apply (malloc_ops_E _ HK); exact HW|]. intros r s mo tr [H Nr]. split; [exact H| intros _; exact Nr].
    - apply mspecE_ret_ops. intros s mo tr H. split; [exact H| intros C; discriminate C]. }
  intros r1. apply mspecE_pure. intros W1.
  assert (OK1 : (if if_wants_window za comp (if_init za) 2 ulen Z_NO_FLUSH then negb (opt_none r1) else true) = true).
  { destruct (if_wants_window za comp (if_init za) 2 ulen Z_NO_FLUSH) eqn:EW; [|reflexivity].
    destruct r1; [reflexivity| exfalso; exact (W1 eq_refl eq_refl)]. }
  rewrite OK1.
  match goal with |- context [if_inflate ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (if_inflate a b c d e f g) as [[[[is1 ai1] ao1] bs1] rc1] end. cbv beta iota.
  difE.
  { apply err_E. apply msg_err_short. wshort. }
  match goal with |- context [if_sync ?a ?b ?c ?d] => destruct (if_sync a b c d) as [[is2 ai2] rc2] end. cbv beta iota.
  difE.
  { apply err_E. apply msg_err_short. wshort. }
  eapply mspecE_bind_ops with (Q1 := fun r2 s mo tr => SoA ps_so Km so tr0 s mo tr
                                        /\ ((if_wants_window za comp is2 ai2 ao1 Z_FINISH && opt_none r1) = true -> r2 <> None)).
  { destruct (if_wants_window za comp is2 ai2 ao1 Z_FINISH && opt_none r1).
    - eapply mspecE_post; [apply (malloc_ops_E _ HK); exact HW|]. intros r s mo tr [H Nr]. split; [exact H| intros _; exact Nr].
    - apply mspecE_ret_ops. intros s mo tr H. split; [exact H| intros C; discriminate C]. }
  intros r2. apply mspecE_pure. intros W2.
  assert (OK2 : (if if_wants_window za comp is2 ai2 ao1 Z_FINISH && opt_none r1 then negb (opt_none r2) else true) = true).
  { destruct (if_wants_window za comp is2 ai2 ao1 Z_FINISH && opt_none r1) eqn:EW; [|reflexivity].
    destruct r2; [reflexivity| exfalso; exact (W2 eq_refl eq_refl)]. }
  rewrite OK2.
  match goal with |- context [if_inflate ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (if_inflate a b c d e f g) as [[[[is3 ai3] ao3] bs3] rc3] end. cbv beta iota.
  difE.
  { apply fw_E. wshort. }
  eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro.
  eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro. cbv beta iota.
  difE.
  - apply mspecE_ret_ops. intros s mo tr H. cbn [evw map]. rewrite app_nil_r. exact H.
  - apply err_E. apply msg_err_short. wshort.
Qed.

(* one harness call prints harness_msgsF and returns 0 *)
Lemma fuzz_one_E : forall so tr0 d, zlength d < 2^61 ->
  mspecE sel X (SoA ps_so Km so tr0) (fuzz_oneF ops za d)
         (fun r s mo tr => SoA ps_so Km so (tr0 ++ evw 2 (harness_msgsF za d)) s mo tr /\ r = 0).
Proof.
  intros so tr0 d Hd. pose proof (SoA_fstable Km so tr0 HKm) as HK. unfold fuzz_oneF, harness_msgsF. cbv zeta.
  destruct ((zlength d <? ZF_MIN) || (ZF_MAX <? zlength d)) eqn:ER.
  { apply mspecE_ret_ops. intros s mo tr H. cbn [evw map]. rewrite app_nil_r. split; [exact H| reflexivity]. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  pose proof (zfo_bound za ZOK (zlength d) ltac:(unfold ZF_MIN in E1; lia)) as HB. unfold ZBF_MAX in HB.
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); unfold CLENF; unfold ZF_MIN, ZF_MAX in *; lia|].
  intros c0. apply mspecE_pure. intros Nc. destruct c0 as [cp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); lia|].
  intros u0. apply mspecE_pure. intros Nu. destruct u0 as [up|]; [|contradiction].
  cbv beta iota.
  eapply mspecE_bind_ops; [apply (test_flush_E so tr0)|].
  intros [clen comp].
  destruct (test_flush_pure za (norm8 d) (CLENF za (zlength d))) as [[m1 clen'] comp'].
  cbn [fst snd]. apply mspecE_pure. intros E. injection E. intros -> ->. cbv beta iota.
  eapply mspecE_bind_ops; [apply (test_sync_E so (tr0 ++ evw 2 m1))|]. intro.
  pose proof (SoA_fstable Km so ((tr0 ++ evw 2 m1) ++ evw 2 (test_sync_pure za comp' clen' (zlength d))) HKm) as HK2.
  eapply mspecE_bind_ops; [apply (free_ops_E _ HK2)|]. intro. eapply mspecE_bind_ops; [apply (free_ops_E _ HK2)|]. intro.
  apply mspecE_ret_ops. intros s mo tr H. split; [|reflexivity]. rewrite evw_app, app_assoc. exact H.
Qed.

End Out.

Definition so_after (j : nat) : stdout_st :=
  match j with O => stdout_init | S j' => mkStdout true (zeros_out j') false false end.
(* [j] calls, each printing [M] on stderr: the first "0\n" goes out at once, the later ones stay buffered *)
Definition ev_afterM (M : list Z) (j : nat) : list event :=
  match j with O => [] | S k => evw 2 M ++ evw 1 [48; 10] ++ concat (repeat (evw 2 M) k) end.

Lemma zlength_zeros_out : forall j, zlength (zeros_out j) = 2 * Z.of_nat j.
Proof.
  induction j as [|j IH]; [reflexivity|]. rewrite zeros_out_S, zlen_app, IH. unfold zlength. cbn [length]. lia.
Qed.

Lemma zeros_out_app : forall j, zeros_out j ++ [48; 10] = zeros_out (S j).
Proof.
  induction j as [|j IH]; [reflexivity|]. rewrite zeros_out_S. rewrite <- app_assoc, IH. reflexivity.
Qed.

Lemma Zdecimal_0 : Zdecimal 0 ++ [10] = [48; 10].
Proof. reflexivity. Qed.

Lemma concat_repeat_snoc {A} (x : list A) : forall j, concat (repeat x (S j)) = concat (repeat x j) ++ x.
Proof.
  induction j as [|j IH]; [cbn [repeat concat]; rewrite app_nil_r; reflexivity|].
  change (concat (repeat x (S (S j)))) with (x ++ concat (repeat x (S j))).
  rewrite IH at 1. rewrite app_assoc. reflexivity.
Qed.

Lemma ev_afterM_S : forall M j, ev_afterM M (S (S j)) = ev_afterM M (S j) ++ evw 2 M.
Proof. intros M j. cbn [ev_afterM]. rewrite concat_repeat_snoc, <- !app_assoc. reflexivity. Qed.

Lemma run_calls_E : forall Km d n j tr0, Km_ok Km -> zlength d < 2^61 -> (j + n <= 500)%nat ->
  mspecE sel X (SoA ps_so Km (so_after j) (tr0 ++ ev_afterM (harness_msgsF za d) j)) (run_callsF ops za d n 0)
    (fun rc => fun s mo tr => SoA ps_so Km (so_after (j + n)) (tr0 ++ ev_afterM (harness_msgsF za d) (j + n)) s mo tr /\ rc = 0).
Proof.
  intros Km d n. induction n as [|n IH]; intros j tr0 HKm Hd Hj; cbn [run_callsF].
  - apply mspecE_ret_ops. intros s mo tr H. rewrite Nat.add_0_r. split; [exact H| reflexivity].
  - eapply mspecE_bind_ops; [apply (fuzz_one_E Km HKm); exact Hd|].
    intros rc'. apply mspecE_pure. intros ->. red_ops. rewrite Zdecimal_0. cbn [pieces_emit_of].
    eapply mspecE_seq with (R := SoA ps_so Km (so_after (S j)) (tr0 ++ ev_afterM (harness_msgsF za d) (S j))).
    + destruct j as [|j'].
      * eapply mspecE_conseq; [apply (stdout_emit_first ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (tr0 ++ evw 2 (harness_msgsF za d)))| |].
        { intros s mo tr H. cbn [so_after ev_afterM] in H. rewrite app_nil_r in H. exact H. }
        intros a s mo tr H. cbn [so_after ev_afterM repeat concat zeros_out]. rewrite app_nil_r. rewrite <- app_assoc in H. exact H.
      * eapply mspecE_conseq; [apply (stdout_emit_next ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (zeros_out j') (tr0 ++ ev_afterM (harness_msgsF za d) (S (S j'))))| |].
        { rewrite zlength_zeros_out. unfold STDOUT_BUFSIZ. lia. }
        { intros s mo tr H. rewrite ev_afterM_S, app_assoc. exact H. }
        intros a s mo tr H. cbv beta in H. rewrite zeros_out_app in H. exact H.
    + intros _. eapply mspecE_conseq; [apply (IH (S j) tr0 HKm Hd); lia| |].
      * intros s mo tr H. exact H.
      * intros rc s mo tr [H ->]. split; [|reflexivity]. replace (j + S n)%nat with (S j + n)%nat by lia. exact H.
Qed.

End TargetE.

Section PhaseE.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.

Lemma calls_pos : forall cfg, (1 <= Z.to_nat (Z.land cfg 3 + 1) <= 4)%nat.
Proof.
  intros cfg. change 3 with (Z.ones 2). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound cfg (2^2) ltac:(lia)) as H. change (2^2) with 4 in *. lia.
Qed.

(* the target run: every call prints the harness's stderr bytes for the payload, then "0\n" on stdout *)
Theorem target_run_E : forall Km cfg payload tr0, Km_ok Km -> zlength payload < 2^61 ->
  mspecE sel X (SoA ps_so Km stdout_init tr0) (Prog.run cfg payload)
    (fun rc s mo tr => SoA ps_so Km (so_after (Z.to_nat (Z.land cfg 3 + 1)))
                           (tr0 ++ ev_afterM (harness_msg payload) (Z.to_nat (Z.land cfg 3 + 1))) s mo tr /\ rc = 0).
Proof.
  intros Km cfg payload tr0 HKm Hd. unfold Prog.run, Target.target_run, ZTargetF.target_runF, harness_msg.
  pose proof (SoA_fstable Km stdout_init tr0 HKm) as HK0.
  set (ops := Target.ops raw_malloc raw_free ps_so set_so_ps).
  eapply mspecE_bind with (Q1 := fun a s mo tr => SoA ps_so Km stdout_init tr0 s mo tr /\ a <> None).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecE_ret. intros s mo tr H. split; [exact H| discriminate].
    + cbn. eapply mspecE_bind; [apply (malloc_ops_E sel X _ HK0); lia|].
      intros r. apply mspecE_pure. intros Hr. destruct r as [p|]; [|contradiction Hr; reflexivity].
      apply mspecE_ret. intros s mo tr H. split; [exact H| discriminate].
  - intros [owned|]; [|apply mspecE_pure; intros []; reflexivity].
    apply mspecE_pure. intros _.
    destruct (calls_pos cfg) as [Hc1 Hc2]. destruct (Z.to_nat (Z.land cfg 3 + 1)) as [|n] eqn:En; [lia|].
    cbn -[run_callsF ev_afterM so_after harness_msgsF].
    eapply mspecE_bind.
    + eapply mspecE_conseq; [apply (run_calls_E sel X the_zapiF the_zapiF_ok Km payload (S n) O tr0 HKm Hd); cbn; lia| |].
      * intros s mo tr H. cbn [so_after ev_afterM]. rewrite app_nil_r. exact H.
      * intros rc s mo tr H. exact H.
    + intros rc. apply mspecE_pure. intros ->. cbn [Nat.add].
      eapply mspecE_bind with (Q1 := fun _ => SoA ps_so Km (so_after (S n)) (tr0 ++ ev_afterM (harness_msgsF the_zapiF payload) (S n))).
      * apply (free_ops_E sel X). apply SoA_fstable. exact HKm.
      * intros u. apply mspecE_ret. intros s mo tr H. auto.
Qed.

Lemma evws_repeat2 : forall (M : list Z) n, evws (repeat (2, M) n) = concat (repeat (evw 2 M) n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat concat]. rewrite evws_cons, IH. reflexivity. Qed.

(* the canonical chunks of [S j] calls are these events, then the buffered "0\n"s *)
Lemma evws_call_chunks_S : forall M j, evws (call_chunks M (S j)) = ev_afterM M (S j) ++ evw 1 (zeros_out j).
Proof.
  intros M j. unfold call_chunks. rewrite !evws_app, evws_repeat2. cbn [ev_afterM evws fst snd].
  rewrite <- !app_assoc. reflexivity.
Qed.

End PhaseE.
