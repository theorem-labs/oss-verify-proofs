(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Image.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Ceiling.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Mem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Ceiling OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Ceiling.Stage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import Obligations.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Canon. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import ModelInv.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio.

Module ProgDetTarget.
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Ceiling.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Mem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Prog. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Canon.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Malloc.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Target TargetSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw Target.ops lib_free_opt].

Section TargetE.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable za : zapi.
Hypothesis ZOK : zapi_ok za.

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

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Stable.
Variable K : assnE PState.
Hypothesis HK : fstable K.

Lemma malloc_ops_E : forall n, n < 2^62 ->
  mspecE sel X K (lib_malloc ops n) (fun r s mo tr => K s mo tr /\ r <> None).
Proof. intros n Hn. red_ops. apply raw_malloc_E; [exact HK| apply size_ok; exact Hn]. Qed.

Lemma free_ops_E : forall p, mspecE sel X K (lib_free ops p) (fun _ => K).
Proof. intros [p|]; red_ops; [apply raw_free_E; exact HK| apply mspecE_ret; auto]. Qed.

Lemma zsizesE : z_dstate za < 2^62 /\ z_dwin za < 2^62 /\ z_dprev za < 2^62 /\ z_dhead za < 2^62 /\ z_dpend za < 2^62
                /\ z_isize za < 2^62 /\ z_wsize za < 2^62.
Proof.
  pose proof (zo_sizes za ZOK) as H.
  repeat (match type of H with Forall _ (_ :: _) => let a := fresh "Ha" in let b := fresh "Hb" in inversion H as [|? ? a b]; subst; clear H; rename b into H end).
  unfold ZH_MAX in *. repeat split; lia.
Qed.

Lemma deflate_init_E : mspecE sel X K (deflate_init ops za) (fun r s mo tr => K s mo tr /\ r <> None).
Proof.
  destruct zsizesE as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_init.
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H1|]. intros s0. apply mspecE_pure. intros N0. destruct s0 as [sp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H2|]. intros w0. apply mspecE_pure. intros Nw. destruct w0 as [wp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H3|]. intros p0. apply mspecE_pure. intros Np. destruct p0 as [pp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H4|]. intros h0. apply mspecE_pure. intros Nh. destruct h0 as [hp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H5|]. intros b0. apply mspecE_pure. intros Nb. destruct b0 as [bp|]; [|contradiction].
  apply mspecE_ret_ops. intros s mo tr H. split; [exact H| discriminate].
Qed.

Lemma deflate_end_E : forall b, mspecE sel X K (deflate_end ops b) (fun _ => K).
Proof.
  intros [[[[sp wp] pp] hp] bp]. unfold deflate_end.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro. apply free_ops_E.
Qed.

(* [comment removed for export] *)
Lemma test_deflate_E : forall d8 cl,
  mspecE sel X K (test_deflate ops za d8 cl) (fun comprc s mo tr => K s mo tr /\ test_deflate_pure za d8 cl = Some comprc).
Proof.
  intros d8 cl. unfold test_deflate.
  eapply mspecE_bind_ops; [apply deflate_init_E|]. intros r. apply mspecE_pure. intros Nr. destruct r as [b|]; [|contradiction].
  destruct (test_deflate_pure za d8 cl) as [comprc|]; [|red_ops; apply mspecE_munr].
  eapply mspecE_bind_ops; [apply deflate_end_E|]. intro. apply mspecE_ret_ops. intros s mo tr H. split; [exact H| reflexivity].
Qed.

(* [comment removed for export] *)
Definition iloop_rel (r : @iloop_res bptr za) (p : @ires za) : Prop :=
  match r, p with
  | ILdone is uc _, IRdone is' uc' => is = is' /\ uc = uc'
  | ILerr rc _, IRerr rc' => rc = rc'
  | _, _ => False
  end.

Lemma iloop_E : forall fuel comprc size cl is uc w,
  mspecE sel X K (iloop ops za fuel comprc size cl is uc w)
         (fun r s mo tr => K s mo tr /\ iloop_rel r (iloop_pure za fuel comprc size cl is uc)).
Proof.
  destruct zsizesE as (_ & _ & _ & _ & _ & _ & HW).
  induction fuel as [|f IH]; intros comprc size cl is uc w; cbn [iloop iloop_pure]; [red_ops; apply mspecE_munr|].
  destruct ((i_total_out za is <? size) && (i_total_in za is <? cl)).
  2:{ apply mspecE_ret_ops. intros s mo tr H. split; [exact H| cbn; auto]. }
  destruct (i_wants_window za comprc is && match w with None => true | Some _ => false end).
  - eapply mspecE_bind_ops; [apply malloc_ops_E; exact HW|]. intros r. apply mspecE_pure. intros Nr. destruct r as [p|]; [|contradiction].
    destruct (i_call za comprc is true) as [[is' bs] rc].
    destruct (i_out_ok za size is bs); [| red_ops; apply mspecE_munr].
    destruct (rc =? Z_STREAM_END); [apply mspecE_ret_ops; intros s mo tr H; split; [exact H| cbn; auto]|].
    destruct (rc =? Z_OK); [destruct (i_next_ok za size cl is'); [apply IH| red_ops; apply mspecE_munr]|]. apply mspecE_ret_ops. intros s mo tr H. split; [exact H| cbn; auto].
  - apply (mspecE_bind_ops _ _ _ (fun _ => K)); [apply mspecE_ret_ops; auto|]. intros r. cbv beta.
    destruct (i_call za comprc is true) as [[is' bs] rc].
    destruct (i_out_ok za size is bs); [| red_ops; apply mspecE_munr].
    destruct (rc =? Z_STREAM_END); [apply mspecE_ret_ops; intros s mo tr H; split; [exact H| cbn; auto]|].
    destruct (rc =? Z_OK); [destruct (i_next_ok za size cl is'); [apply IH| red_ops; apply mspecE_munr]|]. apply mspecE_ret_ops. intros s mo tr H. split; [exact H| cbn; auto].
Qed.
End Stable.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dec_digits_n_len' : forall fuel n acc, zlength (dec_digits_n fuel n acc) <= Z.of_nat fuel + zlength acc.
Proof.
  induction fuel as [|f IH]; intros n acc; cbn [dec_digits_n]; [lia|].
  destruct (n <? 10); [unfold zlength; cbn [length]; lia|].
  etransitivity; [apply IH|]. unfold zlength. cbn [length]. lia.
Qed.

Lemma msg_err_short : forall what rc, zlength what < 2^32 -> zlength (msg_err what rc) < 2^61.
Proof.
  intros what rc Hw. unfold msg_err. rewrite !zlen_app. unfold Zsdecimal, Zdecimal.
  assert (L : forall n, zlength (dec_digits_n 64 n []) <= 64) by (intros n; pose proof (dec_digits_n_len' 64 n []) as L; unfold zlength in *; cbn [length] in *; lia).
  assert (zlength (if rc <? 0 then 45 :: dec_digits_n 64 (- rc) [] else dec_digits_n 64 rc []) <= 65).
  { destruct (rc <? 0); [pose proof (L (- rc)); unfold zlength in *; cbn [length]; lia| pose proof (L rc); lia]. }
  change (zlength (str " error: "%string)) with 8. change (zlength [10]) with 1. lia.
Qed.

Section Out.
Variable Km : Model -> Prop.
Hypothesis HKm : Km_ok Km.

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

(* [comment removed for export] *)
Lemma test_inflate_E : forall so tr0 d8 comprc size cl,
  mspecE sel X (SoA ps_so Km so tr0) (test_inflate ops za d8 comprc size cl)
         (fun _ => SoA ps_so Km so (tr0 ++ evw 2 (test_inflate_stderr za d8 comprc size cl))).
Proof.
  intros so tr0 d8 comprc size cl. destruct zsizesE as (_ & _ & _ & _ & _ & HI & _).
  pose proof (SoA_fstable Km so tr0 HKm) as HK. unfold test_inflate, test_inflate_stderr.
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); exact HI|]. intros s0. apply mspecE_pure. intros N0. destruct s0 as [sp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply (iloop_E _ HK)|]. intros r. apply mspecE_pure. intros REL.
  destruct (iloop_pure za (ZI_FUEL size cl) (norm8 comprc) size cl (i_init za) (zrepeat 0 size)) as [is' uc'|rc'|];
    destruct r as [is uc w|rc w]; cbn [iloop_rel] in REL; try contradiction.
  - destruct REL as [-> ->]. destruct (i_end za is' =? Z_OK); [|red_ops; apply mspecE_munr].
    eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro. eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro.
    destruct (zlist_eqb (norm8 uc') d8).
    + apply mspecE_ret_ops. intros s mo tr H. cbn [evw map]. rewrite app_nil_r. exact H.
    + apply fw_E. vm_compute. reflexivity.
  - subst rc'. apply err_E. apply msg_err_short. vm_compute. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma fuzz_one_E : forall so tr0 d, zlength d < 2^61 ->
  mspecE sel X (SoA ps_so Km so tr0) (fuzz_one ops za d)
         (fun rc s mo tr => SoA ps_so Km so (tr0 ++ evw 2 (harness_stderr za d)) s mo tr /\ rc = 0).
Proof.
  intros so tr0 d Hd. pose proof (SoA_fstable Km so tr0 HKm) as HK. unfold fuzz_one, harness_stderr.
  destruct ((zlength d <? 1) || (ZH_MAX <? zlength d)) eqn:ER.
  { apply mspecE_ret_ops. intros s mo tr H. cbn [evw map]. rewrite app_nil_r. auto. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  pose proof (zo_bound za ZOK (zlength d) ltac:(lia)) as Hcl. unfold ZB_MAX, ZH_MAX in *.
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); lia|]. intros c0. apply mspecE_pure. intros Nc. destruct c0 as [cp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); lia|]. intros u0. apply mspecE_pure. intros Nu. destruct u0 as [up|]; [|contradiction].
  eapply mspecE_bind_ops; [apply (test_deflate_E _ HK)|]. intros comprc. apply mspecE_pure. intros ->.
  eapply mspecE_bind_ops; [apply test_inflate_E|]. intro.
  pose proof (SoA_fstable Km so (tr0 ++ evw 2 (test_inflate_stderr za (norm8 d) comprc (zlength d) (z_bound za (zlength d)))) HKm) as HK'.
  eapply mspecE_bind_ops; [apply (free_ops_E _ HK')|]. intro. eapply mspecE_bind_ops; [apply (free_ops_E _ HK')|]. intro.
  apply mspecE_ret_ops. auto.
Qed.
End Out.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition so_after (j : nat) : stdout_st :=
  match j with O => stdout_init | S j' => mkStdout true (zeros_out j') false false end.
(* [comment removed for export] *)
Definition ev_after (M : list Z) (j : nat) : list event :=
  match j with O => [] | S j' => evw 2 M ++ evw 1 [48; 10] ++ evws (repeat (2, M) j') end.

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

Lemma evws_repeat_S : forall c k, evws (repeat c (S k)) = evws (repeat c k) ++ evw (fst c) (snd c).
Proof.
  intros c k. replace (repeat c (S k)) with (repeat c k ++ [c]).
  - rewrite evws_app. destruct c; reflexivity.
  - induction k as [|k IH]; [reflexivity|]. cbn [repeat app]. rewrite IH. reflexivity.
Qed.

Lemma ev_after_S : forall M j, ev_after M (S j) ++ evw 2 M = ev_after M (S (S j)).
Proof. intros M j. cbn [ev_after]. rewrite evws_repeat_S. cbn [fst snd]. rewrite <- !app_assoc. reflexivity. Qed.

Lemma run_calls_E : forall Km d n j tr0, Km_ok Km -> zlength d < 2^61 -> (j + n <= 500)%nat ->
  mspecE sel X (SoA ps_so Km (so_after j) (tr0 ++ ev_after (harness_stderr za d) j)) (run_calls ops za d n 0)
    (fun rc => fun s mo tr => SoA ps_so Km (so_after (j + n)) (tr0 ++ ev_after (harness_stderr za d) (j + n)) s mo tr /\ rc = 0).
Proof.
  intros Km d n. induction n as [|n IH]; intros j tr0 HKm Hd Hj; cbn [run_calls].
  - apply mspecE_ret_ops. intros s mo tr H. rewrite Nat.add_0_r. auto.
  - eapply mspecE_bind_ops; [apply (fuzz_one_E Km HKm); exact Hd|].
    intros rc'. apply mspecE_pure. intros ->. red_ops. rewrite Zdecimal_0. cbn [pieces_emit_of].
    eapply mspecE_seq with (R := SoA ps_so Km (so_after (S j)) (tr0 ++ ev_after (harness_stderr za d) (S j))).
    + destruct j as [|j].
      * eapply mspecE_conseq; [apply (stdout_emit_first ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (tr0 ++ evw 2 (harness_stderr za d)))| |].
        { intros s mo tr H. cbn [so_after ev_after] in H. rewrite app_nil_r in H. exact H. }
        intros a s mo tr H. cbn [so_after ev_after repeat evws zeros_out]. rewrite app_nil_r. rewrite <- app_assoc in H. exact H.
      * eapply mspecE_conseq; [apply (stdout_emit_next ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (zeros_out j) (tr0 ++ ev_after (harness_stderr za d) (S (S j))))| |].
        { rewrite zlength_zeros_out. unfold STDOUT_BUFSIZ. lia. }
        { intros s mo tr H. rewrite <- ev_after_S, app_assoc. exact H. }
        intros a s mo tr H. cbv beta in H. rewrite zeros_out_app in H. exact H.
    + intros _. replace (j + S n)%nat with (S j + n)%nat by lia. apply IH; auto; lia.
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

(* [comment removed for export] *)
Theorem target_run_E : forall Km cfg payload tr0, Km_ok Km -> zlength payload < 2^61 ->
  mspecE sel X (SoA ps_so Km stdout_init tr0) (Prog.run cfg payload)
    (fun rc s mo tr => SoA ps_so Km (so_after (Z.to_nat (Z.land cfg 3 + 1)))
                           (tr0 ++ ev_after (harness_stderr the_zapi payload) (Z.to_nat (Z.land cfg 3 + 1))) s mo tr /\ rc = 0).
Proof.
  intros Km cfg payload tr0 HKm Hd. unfold Prog.run, Target.target_run, ZTarget.target_run.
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
    cbn -[run_calls ev_after so_after].
    eapply mspecE_bind.
    + eapply mspecE_conseq; [apply (run_calls_E sel X the_zapi the_zapi_ok Km payload (S n) 0 tr0 HKm Hd); lia| |].
      * intros s mo tr H. cbn [so_after ev_after]. rewrite app_nil_r. exact H.
      * intros rc s mo tr H. exact H.
    + intros rc. apply mspecE_pure. intros ->. cbn [Nat.add].
      eapply mspecE_bind with (Q1 := fun _ => SoA ps_so Km (so_after (S n)) (tr0 ++ ev_after (harness_stderr the_zapi payload) (S n))).
      * apply (free_ops_E sel X). apply SoA_fstable. exact HKm.
      * intros u. apply mspecE_ret. intros s mo tr H. auto.
Qed.

End PhaseE.
End ProgDetTarget.


Module ProgDetDriver.
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Ceiling.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Mem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Canon. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetLogic OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetNodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetMalloc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetStdio OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDet.ProgDetTarget.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition diag_bytes (d : diag_msg) : list Z :=
  match d with
  | DUsage a => msg_usage a
  | DCannotOpen p => msg_cannot_open p
  | DReadError p => msg_read_error p
  | DOom => concat pieces_oom
  | DTooBig => msg_too_big
  | DShortHdr => msg_short_hdr
  | DCfgOverrun => msg_cfg_overrun
  end.

Definition diag_short (d : diag_msg) : Prop :=
  match d with DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32 | _ => True end.

Lemma zlen_str_small : forall s, zlength (str s) < 2^32 -> zlength (str s) < 2^61.
Proof. intros. lia. Qed.

Lemma concat_pieces_usage : forall a, concat (pieces_usage a) = msg_usage a.
Proof. intros a. unfold pieces_usage, msg_usage. cbn [concat]. rewrite !app_nil_l, app_nil_r. reflexivity. Qed.
Lemma concat_pieces_cannot_open : forall a, concat (pieces_cannot_open a) = msg_cannot_open a.
Proof. intros a. unfold pieces_cannot_open, msg_cannot_open. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.
Lemma concat_pieces_read_error : forall a, concat (pieces_read_error a) = msg_read_error a.
Proof. intros a. unfold pieces_read_error, msg_read_error. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.

Section Diag.
Context {St : Type}.
Variable sel : option bool.
Variable X : list event -> Prop.

Lemma s_diag_E : forall d tr0 (Kt : St -> Model -> Prop), diag_short d ->
  mspecE sel X (fun s mo tr => Kt s mo /\ tr = tr0) (@s_diag St d)
               (fun _ s mo tr => Kt s mo /\ tr = tr0 ++ evw 2 (diag_bytes d)).
Proof.
  intros d tr0 Kt Hd. destruct d as [a|a|a| | | |]; cbn [s_diag diag_bytes diag_short] in *.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_usage. reflexivity.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_cannot_open. reflexivity.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_read_error. reflexivity.
  - apply stderr_fwrite_E. vm_compute. reflexivity.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; vm_compute; reflexivity|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. reflexivity.
  - apply stderr_fwrite_E. vm_compute. reflexivity.
  - apply stderr_fwrite_E. vm_compute. reflexivity.
Qed.

End Diag.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fds_std : list (word * FdEntry) :=
  [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0));
    (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
    (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].

Lemma alloc_fd_std : alloc_fd fds_std = Z_to_bv 64 3.
Proof. vm_compute. reflexivity. Qed.

Lemma fd_free_std : fd_free_b fds_std = true.
Proof. vm_compute. reflexivity. Qed.

Lemma open_class_cases : forall path fs,
  (openable_b (map (Z_to_bv 8) path) fs = false /\ open_class path fs = OCFail)
  \/ (openable_b (map (Z_to_bv 8) path) fs = true /\ path_eqb (map (Z_to_bv 8) path) dot_path = true /\ open_class path fs = OCDir)
  \/ (openable_b (map (Z_to_bv 8) path) fs = true /\ path_eqb (map (Z_to_bv 8) path) dot_path = false /\
      exists data, fs_lookup fs (map (Z_to_bv 8) path) = Some data /\ open_class path fs = OCFile data).
Proof.
  intros path fs. unfold openable_b, open_class. cbv zeta.
  destruct (path_max <=? length (map (Z_to_bv 8) path))%nat; [left; auto|].
  destruct (map (Z_to_bv 8) path) as [|c p'] eqn:E; [left; auto|].
  destruct (path_eqb (c :: p') dot_path) eqn:Ed; [right; left; auto|].
  destruct (fs_lookup fs (c :: p')) as [data|] eqn:Ef; [right; right; eauto| left; auto].
Qed.

(* [comment removed for export] *)
Definition compat (sel : option bool) (b : bool) : Prop := forall b', sel = Some b' -> b = b'.

Definition sel_default (sel : option bool) : bool := match sel with Some b => b | None => false end.

Lemma compat_default : forall sel, compat sel (sel_default sel).
Proof. intros [b|] b' E; [injection E as ->; reflexivity| discriminate]. Qed.

(* [comment removed for export] *)
Definition ra_trace (path : list Z) (fs : Fs) (b : bool) : ctrace :=
  match (if b then open_class path fs else OCFail) with
  | OCFail => mkCT 2 (msg_cannot_open path) 2
  | OCDir => mkCT 2 (msg_read_error path) 2
  | OCFile data => file_trace (map bv_unsigned data)
  end.

Lemma ctrace_of_2 : forall argv fs b, Z.of_nat (length argv) = 2 -> ctrace_of argv fs b = ra_trace (nth 1 argv []) fs b.
Proof. intros argv fs b H. unfold ctrace_of. rewrite H. reflexivity. Qed.

Lemma ctrace_of_usage : forall argv fs b, Z.of_nat (length argv) <> 2 ->
  ctrace_of argv fs b = mkCT 2 (msg_usage (nth 0 argv [])) 2.
Proof. intros argv fs b H. unfold ctrace_of. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma firstn_add_skipn : forall {A} n k (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn k (skipn n l) = firstn (n + k) l.
Proof.
  intros A n. induction n as [|n IH]; intros k l H; [reflexivity|].
  destruct l as [|x l]; cbn in H; [lia|]. cbn [firstn skipn app Nat.add]. f_equal. apply IH. lia.
Qed.

Lemma firstn_prefix_len : forall {A} n c (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn c (skipn n l) = firstn (n + length (firstn c (skipn n l))) l.
Proof.
  intros A n c l H. rewrite <- firstn_add_skipn by exact H. f_equal.
  rewrite length_firstn. rewrite firstn_min_length. reflexivity.
Qed.

Lemma file_read_lit : forall data n cnt, 0 <= cnt < 2^64 -> Z.of_nat n < 2^64 ->
  file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt) = firstn (Z.to_nat cnt) (skipn n data).
Proof.
  intros data n cnt Hc Hn. rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by lia.
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition capk (c : Z) : Prop := exists k, (k <= 10)%nat /\ c = 65536 * 2 ^ (Z.of_nat k).

Lemma capk_le : forall c, capk c -> 65536 <= c <= 67108864.
Proof.
  intros c (k & Hk & ->). split.
  - pose proof (Z.pow_le_mono_r 2 0 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Z.pow_le_mono_r 2 (Z.of_nat k) 10 ltac:(lia) ltac:(lia)). change (2^10) with 1024 in *. lia.
Qed.

Lemma capk_double : forall c, capk c -> c < 67108864 -> capk (c * 2).
Proof.
  intros c (k & Hk & ->) Hlt. exists (S k). split.
  - destruct (Nat.eq_dec k 10) as [->|NE]; [cbn in Hlt; lia| lia].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Section ReadLoop.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.

Definition Ifile (p : list byte) (data : list byte) (st : @rd_st bptr) : assnE PState :=
  fun s mo tr => exists n, rd_content st = map bv_unsigned (firstn n data) /\ (n <= length data)%nat
    /\ fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some (FdFile p (Z_to_bv 64 (Z.of_nat n)))
    /\ m_fs mo = fs /\ fs_lookup fs p = Some data
    /\ Z.of_nat n <= rd_cap st /\ capk (rd_cap st) /\ ps_so s = stdout_init /\ tr = tr0.

Definition Qfile (data : list byte) (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => m_fs mo = fs /\ ps_so s = stdout_init /\
    match r with
    | RdExit => 67108864 <= zlength data /\ tr = tr0 ++ evw 2 msg_too_big
    | RdDone _ content => content = map bv_unsigned data /\ zlength data < 67108864 /\ tr = tr0
    end.

(* [comment removed for export] *)
Definition Kobs (fds : list (word * FdEntry)) (so : stdout_st) (tr1 : list event) : assnE PState :=
  fun s mo tr => m_fds mo = fds /\ m_fs mo = fs /\ ps_so s = so /\ tr = tr1.

Lemma Kobs_fstable : forall fds so tr1, fstable (Kobs fds so tr1).
Proof. intros fds so tr1 s mo tr s' mo' (H1 & H2 & H3 & H4) Hso Hfd Hfs. unfold Kobs. splits; congruence. Qed.

Lemma read_loop_body_file_E : forall p data st,
  mspecE sel X (Ifile p data st) (read_loop_body Prog.io raw_malloc raw_free rstage 3 path st)
    (fun r => match r with inl st' => Ifile p data st' | inr v => Qfile data v end).
Proof.
  intros p data st. unfold read_loop_body.
  apply mspecE_pointwise. intros s0 mo0 tr1 (n & Hc & Hn & Hfd & Hfs & Hdata & Hcap & Hk & Hso & ->).
  pose proof (capk_le _ Hk) as Hkb.
  assert (Hlen : zlength (rd_content st) = Z.of_nat n).
  { rewrite Hc. unfold zlength. rewrite length_map, length_firstn. lia. }
  eapply mspecE_bind with (Q1 := fun g s mo tr => match g with
       | None => Qfile data RdExit s mo tr
       | Some st1 => Ifile p data st1 s mo tr /\ rd_content st1 = rd_content st /\ Z.of_nat n < rd_cap st1 end).
  - destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Eq|NE].
    + destruct (MAX_INPUT <=? rd_cap st) eqn:Emax.
      * apply Z.leb_le in Emax. unfold MAX_INPUT in Emax.
        eapply mspecE_seq.
        { eapply mspecE_pre; [apply (s_diag_E sel X DTooBig tr0 (fun s mo => s = s0 /\ mo = mo0)); exact I|].
          intros s mo tr (-> & -> & ->). auto. }
        intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). unfold Qfile. splits; [exact Hfs| exact Hso| |reflexivity].
        assert (Z.of_nat n = 67108864) by lia. unfold zlength. lia.
      * apply Z.leb_gt in Emax. unfold MAX_INPUT in Emax.
        eapply mspecE_bind.
        { eapply mspecE_pre; [apply (raw_malloc_E sel X (rd_cap st * 2) (Kobs (m_fds mo0) stdout_init tr0)); [apply Kobs_fstable| apply size_ok; lia]|].
          intros s mo tr (-> & -> & ->). unfold Kobs. auto. }
        intros [nb|]; [|apply mspecE_pure; intros []; reflexivity].
        apply mspecE_pure. intros _.
        eapply mspecE_seq; [apply raw_free_E; apply Kobs_fstable|]. intros _.
        apply mspecE_ret. intros s mo tr (Hfd' & Hfs' & Hso' & ->). unfold Ifile. cbn [rd_content rd_cap].
        split; [|split; [reflexivity| lia]].
        exists n. splits; auto; try congruence; try lia. apply capk_double; [exact Hk| lia].
    + apply mspecE_ret. intros s mo tr (-> & -> & ->). split; [|split; [reflexivity| lia]].
      exists n. splits; auto.
  - intros [st1|]; [|apply mspecE_ret; intros s mo tr H; exact H].
    apply mspecE_pointwise. intros s1 mo1 tr1' ((n' & Hc1 & Hn1 & Hfd1 & Hfs1 & _ & Hcap1 & Hk1 & Hso1 & ->) & Hc' & Hlt).
    assert (En : n' = n).
    { rewrite Hc in Hc'. rewrite Hc1 in Hc'. apply (f_equal (@length Z)) in Hc'. rewrite !length_map, !length_firstn in Hc'. lia. }
    subst n'.
    pose proof (capk_le _ Hk1) as Hkb1.
    eapply mspecE_bind with (Q1 := fun s' s mo tr => s = s1 /\ mo = mo1 /\ tr = tr0); [apply mspecE_get; auto|]. intros _.
    cbv zeta. rewrite Hlen.
    set (cnt := Z.min (rd_cap st1 - Z.of_nat n) 65536).
    assert (Hcnt : 0 < cnt <= rd_cap st1 - Z.of_nat n) by (unfold cnt; lia).
    eapply mspecE_bind with (Q1 := fun a s mo tr => s = s1 /\ tr = tr0 /\ m_fs mo = fs /\
        a = RdData (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt)) /\
        fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some (FdFile p (Z_to_bv 64 (Z.of_nat n + Z.of_nat (length (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt))))))).
    { apply msysE_node; [exact I| |].
      - intros s mo tr (-> & -> & ->). apply nprog_read. rewrite Hfd1, Hfs1. rewrite Hdata. discriminate.
      - intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd.
        rewrite <- Hfs1 in Hdata.
        destruct (stepR_read_file sel 3 rstage cnt mo1 rsp mo' evs a p (Z_to_bv 64 (Z.of_nat n)) data ltac:(lia) Hfd1 Hdata Hst Hd)
          as (-> & -> & ->).
        rewrite app_nil_r. splits; auto.
        rewrite m_fds_with_fds, fd_lookup_insert, bv_eqb_refl. unfold len_word. rewrite lit_add_lit. reflexivity. }
    intros a. apply mspecE_pointwise. intros s2 mo2 tr2 (-> & -> & Hfs2 & -> & Hfd2).
    rewrite (file_read_lit data n cnt) in Hfd2 |- * by lia.
    set (bs := firstn (Z.to_nat cnt) (skipn n data)) in *.
    destruct (Nat.eqb_spec (length bs) 0) as [E0|NE0].
    + apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold Qfile. splits; [exact Hfs2| exact Hso1| | |reflexivity].
      * rewrite Hc1. f_equal. apply length_zero_iff_nil in E0. unfold bs in E0.
        assert (Hsk : skipn n data = []).
        { destruct (skipn n data) as [|x l] eqn:Esk; [reflexivity|]. exfalso.
          destruct (Z.to_nat cnt) eqn:Ec; [lia|]. cbn in E0. discriminate. }
        assert (Hnd : n = length data).
        { pose proof (length_skipn n data) as L. rewrite Hsk in L. cbn in L. lia. }
        subst n. apply firstn_all.
      * assert (Hsk : skipn n data = []).
        { apply length_zero_iff_nil in E0. unfold bs in E0.
          destruct (skipn n data) as [|x l] eqn:Esk; [reflexivity|]. exfalso.
          destruct (Z.to_nat cnt) eqn:Ec; [lia|]. cbn in E0. discriminate. }
        pose proof (length_skipn n data) as L. rewrite Hsk in L. cbn in L. unfold zlength. lia.
    + apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold Ifile. cbn [rd_content rd_cap].
      exists (n + length bs)%nat. splits; auto.
      * rewrite Hc1. unfold u8s_of_bytes. rewrite <- map_app. f_equal. apply firstn_prefix_len. exact Hn1.
      * unfold bs. rewrite length_firstn, length_skipn. lia.
      * rewrite Hfd2. f_equal. f_equal. f_equal. lia.
      * unfold bs. rewrite length_firstn. lia.
Qed.

Definition Idir (st : @rd_st bptr) : assnE PState :=
  fun s mo tr => fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some FdDir /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0
                 /\ rd_content st = [] /\ rd_cap st = 65536.

Definition Qdir (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => r = RdExit /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0 ++ evw 2 (msg_read_error path).

Lemma read_loop_body_dir_E : forall st, zlength path < 2^32 ->
  mspecE sel X (Idir st) (read_loop_body Prog.io raw_malloc raw_free rstage 3 path st)
    (fun r => match r with inl st' => Idir st' | inr v => Qdir v end).
Proof.
  intros st Hpath. unfold read_loop_body.
  apply mspecE_pointwise. intros s0 mo0 tr1 (Hfd & Hfs & Hso & -> & Hc & Hcap).
  rewrite Hc, Hcap. cbn [zlength length Z.of_nat]. change (0 =? 65536) with false. cbv iota.
  eapply mspecE_bind with (Q1 := fun g s mo tr => g = Some st /\ s = s0 /\ mo = mo0 /\ tr = tr0); [apply mspecE_ret; auto|].
  intros g. apply mspecE_pointwise. intros s1 mo1 tr2 (-> & -> & -> & ->).
  eapply mspecE_bind with (Q1 := fun s' s mo tr => s = s0 /\ mo = mo0 /\ tr = tr0); [apply mspecE_get; auto|]. intros _.
  cbv zeta. rewrite Hcap, Hc. change (Z.min (65536 - zlength (@nil Z)) 65536) with 65536.
  eapply mspecE_bind with (Q1 := fun a s mo tr => s = s0 /\ mo = mo0 /\ tr = tr0 /\ exists e, a = RdErr e).
  { apply msysE_node; [exact I| |].
    - intros s mo tr (-> & -> & ->). apply nprog_read. rewrite Hfd. exact I.
    - intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd.
      destruct (stepR_read_dir sel 3 rstage 65536 mo0 rsp mo' evs a ltac:(lia) Hfd Hst Hd) as (-> & -> & He).
      rewrite app_nil_r. auto. }
  intros a. apply mspecE_pointwise. intros s2 mo2 tr3 (-> & -> & -> & e & ->).
  eapply mspecE_seq.
  { eapply mspecE_pre; [apply (s_diag_E sel X (DReadError path) tr0 (fun s mo => s = s0 /\ mo = mo0)); exact Hpath|].
    intros s mo tr (-> & -> & ->). auto. }
  intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). unfold Qdir. auto.
Qed.

End ReadLoop.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section ReadAll.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.
Hypothesis Hpath : zlength path < 2^32.

Definition Qra (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => m_fs mo = fs /\ ps_so s = stdout_init /\
    match r with
    | RdExit => exists b, compat sel b /\ tr = tr0 ++ evws (ct_chunks (ra_trace path fs b))
                          /\ ct_code (ra_trace path fs b) = 2
    | RdDone _ content => exists data, open_class path fs = OCFile data /\ content = map bv_unsigned data
                          /\ zlength data < 67108864 /\ compat sel true /\ tr = tr0
    end.

Lemma Z_to_bv_3 : forall v, 3 <= v <= 4096 -> Z_to_bv 64 v = Z_to_bv 64 3 -> v = 3.
Proof.
  intros v Hv E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. exact E.
Qed.

Lemma read_all_E :
  mspecE sel X (fun s mo tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0)
    (read_all Prog.io raw_malloc raw_free rstage path) Qra.
Proof.
  unfold read_all. apply mspecE_pointwise. intros s0 mo0 tr1 (Hfd0 & Hfs0 & Hso0 & ->).
  set (p := map (Z_to_bv 8) path).
  eapply mspecE_bind with (Q1 := fun a s mo tr => s = s0 /\ tr = tr0 /\ m_fs mo = fs /\
      match a with
      | SErr _ => (forall b, sel = Some b -> b && open_admits p mo0 = false)
      | SVal v => v = 3 /\ openable_b p fs = true /\ compat sel true
                  /\ m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (if path_eqb p dot_path then FdDir else FdFile p (Z_to_bv 64 0))
      end).
  { apply msysE_node; [exact I| intros; apply nprog_open|].
    intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd.
    destruct (stepR_open sel p mo0 rsp mo' evs a Hst Hd) as (-> & Ha). rewrite app_nil_r.
    destruct a as [e|v].
    - destruct Ha as (-> & Hb). auto.
    - destruct Ha as (Hv & Hr & Hop & Hb & ->). rewrite Hfd0, alloc_fd_std in Hv. apply Z_to_bv_3 in Hv; [|exact Hr]. subst v.
      rewrite m_fs_with_fds, m_fds_with_fds. rewrite Hfs0 in Hop. rewrite Hfd0. splits; auto.
      intros b' E. destruct (Hb b' E) as [-> _]. reflexivity. }
  intros a. apply mspecE_pointwise. intros s1 mo1 tr2 (-> & -> & Hfs1 & Ha).
  destruct a as [e|v].
  - (* [comment removed for export] *)
    eapply mspecE_seq.
    { eapply mspecE_pre; [apply (s_diag_E sel X (DCannotOpen path) tr0 (fun s mo => s = s0 /\ mo = mo1)); exact Hpath|].
      intros s mo tr (-> & -> & ->). auto. }
    intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). unfold Qra. splits; auto.
    exists (sel_default sel). split; [apply compat_default|].
    assert (Hc : ra_trace path fs (sel_default sel) = mkCT 2 (msg_cannot_open path) 2).
    { unfold ra_trace. destruct (sel_default sel) eqn:Ed; [|reflexivity].
      destruct sel as [b|]; [|discriminate]. cbn in Ed. subst b. specialize (Ha true eq_refl).
      cbn [andb] in Ha. unfold open_admits in Ha. rewrite Hfd0, fd_free_std, Hfs0, andb_true_r in Ha.
      destruct (open_class_cases path fs) as [(_ & ->)|[(Hop & _)|(Hop & _)]]; [reflexivity| fold p in Hop; congruence| fold p in Hop; congruence]. }
    rewrite Hc. unfold mkCT. cbn [ct_chunks ct_code evws fst snd]. auto.
  - destruct Ha as (-> & Hop & Hcomp & Hfd1).
    eapply mspecE_bind.
    { eapply mspecE_pre; [apply (raw_malloc_E sel X 65536 (Kobs fs (m_fds mo1) stdout_init tr0)); [apply Kobs_fstable| apply size_ok; lia]|].
      intros s mo tr (-> & -> & ->). unfold Kobs. auto. }
    intros [buf|]; [|apply mspecE_pure; intros []; reflexivity]. apply mspecE_pure. intros _.
    destruct (open_class_cases path fs) as [(Hop' & _)|[(_ & Hdot & Hcl)|(_ & Hndot & data & Hdata & Hcl)]];
      [fold p in Hop'; congruence| |].
    + (* [comment removed for export] *)
      fold p in Hdot. rewrite Hdot in Hfd1.
      eapply mspecE_bind.
      { eapply mspecE_pre.
        - apply (mspecE_loop sel X (read_loop_body Prog.io raw_malloc raw_free rstage 3 path)
                  (Idir fs tr0) (Qdir fs path tr0)).
          intros st. apply read_loop_body_dir_E. exact Hpath.
        - intros s mo tr (Hfd & Hfs & Hso & ->). unfold Idir. cbn [rd_content rd_cap]. splits; auto.
          rewrite Hfd, Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
      intros r. apply mspecE_pointwise. intros s2 mo2 tr3 (-> & Hfs2 & Hso2 & ->).
      apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold Qra. splits; auto.
      exists true. split; [exact Hcomp|]. unfold ra_trace. rewrite Hcl. unfold mkCT. cbn [ct_chunks ct_code evws fst snd]. auto.
    + (* [comment removed for export] *)
      fold p in Hndot, Hdata. rewrite Hndot in Hfd1.
      eapply mspecE_bind.
      { eapply mspecE_pre.
        - apply (mspecE_loop sel X (read_loop_body Prog.io raw_malloc raw_free rstage 3 path)
                  (Ifile fs tr0 p data) (Qfile fs tr0 data)).
          intros st. apply read_loop_body_file_E.
        - intros s mo tr (Hfd & Hfs & Hso & ->). unfold Ifile. exists 0%nat. cbn [rd_content rd_cap firstn map].
          splits; auto; try lia.
          + rewrite Hfd, Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity.
          + exists 0%nat. split; [lia| reflexivity]. }
      intros r. destruct r as [|buf' content].
      * apply mspecE_ret. intros s mo tr (Hfs2 & Hso2 & Hbig & ->). unfold Qra. splits; auto.
        exists true. split; [exact Hcomp|]. unfold ra_trace. rewrite Hcl.
        assert (Ht : file_trace (map bv_unsigned data) = mkCT 2 msg_too_big 2).
        { unfold file_trace. replace (zlength (map bv_unsigned data)) with (zlength data) by (unfold zlength; rewrite length_map; reflexivity).
          destruct (Z.leb_spec 67108864 (zlength data)); [reflexivity| lia]. }
        rewrite Ht. unfold mkCT. cbn [ct_chunks ct_code evws fst snd]. auto.
      * apply mspecE_pointwise. intros s2 mo2 tr3 (Hfs2 & Hso2 & -> & Hsmall & ->).
        eapply mspecE_bind with (Q1 := fun _ s mo tr => s = s2 /\ m_fs mo = fs /\ tr = tr0).
        { apply msysE_node; [exact I| intros; apply nprog_close; lia|].
          intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd. destruct (stepR_close sel 3 mo2 rsp mo' evs Hst) as (-> & Hfs').
          rewrite app_nil_r. splits; congruence. }
        intros _. apply mspecE_ret. intros s mo tr (-> & Hfs3 & ->). unfold Qra. splits; auto.
        exists data. auto.
Qed.

End ReadAll.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Main.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable tr0 : list event.

(* [comment removed for export] *)
Definition Qmain (argv : list (list Z)) (code : Z) : assnE PState :=
  fun s mo tr => exists b, compat sel b /\ code = ct_code (ctrace_of argv fs b) /\ m_fs mo = fs
     /\ zlength (so_buf (ps_so s)) < 2^62
     /\ tr ++ evw 1 (so_buf (ps_so s)) = tr0 ++ evws (ct_chunks (ctrace_of argv fs b)).

Lemma Km_fs : Km_ok (fun mo => m_fs mo = fs).
Proof. intros mo mo' H _ E. congruence. Qed.

Lemma zlength_map_bv : forall (data : list byte), zlength (map bv_unsigned data) = zlength data.
Proof. intros. unfold zlength. rewrite length_map. reflexivity. Qed.

(* [comment removed for export] *)
Lemma err_exit_E : forall d buf fds tr1, diag_short d ->
  mspecE sel X (Kobs fs fds stdout_init tr1)
    (mbind (io_diag Prog.io d) (fun _ => mbind (raw_free buf) (fun _ => mret 2)))
    (fun c s mo tr => c = 2 /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr1 ++ evw 2 (diag_bytes d)).
Proof.
  intros d buf fds tr1 Hd.
  eapply mspecE_seq with (R := Kobs fs fds stdout_init (tr1 ++ evw 2 (diag_bytes d))).
  { eapply mspecE_conseq; [apply (s_diag_E sel X d tr1 (fun s mo => m_fds mo = fds /\ m_fs mo = fs /\ ps_so s = stdout_init)); exact Hd| |].
    - intros s mo tr (H1 & H2 & H3 & H4). auto.
    - intros _ s mo tr ((H1 & H2 & H3) & H4). unfold Kobs. auto. }
  intros _. eapply mspecE_seq; [apply raw_free_E; apply Kobs_fstable|]. intros _.
  apply mspecE_ret. intros s mo tr (H1 & H2 & H3 & H4). auto.
Qed.

Lemma file_trace_ok : forall content, zlength content < 67108864 ->
  ~ zlength content < HDR_MIN -> ~ zlength content < HDR_MIN + Z.land (le16 content) 0x7fff ->
  file_trace content = mkCTc (call_chunks (harness_msg (skipn (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content))
                                          (Z.to_nat (Z.land (if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) 3 + 1))) 0.
Proof.
  intros content Hb H1 H2. unfold file_trace, HDR_MIN, le16 in *.
  destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [lia|].
  unfold cfg_len. destruct (Z.ltb_spec (zlength content) (6 + Z.land (znth content 0 + znth content 1 * 256) 32767)); [lia|].
  reflexivity.
Qed.

Lemma main_model_E : forall argv, Forall (fun a => zlength a < 2^32) argv ->
  mspecE sel X (fun s mo tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0)
    (main_model Prog.io raw_malloc raw_free rstage alloc_init Prog.run alloc_count argv) (Qmain argv).
Proof.
  intros argv Hargv. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspecE_pointwise. intros s0 mo0 tr1 (Hfd0 & Hfs0 & Hso0 & ->).
  destruct (Z.eqb_spec (Z.of_nat (length argv)) 2) as [E2|NE2]; cbn [negb].
  - (* [comment removed for export] *)
    eapply mspecE_bind; [eapply mspecE_pre; [apply (read_all_E sel X rstage fs (nth 1 argv []) tr0 (Hnth 1%nat))|]|].
    { intros s mo tr (-> & -> & ->). auto. }
    intros [|buf content].
    + apply mspecE_ret. intros s mo tr (Hfs & Hso & b & Hb & -> & Hcode). exists b.
      rewrite ctrace_of_2 by exact E2. splits; auto; rewrite Hso; [unfold zlength; cbn; lia|].
      cbn [so_buf stdout_init evw map]. rewrite app_nil_r. reflexivity.
    + apply mspecE_pointwise. intros s1 mo1 tr2 (Hfs1 & Hso1 & data & Hcl & -> & Hsmall & Hcomp & ->).
      assert (Hct : ctrace_of argv fs true = file_trace (map bv_unsigned data)).
      { rewrite ctrace_of_2 by exact E2. unfold ra_trace. rewrite Hcl. reflexivity. }
      pose proof (zlength_map_bv data) as Hzl.
      set (content := map bv_unsigned data) in *.
      assert (Herr : forall d, diag_short d -> file_trace content = mkCT 2 (diag_bytes d) 2 ->
                mspecE sel X (fun s mo tr => s = s1 /\ mo = mo1 /\ tr = tr0)
                  (mbind (io_diag Prog.io d) (fun _ => mbind (raw_free buf) (fun _ => mret 2))) (Qmain argv)).
      { intros d Hd Hft. eapply mspecE_conseq; [apply (err_exit_E d buf (m_fds mo1) tr0 Hd)| |].
        - intros s mo tr (-> & -> & ->). unfold Kobs. auto.
        - intros c s mo tr (-> & Hfs & Hso & ->). exists true. rewrite Hct, Hft. unfold mkCT. cbn [ct_code ct_chunks evws fst snd].
          splits; auto; rewrite Hso; [unfold zlength; cbn; lia|]. cbn [so_buf stdout_init evw map]. apply app_nil_r. }
      cbv zeta.
      destruct (Z.ltb_spec (zlength content) HDR_MIN) as [Hshort|Hlong].
      * apply Herr; [exact I|]. unfold file_trace, HDR_MIN in *.
        destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [reflexivity| lia].
      * destruct (Z.ltb_spec (zlength content) (HDR_MIN + Z.land (le16 content) 0x7fff)) as [Hov|Hok].
        -- apply Herr; [exact I|]. unfold file_trace, HDR_MIN, cfg_len, le16 in *.
           destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [lia|].
           destruct (Z.ltb_spec (zlength content) (6 + Z.land (znth content 0 + znth content 1 * 256) 32767)); [reflexivity| lia].
        -- rewrite (file_trace_ok content ltac:(lia) ltac:(lia) ltac:(lia)) in Hct.
           set (cfg := if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) in *.
           destruct (calls_pos cfg) as [Hc1 Hc2]. destruct (Z.to_nat (Z.land cfg 3 + 1)) as [|j] eqn:Ej; [lia|].
           (* [comment removed for export] *)
           eapply mspecE_seq with (R := SoA ps_so (fun mo => m_fs mo = fs) stdout_init tr0).
           { unfold alloc_init. apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold SoA. auto. }
           intros _.
           eapply mspecE_bind.
           { apply (target_run_E sel X (fun mo => m_fs mo = fs) cfg _ tr0 Km_fs).
             unfold zlength in *. rewrite length_skipn. lia. }
           intros status. apply mspecE_pure. intros ->. rewrite Ej.
           set (M := harness_stderr the_zapi (skipn (Z.to_nat (6 + Z.land (le16 content) 32767)) content)) in *.
           eapply mspecE_bind with (Q1 := fun st' => fun s mo tr => SoA ps_so (fun mo => m_fs mo = fs) (so_after (S j)) (tr0 ++ ev_after M (S j)) s mo tr /\ st' = 0).
           { destruct (Z.testbit (le16 content) 15).
             - unfold alloc_count.
               eapply mspecE_bind with (Q1 := fun n s mo tr => SoA ps_so (fun mo => m_fs mo = fs) (so_after (S j)) (tr0 ++ ev_after M (S j)) s mo tr /\ n = 0);
                 [apply mspecE_ret; intros s mo tr H; auto|].
               intros n. apply mspecE_pure. intros ->. apply mspecE_ret. intros s mo tr H. split; [exact H|]. reflexivity.
             - apply mspecE_ret. intros s mo tr H. auto. }
           intros status'. apply mspecE_pure. intros ->.
           eapply mspecE_seq; [apply raw_free_E; apply SoA_fstable; apply Km_fs|]. intros _.
           apply mspecE_ret. intros s mo tr (Hfs & Hso & ->). exists true. rewrite Hct. cbn [ct_code ct_chunks].
           rewrite Hso. cbn [so_after so_buf]. splits; auto.
           ++ rewrite zlength_zeros_out. lia.
           ++ unfold call_chunks, harness_msg. fold M. rewrite !evws_app. cbn [ev_after evws fst snd]. rewrite <- !app_assoc. reflexivity.
  - (* [comment removed for export] *)
    eapply mspecE_seq.
    { eapply mspecE_pre; [apply (s_diag_E sel X (DUsage (nth 0 argv [])) tr0 (fun s mo => s = s0 /\ mo = mo0)); exact (Hnth 0%nat)|].
      intros s mo tr (-> & -> & ->). auto. }
    intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). exists (sel_default sel).
    rewrite ctrace_of_usage by exact NE2. unfold mkCT. cbn [ct_code ct_chunks evws fst snd diag_bytes]. split; [apply compat_default|].
    splits; auto; rewrite Hso0; [unfold zlength; cbn; lia|]. cbn [so_buf stdout_init evw map]. apply app_nil_r.
Qed.

End Main.
End ProgDetDriver.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetLogic OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetNodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetMalloc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDetStdio OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDet.ProgDetTarget OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDet.ProgDetDriver.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.World Require Import Tgt_example_small_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* [comment removed for export] *)
Definition Xcanon (sel : option bool) (argv : list (list Z)) (fs : Fs) (tr : list event) : Prop :=
  exists b, compat sel b /\ tr = ct_events fs (ctrace_of argv fs b).

Lemma ct_code_cases : forall argv fs b, ct_code (ctrace_of argv fs b) = 0 \/ ct_code (ctrace_of argv fs b) = 2.
Proof.
  intros argv fs b. unfold ctrace_of. destruct (negb _); [right; reflexivity|].
  destruct (if b then open_class _ fs else OCFail) as [| |data]; try (right; reflexivity).
  unfold file_trace, mkCT. repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; auto.
Qed.

Lemma exit_code_small : forall c, c = 0 \/ c = 2 -> exit_code c = Z_to_bv 64 c.
Proof. intros c [->| ->]; apply bv_eq; vm_compute; reflexivity. Qed.

Section Whole.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable rstage : Z.
Variable fs : Fs.
Variable argv : list (list Z).
Hypothesis Hargv : Forall (fun a => zlength a < 2^32) argv.

Let X := Xcanon sel argv fs.

Lemma startup_E : forall (P : assnE PState),
  (forall s mo tr mo', P s mo tr -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> P s mo' tr) ->
  mspecE sel X P startup (fun _ => P).
Proof.
  intros P HP. unfold startup.
  eapply mspecE_seq with (R := P); [|intros _; apply mspecE_ret; auto].
  apply msysE_node; [exact I| intros; apply nprog_set_tid|].
  intros s mo tr rsp mo' evs a H Hst _. destruct (stepR_set_tid sel mo rsp mo' evs Hst) as (-> & Hfd & Hfs).
  rewrite app_nil_r. eapply HP; eauto.
Qed.

Lemma exit_model_E : forall code,
  mspecE sel X (Qmain sel fs [] argv code) (exit_model Prog.io code) (fun _ _ _ _ => False).
Proof.
  intros code. unfold exit_model. apply mspecE_pointwise. intros s0 mo0 tr0 (b & Hb & Hcode & Hfs & Hl & Htr).
  eapply mspecE_seq.
  { eapply mspecE_pre; [apply (stdout_exit_flush_E ps_so set_so_ps sel X (fun _ _ => eq_refl) (fun mo => m_fs mo = fs) (ps_so s0) tr0 Hl)|].
    intros s mo tr (-> & -> & ->). unfold SoA. auto. }
  intros _. apply msysE_exit. intros s mo tr (Hfs' & ->). exists b. split; [exact Hb|].
  rewrite Htr, Hfs', Hcode, exit_code_small by apply ct_code_cases. unfold ct_events. cbn [app]. reflexivity.
Qed.

Lemma prog_with_E : forall (P0 : assnE PState),
  (forall s mo tr, P0 s mo tr -> m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = []) ->
  mspecE sel X P0 (prog_with rstage argv) (fun _ _ _ _ => False).
Proof.
  intros P0 HP0. unfold prog_with.
  eapply mspecE_seq with (R := fun s mo tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = []).
  { eapply mspecE_pre; [apply startup_E|exact HP0]. intros s mo tr mo' (H1 & H2 & H3 & H4) E1 E2. splits; congruence. }
  intros _. eapply mspecE_bind; [apply (main_model_E sel X rstage fs [] argv Hargv)|].
  intros code. apply exit_model_E.
Qed.

End Whole.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma prog_twfE : forall {CE__ : Ceiling} sel segs rstage argv mo,
  Forall (fun a => zlength a < 2^32) (argv_Z argv) -> m_fds mo = fds_std ->
  twfE sel (Xcanon sel (argv_Z argv) (m_fs mo)) (prog segs rstage argv) mo [] (fun _ _ _ => True).
Proof.
  intros CE sel segs rstage argv mo Hargv Hfd. unfold prog. apply twfE_ebind.
  eapply twfE_mono.
  - apply (prog_with_E sel rstage (m_fs mo) (argv_Z argv) Hargv (fun s mo' tr => s = ps_init (reservedZ segs) /\ mo' = mo /\ tr = [])).
    + intros s mo' tr (-> & -> & ->). splits; auto.
    + auto.
  - intros p mo' tr' [].
Qed.

Lemma run_ceiling_eq : forall segs pc ph en inp,
  in_va_size inp = Sv48 ->
  valid_entry (mkImage segs pc ph) en inp ->
  bv_unsigned (en_sp en) - stack_max_size = @alloc_ceiling (run_ceiling en).
Proof.
  intros segs pc ph en inp Hsv48 Hve. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hve.
  destruct en as [sp brk mb rnd]. destruct Hve as (Hsp & _ & _ & _). destruct Hsp as (H1 & H2 & H3).
  cbn [en_sp]. unfold run_ceiling, sp_window_lo, sp_window_hi, stack_max_size in *. cbn [en_sp].
  rewrite ceiling_of_sp_eq; [reflexivity| lia| exact H3].
Qed.

Theorem prog_det_gen : forall segs rstage pc ph lim,
  segs_ok segs ->
  prog_no_enomem_stmt segs rstage pc ph lim ->
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  forall tr, tree_traces (the_prog segs rstage inp en) (mo0 segs lim en inp) tr
             <-> canonT (argv_Z (in_argv inp)) (in_fs inp) tr.
Proof.
  intros segs rstage pc ph lim Hsegs Hne en inp Hve Hvi tr.
  pose proof (prog_model_ok (CE__ := run_ceiling en) segs rstage pc ph lim en inp Hsegs Hve Hvi
                (run_ceiling_eq segs pc ph en inp (vie_va_size _ Hvi) Hve)) as [Hl Hs].
  pose proof (Hne en inp Hve Hvi) as Hne'. unfold the_prog in *.
  set (t := @prog (run_ceiling en) segs rstage (in_argv inp)) in *.
  set (mo := mo0 segs lim en inp) in *.
  assert (HPn : tsafe nstep Pn t mo) by (apply tsafe_Pn; [exact Hs| exact Hne'| apply mo0_minv; exact (valid_input_either_channel_reader inp Hvi)| apply mo0_not_halted]).
  assert (Hargv : Forall (fun a => zlength a < 2^32) (argv_Z (in_argv inp))) by (apply argv_Z_short; exact (proj1 Hvi)).
  assert (Hfd : m_fds mo = fds_std) by (unfold mo, TopLevel.mo0; reflexivity).
  assert (Hfs : m_fs mo = in_fs inp) by (unfold mo, TopLevel.mo0; reflexivity).
  split.
  - intros (full & Hfull & Hp).
    apply ttrace_split in Hfull. destruct Hfull as [Hx|(r & mo' & Hpath)]; [|exfalso; exact (Hl _ _ _ Hpath)].
    pose proof (texit_nstep_stepR t mo full HPn Hx) as HxR.
    pose proof (twfE_texit None _ t mo [] _ full (prog_twfE (CE__ := run_ceiling en) None segs rstage (in_argv inp) mo Hargv Hfd) HxR) as (b & _ & E).
    cbn [app] in E. rewrite Hfs in E. apply canonT_iff. exists b. rewrite <- E. exact Hp.
  - intros Hc. apply canonT_iff in Hc. destruct Hc as (ok & Hp).
    pose proof (prog_twfE (CE__ := run_ceiling en) (Some ok) segs rstage (in_argv inp) mo Hargv Hfd) as Htw.
    destruct (twfE_exists (Some ok) _ t mo [] _ Htw HPn Hl) as (full & Hx).
    pose proof (twfE_texit (Some ok) _ t mo [] _ full Htw Hx) as (b & Hb & E).
    rewrite (Hb ok eq_refl) in E. cbn [app] in E. rewrite Hfs in E.
    exists full. split; [apply ttrace_split; left; exact (texit_stepR_nstep (Some ok) t mo full Hx)|]. rewrite E. exact Hp.
Qed.

(* [comment removed for export] *)
Theorem prog_det :
  prog_no_enomem_stmt psegs pstage Src_zlib_example_small_fuzzer_repro.M.init_pc Src_zlib_example_small_fuzzer_repro.M.phdrs source_alloc_limit ->
  forall en inp,
    valid_entry (mkImage psegs Src_zlib_example_small_fuzzer_repro.M.init_pc Src_zlib_example_small_fuzzer_repro.M.phdrs) en inp ->
    valid_input_either inp ->
  forall tr, tree_traces (the_prog psegs pstage inp en) (mo0 psegs source_alloc_limit en inp) tr
             <-> canonT (argv_Z (in_argv inp)) (in_fs inp) tr.
Proof. intros Hne. apply prog_det_gen; [exact segs_ok_psegs| exact Hne]. Qed.

(* [comment removed for export] *)
Theorem prog_det_U :
  prog_no_enomem_stmt usegs ustage Tgt_example_small_fuzzer_ubsan.M.init_pc Tgt_example_small_fuzzer_ubsan.M.phdrs target_alloc_limit ->
  forall en inp,
    valid_entry (mkImage usegs Tgt_example_small_fuzzer_ubsan.M.init_pc Tgt_example_small_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input_either inp ->
  forall tr, tree_traces (the_prog usegs ustage inp en) (mo0 usegs target_alloc_limit en inp) tr
             <-> canonT (argv_Z (in_argv inp)) (in_fs inp) tr.
Proof. intros Hne. apply prog_det_gen; [exact segs_ok_usegs| exact Hne]. Qed.

(* [comment removed for export] *)
Corollary trees_equiv_of_no_enomem :
  prog_no_enomem_stmt psegs pstage Src_zlib_example_small_fuzzer_repro.M.init_pc Src_zlib_example_small_fuzzer_repro.M.phdrs source_alloc_limit ->
  prog_no_enomem_stmt usegs ustage Tgt_example_small_fuzzer_ubsan.M.init_pc Tgt_example_small_fuzzer_ubsan.M.phdrs target_alloc_limit ->
  forall (enP enU : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage psegs Src_zlib_example_small_fuzzer_repro.M.init_pc Src_zlib_example_small_fuzzer_repro.M.phdrs) enP inp ->
    valid_entry (mkImage usegs Tgt_example_small_fuzzer_ubsan.M.init_pc Tgt_example_small_fuzzer_ubsan.M.phdrs) enU inp ->
    valid_input_either inp ->
    trace_equiv (tree_traces (the_prog psegs pstage inp enP) (mo0 psegs source_alloc_limit enP inp))
                (tree_traces (the_prog usegs ustage inp enU) (mo0 usegs target_alloc_limit enU inp)).
Proof.
  intros HP HU enP enU inp HvP HvU Hvi tr.
  rewrite (prog_det HP enP inp HvP Hvi tr). rewrite (prog_det_U HU enU inp HvU Hvi tr). reflexivity.
Qed.

(* [comment removed for export] *)
