(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Canon.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness ZTarget ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Target TargetSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw Target.ops lib_free_opt].

Section TargetE.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable za : zapiD.

Let ops : target_ops (Monad.M PState) bptr := Target.ops raw_malloc raw_free ps_so set_so_ps.

Lemma mspecE_ret_ops {A} (a : A) (P : assnE PState) (Q : A -> assnE PState) :
  (forall s mo tr, P s mo tr -> Q a s mo tr) -> mspecE sel X P (ret ops a) Q.
Proof. intros H. cbn. apply mspecE_ret. exact H. Qed.

Lemma mspecE_bind_ops {A B} (m : Monad.M PState A) (f : A -> Monad.M PState B) P Q1 Q :
  mspecE sel X P m Q1 -> (forall a, mspecE sel X (Q1 a) (f a) Q) -> mspecE sel X P (bind ops m f) Q.
Proof. intros. cbn. eapply mspecE_bind; eauto. Qed.

Lemma mspecE_unr_ops {A} (P : assnE PState) (Q : A -> assnE PState) : mspecE sel X P (unreachable ops) Q.
Proof. red_ops. apply mspecE_munr. Qed.

Lemma size_ok : forall n, n < 2^62 -> Malloc.size_overflows n = false.
Proof. intros n H. unfold Malloc.size_overflows. apply Z.leb_gt. lia. Qed.

Definition Km_ok (Km : Model -> Prop) : Prop := forall mo mo', Km mo -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> Km mo'.

Lemma SoA_fstable : forall Km so tr0, Km_ok Km -> fstable (SoA ps_so Km so tr0).
Proof.
  intros Km so tr0 HKm s mo tr s' mo' (H1 & H2 & H3) Hso Hfd Hfs. split; [eapply HKm; eauto|]. split; [congruence| exact H3].
Qed.

Lemma dwbits_rangeE : forall p, 9 <= dwbits p <= 15.
Proof. intros p. unfold dwbits. pose proof (Z.mod_pos_bound p 8 ltac:(lia)). destruct (Z.eqb_spec (8 + p mod 8) 8); lia. Qed.

Lemma dmem_rangeE : forall p, 1 <= dmem p <= 9.
Proof. intros p. unfold dmem. pose proof (Z.mod_pos_bound p 9 ltac:(lia)). lia. Qed.

Lemma zsizesE : forall p,
  zd_dstate < 2^62 /\ zd_dwin p < 2^62 /\ zd_dprev p < 2^62 /\ zd_dhead p < 2^62 /\ zd_dpend p < 2^62 /\ zd_isize < 2^62 /\ zd_wsize < 2^62.
Proof.
  intros p. pose proof (dwbits_rangeE p) as Hw. pose proof (dmem_rangeE p) as Hm.
  assert (A : 0 < 2 ^ dwbits p <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (B : 0 < 2 ^ (dmem p + 7) <= 2 ^ 16) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (C : 0 < 2 ^ (dmem p + 6) <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  unfold zd_dstate, zd_dwin, zd_dprev, zd_dhead, zd_dpend, zd_isize, zd_wsize.
  change (2 ^ 15) with 32768 in *. change (2 ^ 16) with 65536 in *. change (2 ^ 62) with 4611686018427387904. lia.
Qed.

Section Stable.
Variable K : assnE PState.
Hypothesis HK : fstable K.

Lemma malloc_ops_E : forall n, n < 2^62 ->
  mspecE sel X K (lib_malloc ops n) (fun r s mo tr => K s mo tr /\ r <> None).
Proof. intros n Hn. red_ops. apply raw_malloc_E; [exact HK| apply size_ok; exact Hn]. Qed.

Lemma must_malloc_E : forall n, n < 2^62 -> mspecE sel X K (must_malloc ops n) (fun _ => K).
Proof.
  intros n Hn. unfold must_malloc. eapply mspecE_bind_ops; [apply malloc_ops_E; exact Hn|].
  intros r. apply mspecE_pure. intros Nr. destruct r as [p|]; [|contradiction]. apply mspecE_ret_ops. intros s mo tr H. exact H.
Qed.

Lemma free_ops_E : forall p, mspecE sel X K (lib_free ops p) (fun _ => K).
Proof. intros [p|]; red_ops; [apply raw_free_E; exact HK| apply mspecE_ret; auto]. Qed.

Lemma deflate_init2D_E : forall p, mspecE sel X K (deflate_init2D ops p) (fun _ => K).
Proof.
  intros p. destruct (zsizesE p) as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_init2D.
  eapply mspecE_bind_ops; [apply must_malloc_E; exact H1|]. intros sp.
  eapply mspecE_bind_ops; [apply must_malloc_E; exact H2|]. intros wp.
  eapply mspecE_bind_ops; [apply must_malloc_E; exact H3|]. intros pp.
  eapply mspecE_bind_ops; [apply must_malloc_E; exact H4|]. intros hp.
  eapply mspecE_bind_ops; [apply must_malloc_E; exact H5|]. intros bp.
  apply mspecE_ret_ops. intros s mo tr H. exact H.
Qed.

Lemma deflate_endD_E : forall b, mspecE sel X K (deflate_endD ops b) (fun _ => K).
Proof.
  intros [[[[sp wp] pp] hp] bp]. unfold deflate_endD.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro. apply free_ops_E.
Qed.

Definition idl_rel (r : @idlres bptr za) (p : @idres za) : Prop :=
  match r, p with
  | ILDdone x _, IDdone x' => x = x'
  | ILDbaddict _, IDbaddict _ => True
  | ILDerr rc _, IDerr rc' _ => rc = rc'
  | _, _ => False
  end.

Lemma iloopD_E : forall fuel dict dictId x w,
  mspecE sel X K (iloopD ops za fuel dict dictId x w)
         (fun r s mo tr => K s mo tr /\ idl_rel r (idl_pure za fuel dict dictId x)).
Proof.
  destruct (zsizesE 0) as (_ & _ & _ & _ & _ & _ & HW).
  induction fuel as [|f IH]; intros dict dictId x w; cbn [iloopD idl_pure]; [apply mspecE_unr_ops|].

  eapply mspecE_bind_ops with
    (Q1 := fun r1 s mo tr => K s mo tr /\ (if id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match w with Some _ => false | None => true end
                                           then match r1 with Some _ => true | None => false end else true) = true).
  { destruct (id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match w with Some _ => false | None => true end).
    - eapply mspecE_conseq; [apply malloc_ops_E; exact HW | intros s mo tr H; exact H |].
      intros [p|] s mo tr [H N]; [split; [exact H | reflexivity] | exfalso; exact (N eq_refl)].
    - apply mspecE_ret_ops. intros s mo tr H. split; [exact H | reflexivity]. }
  intros r1. cbv beta. apply mspecE_pure. intros OKW. rewrite OKW.
  destruct (id_inflate za (ids_inp x) (ids_is x) (ids_ao x) true) as [[[is' consumed] bs] rc] eqn:EI.

  match goal with |- mspecE _ _ _ (bind ops (if ?c then _ else _) _) _ => set (wants2 := c) end.
  eapply mspecE_bind_ops with
    (Q1 := fun r2 s mo tr => K s mo tr /\ (if wants2 then match r2 with Some _ => true | None => false end else true) = true).
  { destruct wants2.
    - eapply mspecE_conseq; [apply malloc_ops_E; exact HW | intros s mo tr H; exact H |].
      intros [p|] s mo tr [H N]; [split; [exact H | reflexivity] | exfalso; exact (N eq_refl)].
    - apply mspecE_ret_ops. intros s mo tr H. split; [exact H | reflexivity]. }
  intros r2. cbv beta. apply mspecE_pure. intros OKS. rewrite OKS.

  destruct (idl_step za dict dictId true true x) as [x'|[x'|x'|rc' x'|]].
  - apply IH.
  - apply mspecE_ret_ops. intros s mo tr H. split; [exact H | reflexivity].
  - apply mspecE_ret_ops. intros s mo tr H. split; [exact H | exact I].
  - apply mspecE_ret_ops. intros s mo tr H. split; [exact H | reflexivity].
  - apply mspecE_unr_ops.
Qed.
End Stable.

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

Lemma test_dict_deflateD_E : forall so tr0 d8, zlength d8 <= ZD_MAX ->
  mspecE sel X (SoA ps_so Km so tr0) (test_dict_deflateD ops za d8)
         (fun t s mo tr => exists msg, SoA ps_so Km so (tr0 ++ evw 2 msg) s mo tr
                              /\ tdd_pure za d8 = TDdone msg (tdd_comprc t) (tdd_cl t) (tdd_dictId t)).
Proof.
  intros so tr0 d8 Hlen. pose proof (SoA_fstable Km so tr0 HKm) as HK. unfold test_dict_deflateD, tdd_pure.
  eapply mspecE_bind_ops; [apply (deflate_init2D_E _ HK)|]. intros b.
  destruct (dd_setdict za (dd_init za (pbyte d8)) (dictD d8)) as [ds1 rc1].
  destruct (negb (rc1 =? Z_OK)); [apply mspecE_unr_ops|].
  destruct (negb ((0 <=? dd_bound za ds1 (zlength d8)) && (dd_bound za ds1 (zlength d8) <=? ZDB_MAX))) eqn:EB; [apply mspecE_unr_ops|].
  apply negb_false_iff in EB. apply andb_true_iff in EB. destruct EB as [EB0 EB1]. apply Z.leb_le in EB0. apply Z.leb_le in EB1. unfold ZDB_MAX in EB1.
  eapply mspecE_bind_ops; [apply (must_malloc_E _ HK); lia|]. intros cp.
  destruct (dd_deflate za d8 ds1 (100 + 2 * dd_bound za ds1 (zlength d8)) Z_FINISH) as [[[ds2 consumed] bs] rc].
  match goal with |- mspecE _ _ _ (if ?c then _ else _) _ => destruct c end; [apply mspecE_unr_ops|].
  destruct (rc =? Z_STREAM_END).
  - eapply mspecE_bind_ops; [apply (deflate_endD_E _ HK)|]. intro.
    eapply mspecE_bind_ops with (Q1 := fun _ => SoA ps_so Km so (tr0 ++ evw 2 (dend_msg (dd_end za ds2)))).
    { unfold dend_msg. destruct (dd_end za ds2 =? Z_OK).
      - apply mspecE_ret_ops. intros s mo tr H. cbn [evw map]. rewrite app_nil_r. exact H.
      - apply err_E. apply msg_err_short. vm_compute. reflexivity. }
    intro. apply mspecE_ret_ops. intros s mo tr H. eexists. split; [exact H | reflexivity].
  - eapply mspecE_bind_ops; [apply fw_E; vm_compute; reflexivity|]. intro.
    apply mspecE_ret_ops. intros s mo tr H. eexists. split; [exact H | reflexivity].
Qed.

Lemma test_dict_inflateD_E : forall so tr0 d8 t, zlength d8 <= ZD_MAX ->
  mspecE sel X (SoA ps_so Km so tr0) (test_dict_inflateD ops za d8 t)
         (fun _ => SoA ps_so Km so (tr0 ++ evw 2 (tdi_stderr za d8 (tdd_comprc t) (tdd_dictId t)))).
Proof.
  intros so tr0 d8 t Hlen. destruct (zsizesE 0) as (_ & _ & _ & _ & _ & HI & _).
  pose proof (SoA_fstable Km so tr0 HKm) as HK. unfold test_dict_inflateD, tdi_stderr.
  pose proof (Zle_0_nat (length d8)) as LN. change (Z.of_nat (length d8)) with (zlength d8) in LN. unfold ZD_MAX in Hlen.
  eapply mspecE_bind_ops; [apply (must_malloc_E _ HK); exact HI|]. intros sp.
  eapply mspecE_bind_ops; [apply (must_malloc_E _ HK); lia|]. intros up.
  eapply mspecE_bind_ops; [apply (iloopD_E _ HK)|]. intros r. apply mspecE_pure. intros REL.
  destruct (idl_pure za ZDI_FUEL (dictD d8) (tdd_dictId t) (mkIDS (id_init za) (norm8 (tdd_comprc t)) (zlength d8) [])) as [x'|x'|rc' x'|];
    destruct r as [x w|w|rc w]; cbn [idl_rel] in REL; try contradiction.
  - subst x'. destruct (id_end za (ids_is x) =? Z_OK); [| apply mspecE_unr_ops].
    eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro. eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro.
    destruct (zlist_eqb (norm8 (uncomprD za (zlength d8) x)) d8).
    + eapply mspecE_conseq; [apply (free_ops_E _ HK) | intros s mo tr H; exact H |]. intros a' s mo tr H. cbn [evw map]. rewrite app_nil_r. exact H.
    + apply fw_E. vm_compute. reflexivity.
  - apply fw_E. vm_compute. reflexivity.
  - subst rc'. apply err_E. apply msg_err_short. vm_compute. reflexivity.
Qed.

Lemma fuzz_oneD_E : forall so tr0 d,
  mspecE sel X (SoA ps_so Km so tr0) (fuzz_oneD ops za d)
         (fun rc s mo tr => SoA ps_so Km so (tr0 ++ evw 2 (harness_stderrD za d)) s mo tr /\ rc = 0).
Proof.
  intros so tr0 d. unfold fuzz_oneD, harness_stderrD.
  destruct ((zlength d <? 1) || (ZD_MAX <? zlength d)) eqn:ER.
  { apply mspecE_ret_ops. intros s mo tr H. cbn [evw map]. rewrite app_nil_r. auto. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  assert (Hlen : zlength (norm8 d) <= ZD_MAX) by (rewrite norm8_length; exact E2).
  eapply mspecE_bind_ops; [apply (test_dict_deflateD_E so tr0 (norm8 d) Hlen)|]. intros t.
  apply mspecE_exI. intros msg. apply mspecE_pure. intros ET. rewrite ET.
  eapply mspecE_bind_ops; [apply (test_dict_inflateD_E so (tr0 ++ evw 2 msg) (norm8 d) t Hlen)|]. intro.
  pose proof (SoA_fstable Km so (tr0 ++ evw 2 msg ++ evw 2 (tdi_stderr za (norm8 d) (tdd_comprc t) (tdd_dictId t))) HKm) as HK'.
  eapply mspecE_bind_ops.
  { eapply mspecE_conseq; [apply (free_ops_E _ HK') | intros s mo tr H; rewrite <- app_assoc in H; exact H | intros a' s mo tr H; exact H]. }
  intro. apply mspecE_ret_ops. intros s mo tr H. rewrite evw_app. split; [exact H | reflexivity].
Qed.
End Out.

Definition so_after (j : nat) : stdout_st :=
  match j with O => stdout_init | S j' => mkStdout true (zeros_out j') false false end.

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

Lemma run_callsD_E : forall Km d n j tr0, Km_ok Km -> (j + n <= 500)%nat ->
  mspecE sel X (SoA ps_so Km (so_after j) (tr0 ++ ev_after (harness_stderrD za d) j)) (run_callsD ops za d n 0)
    (fun rc => fun s mo tr => SoA ps_so Km (so_after (j + n)) (tr0 ++ ev_after (harness_stderrD za d) (j + n)) s mo tr /\ rc = 0).
Proof.
  intros Km d n. induction n as [|n IH]; intros j tr0 HKm Hj; cbn [run_callsD].
  - apply mspecE_ret_ops. intros s mo tr H. rewrite Nat.add_0_r. auto.
  - eapply mspecE_bind_ops; [apply (fuzz_oneD_E Km HKm)|].
    intros rc'. apply mspecE_pure. intros ->. red_ops. rewrite Zdecimal_0. cbn [pieces_emit_of].
    eapply mspecE_seq with (R := SoA ps_so Km (so_after (S j)) (tr0 ++ ev_after (harness_stderrD za d) (S j))).
    + destruct j as [|j].
      * eapply mspecE_conseq; [apply (stdout_emit_first ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (tr0 ++ evw 2 (harness_stderrD za d)))| |].
        { intros s mo tr H. cbn [so_after ev_after] in H. rewrite app_nil_r in H. exact H. }
        intros a s mo tr H. cbn [so_after ev_after repeat evws zeros_out]. rewrite app_nil_r. rewrite <- app_assoc in H. exact H.
      * eapply mspecE_conseq; [apply (stdout_emit_next ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (zeros_out j) (tr0 ++ ev_after (harness_stderrD za d) (S (S j))))| |].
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

Theorem target_run_E : forall Km cfg payload tr0, Km_ok Km -> zlength payload < 2^61 ->
  mspecE sel X (SoA ps_so Km stdout_init tr0) (Prog.run cfg payload)
    (fun rc s mo tr => SoA ps_so Km (so_after (Z.to_nat (Z.land cfg 3 + 1)))
                           (tr0 ++ ev_after (harness_stderrD the_zapiD payload) (Z.to_nat (Z.land cfg 3 + 1))) s mo tr /\ rc = 0).
Proof.
  intros Km cfg payload tr0 HKm Hd. unfold Prog.run, Target.target_run, ZTargetD.target_runD.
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
    cbn -[run_callsD ev_after so_after].
    eapply mspecE_bind.
    + eapply mspecE_conseq; [apply (run_callsD_E sel X the_zapiD Km payload (S n) 0 tr0 HKm); lia| |].
      * intros s mo tr H. cbn [so_after ev_after]. rewrite app_nil_r. exact H.
      * intros rc s mo tr H. exact H.
    + intros rc. apply mspecE_pure. intros ->. cbn [Nat.add].
      eapply mspecE_bind with (Q1 := fun _ => SoA ps_so Km (so_after (S n)) (tr0 ++ ev_after (harness_stderrD the_zapiD payload) (S n))).
      * apply (free_ops_E sel X). apply SoA_fstable. exact HKm.
      * intros u. apply mspecE_ret. intros s mo tr H. auto.
Qed.

End PhaseE.
