(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: made from lib/ubsan_halts_any_exit/Spec/ProgDetTarget.v of this fuzz target, with its module paths changed; 1 of its 288 lines of code is new or changed and 1 line of the source is left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog Canon.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Malloc.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZHarness ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target TargetSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio.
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
Variable za : zapiC.
Hypothesis ZOK : zapiC_ok za.

Let ops : target_ops (Monad.M PState) bptr := Target.ops raw_malloc raw_free ps_so set_so_ps.
Let errp : list (list Z) -> Monad.M PState unit := Target.err_pieces.
Let cbx : forall A : Type, Monad.M PState A := Target.cb_exit ps_so set_so_ps.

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

Lemma zsizesE : zc_dstate za < 2^62 /\ zc_dwin za < 2^62 /\ zc_dprev za < 2^62 /\ zc_dhead za < 2^62 /\ zc_dpend za < 2^62
                /\ zc_isize za < 2^62 /\ zc_wsize za < 2^62.
Proof.
  pose proof (zo_sizesC za ZOK) as H.
  repeat (match type of H with Forall _ (_ :: _) => let a := fresh "Ha" in let b := fresh "Hb" in inversion H as [|? ? a b]; subst; clear H; rename b into H end).
  repeat split; lia.
Qed.

Lemma deflate_init_E : mspecE sel X K (deflate_initC ops za) (fun r s mo tr => K s mo tr /\ r <> None).
Proof.
  destruct zsizesE as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initC.
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H1|]. intros s0. apply mspecE_pure. intros N0. destruct s0 as [sp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H2|]. intros w0. apply mspecE_pure. intros Nw. destruct w0 as [wp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H3|]. intros p0. apply mspecE_pure. intros Np. destruct p0 as [pp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H4|]. intros h0. apply mspecE_pure. intros Nh. destruct h0 as [hp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact H5|]. intros b0. apply mspecE_pure. intros Nb. destruct b0 as [bp|]; [|contradiction].
  apply mspecE_ret_ops. intros s mo tr H. split; [exact H| discriminate].
Qed.

Lemma deflate_end_E : forall b, mspecE sel X K (deflate_endC ops b) (fun _ => K).
Proof.
  intros [[[[sp wp] pp] hp] bp]. unfold deflate_endC.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro.
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro. apply free_ops_E.
Qed.

Lemma compress2_E : forall N src level, 0 <= N <= ZBC_MAX -> zlength src <= ZBC_MAX -> Forall (fun b => 0 <= b < 256) src -> 0 <= level <= 9 ->
  mspecE sel X K (compress2M ops za N src level)
         (fun r s mo tr => K s mo tr /\ c2_pure za N src level = Some r).
Proof.
  intros N src level HN Hs Hb Hl. unfold compress2M.
  eapply mspecE_bind_ops; [apply deflate_init_E|]. intros r. apply mspecE_pure. intros Nr. destruct r as [b|]; [|contradiction].
  pose proof (zo_c2C za ZOK N src level HN Hs Hb Hl) as NS.
  destruct (c2_pure za N src level) as [[[out tout] rc]|]; [| exfalso; exact (NS eq_refl)].
  eapply mspecE_bind_ops; [apply deflate_end_E|]. intro. apply mspecE_ret_ops. intros s mo tr H. split; [exact H|]. reflexivity.
Qed.

Lemma u2_loop_E : forall n x w,
  mspecE sel X K (u2_loopM ops za n x w) (fun r s mo tr => K s mo tr /\ u2_after za n x = Some (fst r)).
Proof.
  destruct zsizesE as (_ & _ & _ & _ & _ & _ & HW).
  induction n as [|f IH]; intros x w; [cbn [u2_loopM]; red_ops; apply mspecE_munr|].
  rewrite u2_after_S. cbn [u2_loopM].
  assert (GRANTED : forall w0, mspecE sel X K
             match u2_stepP za true x with
             | inl x' => u2_loopM ops za f x' w0
             | inr (Some (x', err)) => ret ops (x', err, w0)
             | inr None => unreachable ops
             end (fun r s mo tr => K s mo tr /\ match u2_stepP za true x with inl x' => u2_after za f x' | inr r => r end = Some (fst r))).
  { intros w0. destruct (u2_stepP za true x) as [x'|[[x' err]|]].
    - apply IH.
    - apply mspecE_ret_ops. intros s mo tr H. split; [exact H| reflexivity].
    - red_ops. apply mspecE_munr. }
  destruct (u2_wants za x && match w with Some _ => false | None => true end).
  - eapply mspecE_bind_ops; [apply malloc_ops_E; exact HW|]. intros r. apply mspecE_pure. intros Nr. destruct r as [p|]; [|contradiction].
    exact (GRANTED (Some p)).
  - apply (mspecE_bind_ops _ _ _ (fun _ => K)); [apply mspecE_ret_ops; auto|]. intros r. cbv beta. exact (GRANTED w).
Qed.

Lemma uncompress2_E : forall dlen src, 0 < dlen <= ZBC_MAX -> zlength src <= ZBC_MAX -> Forall (fun b => 0 <= b < 256) src ->
  mspecE sel X K (uncompress2M ops za dlen src)
         (fun r s mo tr => K s mo tr /\ u2_pure za dlen src = Some r).
Proof.
  intros dlen src Hd Hs Hb. destruct zsizesE as (_ & _ & _ & _ & _ & HI & _). unfold uncompress2M.
  eapply mspecE_bind_ops; [apply malloc_ops_E; exact HI|]. intros r. apply mspecE_pure. intros Nr. destruct r as [sp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply u2_loop_E|]. intros [[x err] w]. apply mspecE_pure. cbn [fst snd]. intros EA.
  unfold u2_pure. rewrite u2_loop_after, EA. destruct (u2_result za dlen x err) as [[out tout] rc] eqn:ER.   (* t1: 1.4 u2_result takes dlen *)
  eapply mspecE_bind_ops; [apply free_ops_E|]. intro. eapply mspecE_bind_ops; [apply free_ops_E|]. intro.
  apply mspecE_ret_ops. intros s mo tr H. split; [exact H|]. reflexivity.
Qed.
End Stable.

Section Out.
Variable Km : Model -> Prop.
Hypothesis HKm : Km_ok Km.

Lemma ck_pieces_short61 : forall k, Forall (fun p => zlength p < 2^61) (ck_pieces k).
Proof. intros [|]; unfold ck_pieces, pieces_check; repeat constructor; vm_compute; reflexivity. Qed.

Lemma ck_msg_concat : forall k, concat (ck_pieces k) = ck_msg k.
Proof. intros k. reflexivity. Qed.

Lemma check_fail_E {A} : forall so tr0 k (Q : A -> assnE PState), zlength (so_buf so) < 2^62 ->
  (forall mo, Km mo -> X (tr0 ++ evw 2 (ck_msg k) ++ evw 1 (so_buf so) ++ [ExitEv (exit_code 77) (m_fs mo)])) ->
  mspecE sel X (SoA ps_so Km so tr0) (check_failM ops errp cbx k) Q.
Proof.
  (* a failed check is an unreachable leaf of the issued build's model ([ZTargetC.check_failM]): the exact-trace
     claim holds there vacuously, and [prog_det_gen] rules the leaf out by [leaves_unreachable_m] *)
  intros so tr0 k Q _ _. unfold check_failM. cbv zeta. red_ops. apply mspecE_munr.
Qed.

Lemma Forall_skipn_Z : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof. intros P n l H. revert n. induction H as [|a l Ha Hl IH]; intros [|n]; cbn; [constructor|constructor|constructor; assumption|apply IH]. Qed.

Lemma fuzz_one_E : forall so tr0 d, zlength d < 2^61 -> zlength (so_buf so) < 2^62 ->
  (forall k, harness_outC za d <> HC_exit k) ->
  (forall k mo, harness_outC za d = HC_exit k -> Km mo -> X (tr0 ++ evw 2 (ck_msg k) ++ evw 1 (so_buf so) ++ [ExitEv (exit_code 77) (m_fs mo)])) ->
  mspecE sel X (SoA ps_so Km so tr0) (fuzz_oneC ops errp cbx za d)
         (fun r s mo tr => SoA ps_so Km so tr0 s mo tr /\ r = 0 /\ harness_outC za d = HC_ret).
Proof.
  intros so tr0 d Hd Hso HN HX. pose proof (SoA_fstable Km so tr0 HKm) as HK.
  (* On the oss-fuzz #16582 model fuzz_oneC returns 0 on the two Z_MEM_ERROR branches without the
     round-trip checks, while harness_outC still inspects them; so harness_outC = HC_ret comes from the premise HN
     (no HC_exit) and zo_c2C / zo_u2C (no HC_stuck), as TargetSafeR.fuzz_one_R needs NoCk; the program part is
     then free of the harness value. *)
  assert (HR : harness_outC za d = HC_ret).
  { unfold harness_outC in HN |- *. cbv beta zeta in HN |- *.
    destruct ((zlength d <? ZC_MIN) || (ZC_MAX <? zlength d)) eqn:ER; [reflexivity|].
    apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2. unfold ZC_MIN, ZC_MAX in E1, E2.
    set (d8 := norm8 d) in *. set (data := zdrop 3 d8) in *. set (n := zlength d - 3) in *. set (cl := zc_bound za n) in *.
    assert (Hn : 1 <= n <= ZC_MAX) by (unfold ZC_MAX; lia).
    pose proof (zo_boundC za ZOK n Hn) as HB. fold cl in HB.
    assert (Hdata : zlength data = n) by (subst data d8 n; rewrite zlength_zdrop; [rewrite norm8_length; reflexivity | rewrite norm8_length; lia]).
    assert (Hbytes : Forall (fun b => 0 <= b < 256) data) by (subst data; unfold zdrop; apply Forall_skipn_Z; apply norm8_bytes).
    unfold ZBC_MAX in *. unfold ZC_MAX in *.
    unfold check_level_pure in HN |- *.
    pose proof (zo_c2C za ZOK cl data (sel_level d8) ltac:(unfold ZBC_MAX, ZC_MAX; lia) ltac:(unfold ZBC_MAX, ZC_MAX; lia) Hbytes (sel_level_range d8)) as NC.
    destruct (c2_pure za cl data (sel_level d8)) as [[[cout clen] crc]|] eqn:EC; [| exfalso; exact (NC eq_refl)].
    cbv beta iota in HN |- *.
    destruct (c2_pure_post za cl data (sel_level d8) cout clen crc EC) as [Hcl1 Hcl2].
    pose proof (zo_u2C za ZOK n (norm8 cout) ltac:(unfold ZBC_MAX, ZC_MAX; lia) ltac:(rewrite norm8_length; unfold ZBC_MAX, ZC_MAX; lia) (norm8_bytes cout)) as NU.
    destruct (u2_pure za n (norm8 cout)) as [[[uout ulen] urc]|] eqn:EU; [| exfalso; exact (NU eq_refl)].
    cbv beta iota in HN |- *.
    destruct (negb (n =? ulen)); [exfalso; exact (HN CK1 eq_refl)|].
    destruct (negb (zlist_eqb data (norm8 (bufC uout n)))); [exfalso; exact (HN CK2 eq_refl)|].
    cbv beta iota. unfold check_decompress_pure.
    destruct (zhdr_bytes_ok (sel_cm d8) (sel_flags d8)) as [HB2 HL2].
    assert (HL3 : zlength (zhdr_bytes (sel_cm d8) (sel_flags d8) ++ data) <= ZBC_MAX)
      by (unfold zlength in *; rewrite length_app; unfold zlength in HL2; unfold ZBC_MAX, ZC_MAX; lia).
    pose proof (zo_u2C za ZOK cl (zhdr_bytes (sel_cm d8) (sel_flags d8) ++ data) ltac:(unfold ZBC_MAX, ZC_MAX; lia) HL3
                  ltac:(apply Forall_app; split; [exact HB2| exact Hbytes])) as NU2.
    destruct (u2_pure za cl (zhdr_bytes (sel_cm d8) (sel_flags d8) ++ data)); [reflexivity| exfalso; exact (NU2 eq_refl)]. }
  eapply mspecE_post with (Q := fun r s mo tr => SoA ps_so Km so tr0 s mo tr /\ r = 0);
    [| intros r s mo tr [H1 H2]; exact (conj H1 (conj H2 HR))].
  unfold fuzz_oneC.
  destruct ((zlength d <? ZC_MIN) || (ZC_MAX <? zlength d)) eqn:ER.
  { apply mspecE_ret_ops. intros s mo tr H. auto. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2. unfold ZC_MIN, ZC_MAX in E1, E2.
  set (d8 := norm8 d) in *. set (data := zdrop 3 d8) in *. set (n := zlength d - 3) in *. set (cl := zc_bound za n) in *.
  assert (Hn : 1 <= n <= ZC_MAX) by (unfold ZC_MAX; lia).
  pose proof (zo_boundC za ZOK n Hn) as HB. fold cl in HB.
  assert (Hdata : zlength data = n) by (subst data d8 n; rewrite zlength_zdrop; [rewrite norm8_length; reflexivity | rewrite norm8_length; lia]).
  assert (Hbytes : Forall (fun b => 0 <= b < 256) data) by (subst data; unfold zdrop; apply Forall_skipn_Z; apply norm8_bytes).
  unfold ZBC_MAX in *. unfold ZC_MAX in *.
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); lia|]. intros c0. apply mspecE_pure. intros Nc. destruct c0 as [cp|]; [|contradiction].
  eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); lia|]. intros u0. apply mspecE_pure. intros Nu. destruct u0 as [up|]; [|contradiction].
  eapply mspecE_bind_ops; [apply (compress2_E _ HK cl data (sel_level d8)); [unfold ZBC_MAX, ZC_MAX; lia | unfold ZBC_MAX, ZC_MAX; lia | exact Hbytes | apply sel_level_range]|].
  intros [[cout clen] crc]. apply mspecE_pure. cbn [fst snd]. intros EC.
  destruct (c2_pure_post za cl data (sel_level d8) cout clen crc EC) as [Hcl1 Hcl2].
  (* oss-fuzz #16582: on Z_MEM_ERROR from compress2 or uncompress the harness goes straight to check_decompress; the
     same tail ends the path where both checks pass. *)
  lazymatch goal with |- context [if (crc =? _) then ?TL else _] =>
    assert (TAIL : mspecE sel X (SoA ps_so Km so tr0) TL (fun r s mo tr => SoA ps_so Km so tr0 s mo tr /\ r = 0)) end.
  { eapply mspecE_bind_ops with (Q1 := fun _ => SoA ps_so Km so tr0).
    { unfold check_decompressM.
      destruct (zhdr_bytes_ok (sel_cm d8) (sel_flags d8)) as [HB2 HL2].
      eapply mspecE_bind_ops; [apply (malloc_ops_E _ HK); lia|]. intros k0. apply mspecE_pure. intros Nk. destruct k0 as [kp|]; [|contradiction].
      eapply mspecE_bind_ops.
      { apply (uncompress2_E _ HK cl (zhdr_bytes (sel_cm d8) (sel_flags d8) ++ data)); [unfold ZBC_MAX, ZC_MAX; lia | | apply Forall_app; split; [exact HB2| exact Hbytes]].
        unfold zlength in *. rewrite length_app. unfold zlength in HL2. unfold ZBC_MAX, ZC_MAX. lia. }
      intros r2. apply mspecE_pure. intros _. apply (free_ops_E _ HK). }
    intro. eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro. eapply mspecE_bind_ops; [apply (free_ops_E _ HK)|]. intro.
    apply mspecE_ret_ops. intros s mo tr H. auto. }
  destruct (crc =? Z_MEM_ERROR); [exact TAIL|].
  eapply mspecE_bind_ops; [apply (uncompress2_E _ HK n (norm8 cout)); [unfold ZBC_MAX, ZC_MAX; lia | rewrite norm8_length; unfold ZBC_MAX, ZC_MAX; lia | apply norm8_bytes]|].
  intros [[uout ulen] urc]. apply mspecE_pure. cbn [fst snd]. intros EU.
  destruct (urc =? Z_MEM_ERROR); [exact TAIL|].
  (* a failed check is an unreachable leaf of the issued build's model (check_fail_E's proof) *)
  destruct (negb (n =? ulen)); [unfold check_failM; cbv zeta; red_ops; apply mspecE_munr|].
  destruct (negb (zlist_eqb data (norm8 (bufC uout n)))); [unfold check_failM; cbv zeta; red_ops; apply mspecE_munr|].
  exact TAIL.
Qed.

End Out.

Definition so_after (j : nat) : stdout_st :=
  match j with O => stdout_init | S j' => mkStdout true (zeros_out j') false false end.
Definition ev_after0 (j : nat) : list event :=
  match j with O => [] | S _ => evw 1 [48; 10] end.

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

Lemma so_buf_so_after : forall j, (j <= 500)%nat -> zlength (so_buf (so_after j)) < 2^62 /\ (j = O -> so_buf (so_after j) = []).
Proof.
  intros [|j] Hj; cbn [so_after so_buf stdout_init]; [split; [unfold zlength; cbn; lia | reflexivity]|].
  rewrite zlength_zeros_out. split; [lia | intros H; discriminate H].
Qed.

Lemma run_calls_E : forall Km d n j tr0, Km_ok Km -> zlength d < 2^61 -> (j + n <= 500)%nat ->
  ((0 < j)%nat -> harness_outC za d = HC_ret) ->
  (forall k, harness_outC za d <> HC_exit k) ->
  (forall k mo, harness_outC za d = HC_exit k -> Km mo -> X (tr0 ++ evw 2 (ck_msg k) ++ [ExitEv (exit_code 77) (m_fs mo)])) ->
  mspecE sel X (SoA ps_so Km (so_after j) (tr0 ++ ev_after0 j)) (run_callsC ops errp cbx za d n 0)
    (fun rc => fun s mo tr => SoA ps_so Km (so_after (j + n)) (tr0 ++ ev_after0 (j + n)) s mo tr /\ rc = 0 /\ ((0 < n)%nat -> harness_outC za d = HC_ret)).
Proof.
  intros Km d n. induction n as [|n IH]; intros j tr0 HKm Hd Hj Hprev HN HX; cbn [run_callsC].
  - apply mspecE_ret_ops. intros s mo tr H. rewrite Nat.add_0_r. split; [exact H|]. split; [reflexivity| intros C; lia].
  - destruct (so_buf_so_after j ltac:(lia)) as [Hso Hnil].
    eapply mspecE_bind_ops.
    { apply (fuzz_one_E Km HKm); [exact Hd | exact Hso | exact HN |].
      intros k mo Hk Hmo. destruct j as [|j'].
      - rewrite (Hnil eq_refl). cbn [ev_after0 evw map]. rewrite app_nil_r. exact (HX k mo Hk Hmo).
      - exfalso. rewrite (Hprev ltac:(lia)) in Hk. discriminate Hk. }
    intros rc'. apply mspecE_pure. intros [-> HR]. red_ops. rewrite Zdecimal_0. cbn [pieces_emit_of].
    eapply mspecE_seq with (R := SoA ps_so Km (so_after (S j)) (tr0 ++ ev_after0 (S j))).
    + destruct j as [|j'].
      * eapply mspecE_conseq; [apply (stdout_emit_first ps_so set_so_ps sel X (fun _ _ => eq_refl) Km tr0)| |].
        { intros s mo tr H. cbn [so_after ev_after0] in H. rewrite app_nil_r in H. exact H. }
        intros a s mo tr H. cbn [so_after ev_after0 zeros_out concat repeat app]. exact H.
      * eapply mspecE_conseq; [apply (stdout_emit_next ps_so set_so_ps sel X (fun _ _ => eq_refl) Km (zeros_out j') (tr0 ++ ev_after0 (S j')))| |].
        { rewrite zlength_zeros_out. unfold STDOUT_BUFSIZ. lia. }
        { intros s mo tr H. exact H. }
        intros a s mo tr H. cbv beta in H. rewrite zeros_out_app in H. exact H.
    + intros _. eapply mspecE_conseq; [apply (IH (S j) tr0 HKm Hd ltac:(lia) (fun _ => HR) HN HX)| |].
      * intros s mo tr H. exact H.
      * intros rc s mo tr (H & -> & _). replace (j + S n)%nat with (S j + n)%nat by lia. split; [exact H|]. split; [reflexivity| intros _; exact HR].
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
  (forall k, harness_outC the_zapiC payload <> HC_exit k) ->
  (forall k mo, harness_outC the_zapiC payload = HC_exit k -> Km mo -> X (tr0 ++ evw 2 (ck_msg k) ++ [ExitEv (exit_code 77) (m_fs mo)])) ->
  mspecE sel X (SoA ps_so Km stdout_init tr0) (Prog.run cfg payload)
    (fun rc s mo tr => SoA ps_so Km (so_after (Z.to_nat (Z.land cfg 3 + 1))) (tr0 ++ ev_after0 (Z.to_nat (Z.land cfg 3 + 1))) s mo tr
                       /\ rc = 0 /\ harness_outC the_zapiC payload = HC_ret).
Proof.
  intros Km cfg payload tr0 HKm Hd HN HX. unfold Prog.run, Target.target_run, ZTargetC.target_runC.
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
    cbn -[run_callsC ev_after0 so_after].
    eapply mspecE_bind.
    + eapply mspecE_conseq; [apply (run_calls_E sel X the_zapiC the_zapiC_ok Km payload (S n) O tr0 HKm Hd); [cbn; lia | intros C; exfalso; lia | exact HN | exact HX]| |].
      * intros s mo tr H. cbn [so_after ev_after0]. rewrite app_nil_r. exact H.
      * intros rc s mo tr H. exact H.
    + intros rc. apply mspecE_pure. intros [-> HR]. cbn [Nat.add].
      eapply mspecE_bind with (Q1 := fun _ => SoA ps_so Km (so_after (S n)) (tr0 ++ ev_after0 (S n))).
      * apply (free_ops_E sel X). apply SoA_fstable. exact HKm.
      * intros u. apply mspecE_ret. intros s mo tr H. split; [exact H|]. split; [reflexivity| exact (HR ltac:(lia))].
Qed.

Lemma evws_call_chunks_S : forall j, evws (call_chunks [] (S j)) = ev_after0 (S j) ++ evw 1 (zeros_out j).
Proof.
  intros j. rewrite evws_call_chunks_nil. rewrite zeros_out_S, evw_app. reflexivity.
Qed.

End PhaseE.
