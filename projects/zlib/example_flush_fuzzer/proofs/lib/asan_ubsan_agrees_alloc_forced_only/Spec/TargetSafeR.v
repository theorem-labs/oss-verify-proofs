(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe MSafeR Stdio ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target TargetSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** Allocations below this size cannot overflow the allocator's size arithmetic. *)
Definition NMAX : Z := 2 ^ 62.

Section LeakR.
Context {St ptr : Type}.
Variable own : list ptr -> assn St.
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.

Lemma lown_frameR {A} (m : Monad.M St A) :
  (forall X, mspecR (own X) m (fun _ => own X)) -> forall X, mspecR (lown own X) m (fun _ => lown own X).
Proof.
  intros H X. unfold lown. apply mspecR_exI. intros Y. eapply mspecR_post; [apply H|].
  intros a s mo Ho. exists Y. exact Ho.
Qed.

Lemma lown_mallocR (raw_malloc : Z -> Monad.M St (option ptr)) :
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  forall X n, 0 <= n -> mspecR (lown own X) (raw_malloc n)
     (fun r s mo => match r with Some p => lown own (p :: X) s mo | None => NMAX <= n /\ lown own X s mo end).
Proof.
  intros H X n Hn. unfold lown. apply mspecR_exI. intros Y. eapply mspecR_post; [apply (H (Y ++ X) n Hn)|].
  intros [p|] s mo Ho.
  - exists Y. eapply Hperm; [|exact Ho]. apply Permutation_middle.
  - destruct Ho as [Hge Ho]. split; [exact Hge|]. exists Y. exact Ho.
Qed.

Lemma lown_freeR (raw_free : ptr -> Monad.M St unit) :
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  forall X p, mspecR (lown own (p :: X)) (raw_free p) (fun _ => lown own X).
Proof.
  intros H X p. unfold lown. apply mspecR_exI. intros Y.
  eapply mspecR_conseq; [apply (H (Y ++ X) p)| |].
  - intros s mo Ho. eapply Hperm; [|exact Ho]. apply Permutation_sym, Permutation_middle.
  - intros a s mo Ho. exists Y. exact Ho.
Qed.
End LeakR.

(** The stderr lines CHECK_ERR prints are short (large's Spec/ProgDetTarget, the same three lemmas). *)
Lemma zlen_appF {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma dec_digits_n_len' : forall fuel n acc, zlength (dec_digits_n fuel n acc) <= Z.of_nat fuel + zlength acc.
Proof.
  induction fuel as [|f IH]; intros n acc; cbn [dec_digits_n]; [lia|].
  destruct (n <? 10); [unfold zlength; cbn [length]; lia|].
  etransitivity; [apply IH|]. unfold zlength. cbn [length]. lia.
Qed.

Lemma Zdecimal_short : forall n, zlength (Zdecimal n) <= 64.
Proof. intros n. unfold Zdecimal. pose proof (dec_digits_n_len' 64 n []) as L. unfold zlength in *. cbn [length] in *. lia. Qed.

Lemma msg_err_short : forall what rc, zlength what < 2^32 -> zlength (msg_err what rc) < 2^61.
Proof.
  intros what rc Hw. unfold msg_err. rewrite !zlen_appF. unfold Zsdecimal.
  assert (zlength (if rc <? 0 then 45 :: Zdecimal (- rc) else Zdecimal rc) <= 65).
  { destruct (rc <? 0); [pose proof (Zdecimal_short (- rc)); unfold zlength in *; cbn [length]; lia| pose proof (Zdecimal_short rc); lia]. }
  change (zlength (str " error: "%string)) with 8. change (zlength [10]) with 1. lia.
Qed.

(** The names CHECK_ERR prints, and the constant line, are short. *)
Ltac wshort := vm_compute; reflexivity.

Section TargetSafeRF.
Context {St ptr : Type}.
Variable za : zapiF.
Hypothesis ZOK : zapiF_ok za.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.

Variable own : list ptr -> assn St.

Hypothesis HdmR : forall X n, 0 <= n ->
  mspecR (own X) (raw_malloc n)
         (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end).
Hypothesis Hdf : forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
(* flush's three: a block may be dropped (a CHECK_ERR return skips frees), and the harness prints on stderr *)
Hypothesis Hleak : forall p X s mo, own (p :: X) s mo -> own X s mo.
Hypothesis HerrR : forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X).
Hypothesis HfwR : forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X).

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.

Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].
Ltac simp := cbv beta iota.
Ltac dif := match goal with |- mspecR _ (if ?b then _ else _) _ => destruct b end; simp.

Lemma mspecR_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecR P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecR_ret. exact H. Qed.

Lemma mspecR_bind_ops {A B} (m : Monad.M St A) (f : A -> Monad.M St B) P Q1 Q :
  mspecR P m Q1 -> (forall a, mspecR (Q1 a) (f a) Q) -> mspecR P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecR_bind; eauto. Qed.

(** On these runs an allocation below [NMAX] always succeeds. *)
Lemma malloc_opsR : forall X n, 0 <= n < NMAX ->
  mspecR (own X) (lib_malloc ops n) (fun r s mo => match r with Some _ => own (optl r ++ X) s mo | None => False end).
Proof.
  intros X n Hn. red_ops. eapply mspecR_post; [apply (HdmR X n (proj1 Hn))|].
  intros [p|] s mo H; cbn [optl app]; [exact H | destruct H as [H _]; lia].
Qed.

Lemma free_opsR : forall X p, mspecR (own (optl p ++ X)) (lib_free ops p) (fun _ => own X).
Proof. intros X [p|]; red_ops; cbn [optl app]; [apply Hdf| apply mspecR_ret; auto]. Qed.

(** Dropping blocks: a CHECK_ERR return leaves them allocated. *)
Lemma own_leak_list : forall L X s mo, own (L ++ X) s mo -> own X s mo.
Proof. induction L as [|p L IH]; intros X s mo H; [exact H|]. apply IH. eapply Hleak. exact H. Qed.

Lemma leak_pre {A} (m : Monad.M St A) (L X : list ptr) (Q : A -> assn St) :
  mspecR (own X) m Q -> mspecR (own (L ++ X)) m Q.
Proof. intros H. eapply mspecR_pre; [exact H|]. intros s mo Ho. exact (own_leak_list L X s mo Ho). Qed.

Lemma err_R : forall X what rc, zlength what < 2^32 ->
  mspecR (own X) (out_stderr ops (msg_err what rc)) (fun _ => own X).
Proof. intros X what rc Hw. red_ops. apply HerrR. pose proof (msg_err_short what rc Hw). lia. Qed.

Lemma fw_R : forall X bs, zlength bs < 2^62 -> mspecR (own X) (out_stderr_fw ops bs) (fun _ => own X).
Proof. intros X bs Hb. red_ops. apply HfwR. exact Hb. Qed.

Lemma zsizesR : 0 <= zf_dstate za < NMAX /\ 0 <= zf_dwin za < NMAX /\ 0 <= zf_dprev za < NMAX
                /\ 0 <= zf_dhead za < NMAX /\ 0 <= zf_dpend za < NMAX /\ 0 <= zf_isize za < NMAX
                /\ 0 <= zf_wsize za < NMAX.
Proof.
  pose proof (zfo_sizes za ZOK) as H. unfold NMAX.
  repeat (match type of H with Forall _ (_ :: _) => let a := fresh "Ha" in let b := fresh "Hb" in inversion H as [|? ? a b]; subst; clear H; rename b into H end).
  repeat split; lia.
Qed.

Lemma deflate_init_R : forall X,
  mspecR (own X) (deflate_initF ops za)
         (fun r => match r with Some b => own (blk5 b ++ X) | None => fun _ _ => False end).
Proof.
  intros X. destruct zsizesR as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initF.
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H1|]. intros [sp|]; cbn [optl app];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H2|]. intros [wp|];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H3|]. intros [pp|];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H4|]. intros [hp|];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H5|]. intros [bp|];
    [| intros s mo []].
  apply mspecR_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_end_R : forall X b, mspecR (own (blk5 b ++ X)) (deflate_endF ops b) (fun _ => own X).
Proof.
  intros X [[[[sp wp] pp] hp] bp]. unfold deflate_endF, blk5.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some bp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some hp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some pp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some wp))|]. intro.
  apply (free_opsR X (Some sp)).
Qed.

(** test_flush: every CHECK_ERR return leaves deflate's five blocks behind; the last arm frees them. *)
Lemma test_flush_R : forall X d8 cl, mspecR (own X) (test_flushM ops za d8 cl) (fun _ => own X).
Proof.
  intros X d8 cl. unfold test_flushM.
  eapply mspecR_bind_ops; [apply deflate_init_R|].
  intros [blk|]; [| intros s mo []]. cbv beta iota zeta.
  match goal with |- context [df_deflate ?a ?b ?c ?d ?e ?f] =>
    destruct (df_deflate a b c d e f) as [[[[ds1 ai1] ao1] bs1] rc1] end. simp.
  dif.
  { apply leak_pre. eapply mspecR_bind_ops; [apply err_R; wshort|]. intro. apply mspecR_ret_ops. auto. }
  match goal with |- context [df_deflate ?a ?b ?c ?d ?e ?f] =>
    destruct (df_deflate a b c d e f) as [[[[ds2 ai2] ao2] bs2] rc2] end. simp.
  dif.
  { apply leak_pre. eapply mspecR_bind_ops; [apply err_R; wshort|]. intro. apply mspecR_ret_ops. auto. }
  eapply mspecR_bind_ops; [apply deflate_end_R|]. intro. simp.
  dif.
  - eapply mspecR_bind_ops; [apply err_R; wshort|]. intro. apply mspecR_ret_ops. auto.
  - apply mspecR_ret_ops. auto.
Qed.

(** test_sync: an early return leaves inflate's state and, if one was allocated, its window. *)
Lemma test_sync_R : forall X comp clen ulen, mspecR (own X) (test_syncM ops za comp clen ulen) (fun _ => own X).
Proof.
  intros X comp clen ulen. destruct zsizesR as (_ & _ & _ & _ & _ & HI & HW). unfold test_syncM.
  eapply mspecR_bind_ops; [apply malloc_opsR; exact HI|].
  intros [sp|]; [| intros s mo []]. cbn [optl app]. cbv beta iota zeta.
  (* the first inflate's window, if it wants one *)
  eapply mspecR_bind_ops with (Q1 := fun r1 => own (optl r1 ++ sp :: X)).
  { dif.
    - eapply mspecR_post; [apply (malloc_opsR (sp :: X)); exact HW|]. intros [p|] s mo H; [exact H| destruct H].
    - apply mspecR_ret_ops. intros s mo H. exact H. }
  intros r1. simp.
  match goal with |- context [if_inflate ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (if_inflate a b c d e f g) as [[[[is1 ai1] ao1] bs1] rc1] end. simp.
  dif.
  { apply (leak_pre _ (optl r1) (sp :: X)). apply (leak_pre _ [sp] X). apply err_R; wshort. }
  match goal with |- context [if_sync ?a ?b ?c ?d] => destruct (if_sync a b c d) as [[is2 ai2] rc2] end. simp.
  dif.
  { apply (leak_pre _ (optl r1) (sp :: X)). apply (leak_pre _ [sp] X). apply err_R; wshort. }
  (* the second inflate's window, if it wants one and none was allocated *)
  eapply mspecR_bind_ops with (Q1 := fun r2 => own (optl r2 ++ optl r1 ++ sp :: X)).
  { dif.
    - eapply mspecR_post; [apply (malloc_opsR (optl r1 ++ sp :: X)); exact HW|]. intros [p|] s mo H; [exact H| destruct H].
    - apply mspecR_ret_ops. intros s mo H. exact H. }
  intros r2. simp.
  match goal with |- context [if_inflate ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (if_inflate a b c d e f g) as [[[[is3 ai3] ao3] bs3] rc3] end. simp.
  dif.
  { apply (leak_pre _ (optl r2) (optl r1 ++ sp :: X)). apply (leak_pre _ (optl r1) (sp :: X)).
    apply (leak_pre _ [sp] X). apply fw_R. wshort. }
  (* inflateEnd: the window (whichever call allocated it), then the state *)
  eapply mspecR_bind_ops with (Q1 := fun _ => own (sp :: X)).
  { match goal with |- context [lib_free ops (if ?b then _ else _)] => destruct b end; simp.
    - eapply mspecR_post; [apply (free_opsR (optl r1 ++ sp :: X) r2)|].
      intros u s mo H. exact (own_leak_list (optl r1) (sp :: X) s mo H).
    - apply (leak_pre _ (optl r2) (optl r1 ++ sp :: X)). apply (free_opsR (sp :: X) r1). }
  intro. eapply mspecR_bind_ops; [apply (free_opsR X (Some sp))|]. intro. simp.
  dif.
  - apply mspecR_ret_ops. auto.
  - apply err_R; wshort.
Qed.

(** One harness call keeps the blocks it was given (up to the leaks [Hleak] absorbs) and returns 0. *)
Lemma fuzz_one_R : forall d X,
  mspecR (own X) (fuzz_oneF ops za d) (fun r s mo => own X s mo /\ r = 0).
Proof.
  intros d X. unfold fuzz_oneF. cbv zeta.
  destruct ((zlength d <? ZF_MIN) || (ZF_MAX <? zlength d)) eqn:ER; [apply mspecR_ret_ops; auto|].
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  pose proof (zfo_bound za ZOK (zlength d) ltac:(unfold ZF_MIN in E1; lia)) as HB. unfold ZBF_MAX in HB.
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold CLENF, NMAX; unfold ZF_MIN, ZF_MAX in *; lia|].
  intros [cp|]; [| intros s mo []]. cbn [optl app].
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold NMAX; unfold ZF_MIN, ZF_MAX in *; lia|].
  intros [up|]; [| intros s mo []]. cbn [optl app].
  eapply mspecR_bind_ops; [apply (test_flush_R (up :: cp :: X))|]. intros [clen comp]. simp.
  eapply mspecR_bind_ops; [apply (test_sync_R (up :: cp :: X))|]. intro.
  eapply mspecR_bind_ops; [eapply mspecR_pre; [apply (free_opsR (up :: X) (Some cp))|]|].
  { intros s mo H. cbn [optl app]. eapply Hperm; [apply perm_swap| exact H]. }
  intro. eapply mspecR_bind_ops; [apply (free_opsR X (Some up))|]. intro.
  apply mspecR_ret_ops. auto.
Qed.

Lemma run_calls_R : forall d X n rc, rc = 0 ->
  mspecR (own X) (run_callsF ops za d n rc) (fun rc' s mo => own X s mo /\ rc' = 0).
Proof.
  intros d X n. induction n as [|n IH]; intros rc Hrc; cbn [run_callsF].
  - apply mspecR_ret_ops. intros s mo H. auto.
  - apply (mspecR_bind_ops _ _ _ (fun r s mo => own X s mo /\ r = 0)); [apply fuzz_one_R|].
    intros rc'. apply mspecR_pure. intros ->.
    apply (mspecR_bind_ops _ _ _ (fun _ => own X)).
    + red_ops. change (pieces_emit_of (Zdecimal 0 ++ [10])) with pieces_emit_0. apply Hout.
    + intro. apply IH. reflexivity.
Qed.

End TargetSafeRF.

(** The target run of flush's program: no hypothesis about the harness's checks (it has none that can fail to
    a leaf); three more about the monad than compress's (leak, stderr fprintf, stderr fwrite). *)
Theorem target_run_mspecR {St ptr : Type}
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) (own : list ptr -> assn St) :
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall p X s mo, own (p :: X) s mo -> own X s mo) ->
  (forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X)) ->
  (forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X)) ->
  (forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X)) ->
  forall X cfg payload,
  mspecR (own X) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ => own X).
Proof.
  intros Hdm Hdf Hperm Hleak Herr Hfw Hout X cfg payload. unfold Target.target_run, ZTargetF.target_runF.
  set (ops := Target.ops raw_malloc raw_free get_so set_so).
  pose proof (@run_calls_R St ptr the_zapiF the_zapiF_ok raw_malloc raw_free get_so set_so own Hdm Hdf Hperm Hleak Herr Hfw Hout) as RC.
  assert (zlen0 : 0 <= zlength payload) by (unfold zlength; lia).
  eapply mspecR_bind with (Q1 := fun a s mo => match a with
                                                | None => own X s mo
                                                | Some None => own X s mo
                                                | Some (Some p) => own (p :: X) s mo
                                                end).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecR_ret. auto.
    + cbn. eapply mspecR_bind; [apply (Hdm X _ zlen0)|].
      intros [p|]; apply mspecR_ret; intros s mo H; [exact H| exact (proj2 H)].
  - intros [[p|]|]; [| |cbn; apply mspecR_ret; auto].
    + cbn -[run_callsF]. eapply mspecR_bind; [apply (RC payload (p :: X)); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [eapply mspecR_pre; [apply Hdf|]; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
    + cbn -[run_callsF]. eapply mspecR_bind; [apply (RC payload X); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [apply mspecR_ret; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
Qed.
