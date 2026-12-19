(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness ZTarget ZApiD ZHarnessD ZOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInstD ZInstOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Target Driver LB_Logic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition szsum {ptr : Type} (X : list (ptr * Z)) : Z := fold_right (fun xb a => snd xb + a) 0 X.
Definition nonnegX {ptr : Type} (X : list (ptr * Z)) : Prop := Forall (fun xb => 0 <= snd xb) X.

Lemma szsum_app {ptr : Type} (X Y : list (ptr * Z)) : szsum (X ++ Y) = szsum X + szsum Y.
Proof. unfold szsum. induction X as [|x X IH]; cbn [fold_right app]; [reflexivity|]. rewrite IH. ring. Qed.
Lemma nonnegX_app {ptr : Type} (X Y : list (ptr * Z)) : nonnegX X -> nonnegX Y -> nonnegX (X ++ Y).
Proof. intros; unfold nonnegX in *; apply Forall_app; auto. Qed.

Definition ZDBLK : Z := 131072.
Definition CLMAX : Z := 100 + 2 * ZDB_MAX.

Definition NBLK : nat := 40.
Definition SUMMAX : Z := 2 * (MAX_INPUT + 1) + CLMAX + 40 * ZDBLK.

Section TargetL.
Context {St ptr : Type}.
Variable B : Z.
Variable za : zapiD.
Hypothesis ZOK : zapiD_ok za.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.
Variable own : list (ptr * Z) -> assn St.
Variable mal_ok : list (ptr * Z) -> Z -> Prop.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL B (fun s mo => own X s mo /\ mal_ok X n) (raw_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL B (own ((p, n) :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Herr : forall X ps, mspecL B (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X).
Hypothesis Hfw : forall X bs, mspecL B (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X ps, mspecL B (own X) (stdout_vprintf get_so set_so ps) (fun _ => own X).

Hypothesis OK_tgt : forall X n, (length X <= NBLK)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n.

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].

Ltac fz := cbn [length app szsum fold_right snd] in *; unfold NBLK, SUMMAX, CLMAX, ZDBLK, ZDB_MAX, MAX_INPUT, ZD_MAX in *; lia.
Ltac nnx := repeat (apply Forall_cons; [cbn [snd]; lia|]); first [apply Forall_nil | assumption].

Definition lownL (c : nat) (w : Z) (X : list (ptr * Z)) : assn St :=
  fun s mo => exists Y, own (Y ++ X) s mo /\ (length Y <= c)%nat /\ szsum Y <= w /\ nonnegX Y.

Definition fits (c : nat) (w : Z) (X : list (ptr * Z)) : Prop :=
  (length X + c <= NBLK)%nat /\ nonnegX X /\ szsum X + w <= SUMMAX.

Definition optz (r : option ptr) (n : Z) : list (ptr * Z) := match r with Some p => [(p, n)] | None => [] end.

Lemma lownL_weaken : forall c w c' w' X s mo, (c <= c')%nat -> w <= w' -> lownL c w X s mo -> lownL c' w' X s mo.
Proof. intros c w c' w' X s mo Hc Hw (Y & H & H1 & H2 & H3). exists Y. repeat split; [exact H| lia| lia| exact H3]. Qed.

Lemma lownL_perm : forall c w X X' s mo, Permutation X X' -> lownL c w X s mo -> lownL c w X' s mo.
Proof. intros c w X X' s mo HP (Y & H & R). exists Y. split; [|exact R]. eapply Hperm; [|exact H]. apply Permutation_app_head. exact HP. Qed.

Lemma lownL_leak : forall c w p n X s mo, 0 <= n -> lownL c w ((p, n) :: X) s mo -> lownL (S c) (w + n) X s mo.
Proof.
  intros c w p n X s mo Hn (Y & H & H1 & H2 & H3). exists (Y ++ [(p, n)]). rewrite <- app_assoc. cbn [app].
  split; [exact H|]. split; [rewrite length_app; cbn [length]; lia|]. split; [rewrite szsum_app; cbn [szsum fold_right snd]; lia|].
  apply nonnegX_app; [exact H3| constructor; [exact Hn| constructor]].
Qed.

Lemma lownL_leak_list : forall L c w X s mo, nonnegX L -> lownL c w (L ++ X) s mo -> lownL (c + length L) (w + szsum L) X s mo.
Proof.
  induction L as [|[p n] L IH]; intros c w X s mo HL H.
  - cbn [length app] in *. rewrite Nat.add_0_r. eapply lownL_weaken; [| |exact H]; [lia| unfold szsum; cbn; lia].
  - inversion HL as [|x l Hn HL']; subst. cbn [snd] in Hn. cbn [app] in H.
    apply lownL_leak in H; [|exact Hn]. apply (IH (S c) (w + n) X s mo HL') in H.
    eapply lownL_weaken; [| |exact H]; [cbn [length]; lia| unfold szsum; cbn [fold_right snd]; lia].
Qed.

Lemma lownL_frame {A} (m : Monad.M St A) : (forall X, mspecL B (own X) m (fun _ => own X)) ->
  forall c w X, mspecL B (lownL c w X) m (fun _ => lownL c w X).
Proof.
  intros H c w X. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros R.
  eapply mspecL_post; [apply H|]. intros a s mo Ho. exists Y. split; [exact Ho| exact R].
Qed.

Lemma malloc_L : forall c w X n, fits c w X -> 0 <= n <= MAX_INPUT + 1 ->
  mspecL B (lownL c w X) (lib_malloc ops n) (fun r => lownL c w (optz r n ++ X)).
Proof.
  intros c w X n (F1 & F2 & F3) Hn. red_ops. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros (R1 & R2 & R3).
  eapply mspecL_conseq; [apply (Hdm (Y ++ X) n); lia| |].
  - intros s mo H. split; [exact H|]. apply OK_tgt; [rewrite length_app; lia| apply nonnegX_app; assumption| rewrite szsum_app; lia| exact Hn].
  - intros [p|] s mo H; cbn [optz app].
    + exists Y. split; [|auto]. eapply Hperm; [|exact (proj1 H)]. apply Permutation_middle.
    + exists Y. auto.
Qed.

Lemma must_malloc_L : forall c w X n, fits c w X -> 0 <= n <= MAX_INPUT + 1 ->
  mspecL B (lownL c w X) (must_malloc ops n) (fun p => lownL c w ((p, n) :: X)).
Proof.
  intros c w X n F Hn. unfold must_malloc. apply (mspecL_bind _ _ _ _ (fun r => lownL c w (optz r n ++ X))); [apply malloc_L; assumption|].
  intros [p|]; cbn [optz app]; [red_ops; apply mspecL_ret; intros s mo H; exact H | red_ops; apply mspecL_munr].
Qed.

Lemma free_L : forall c w X p n, mspecL B (lownL c w ((p, n) :: X)) (lib_free ops (Some p)) (fun _ => lownL c w X).
Proof.
  intros c w X p n. red_ops. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros R.
  eapply mspecL_conseq; [apply (Hdf (Y ++ X) p n)| |].
  - intros s mo H. eapply Hperm; [|exact H]. apply Permutation_sym, Permutation_middle.
  - intros a s mo H. exists Y. auto.
Qed.

Lemma free_opt_L : forall c w X r n, mspecL B (lownL c w (optz r n ++ X)) (lib_free ops r) (fun _ => lownL c w X).
Proof. intros c w X [p|] n; cbn [optz app]; [apply free_L|]. red_ops. apply mspecL_ret. auto. Qed.

Lemma mspecL_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecL B P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecL_ret. exact H. Qed.
Lemma mspecL_bind_ops {A C} (m : Monad.M St A) (f : A -> Monad.M St C) P Q1 Q :
  mspecL B P m Q1 -> (forall a, mspecL B (Q1 a) (f a) Q) -> mspecL B P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecL_bind; eauto. Qed.
Lemma mspecL_unr_ops {A} (P : assn St) (Q : A -> assn St) : mspecL B P (unreachable ops) Q.
Proof. red_ops. apply mspecL_munr. Qed.

Lemma err_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr ops bs) (fun _ => lownL c w X).
Proof. intros. red_ops. apply (lownL_frame _ (fun X' => Herr X' [bs])). Qed.
Lemma fw_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr_fw ops bs) (fun _ => lownL c w X).
Proof. intros. red_ops. apply (lownL_frame _ (fun X' => Hfw X' bs)). Qed.

Lemma dwbits_rangeL : forall p, 9 <= dwbits p <= 15.
Proof. intros p. unfold dwbits. pose proof (Z.mod_pos_bound p 8 ltac:(lia)). destruct (Z.eqb_spec (8 + p mod 8) 8); lia. Qed.

Lemma dmem_rangeL : forall p, 1 <= dmem p <= 9.
Proof. intros p. unfold dmem. pose proof (Z.mod_pos_bound p 9 ltac:(lia)). lia. Qed.

Lemma zsizesL : forall p,
  0 < zd_dstate <= ZDBLK /\ 0 < zd_dwin p <= ZDBLK /\ 0 < zd_dprev p <= ZDBLK /\ 0 < zd_dhead p <= ZDBLK /\ 0 < zd_dpend p <= ZDBLK
  /\ 0 < zd_isize <= ZDBLK /\ 0 < zd_wsize <= ZDBLK.
Proof.
  intros p. pose proof (dwbits_rangeL p) as Hw. pose proof (dmem_rangeL p) as Hm.
  assert (A : 0 < 2 ^ dwbits p <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (B' : 0 < 2 ^ (dmem p + 7) <= 2 ^ 16) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (C : 0 < 2 ^ (dmem p + 6) <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  unfold zd_dstate, zd_dwin, zd_dprev, zd_dhead, zd_dpend, zd_isize, zd_wsize, ZDBLK.
  change (2 ^ 15) with 32768 in *. change (2 ^ 16) with 65536 in *. lia.
Qed.

Lemma ZDBLK_small : 9 * ZDBLK + CLMAX <= MAX_INPUT + 1.
Proof. unfold ZDBLK, CLMAX, ZDB_MAX, MAX_INPUT. lia. Qed.

Section Call.
Variable X : list (ptr * Z).
Variables (c : nat) (w : Z).

Hypothesis FX : (length X + c + 9 <= NBLK)%nat /\ nonnegX X /\ szsum X + w + (CLMAX + 8 * ZDBLK) <= SUMMAX.

Lemma fitsX : forall L c' w', (length L + c' <= c + 9)%nat -> nonnegX L -> szsum L + w' <= w + (CLMAX + 8 * ZDBLK) -> fits c' w' (L ++ X).
Proof.
  intros L c' w' H1 H2 H3. destruct FX as (F1 & F2 & F3). unfold fits. rewrite length_app, szsum_app.
  split; [lia|]. split; [apply nonnegX_app; assumption| lia].
Qed.

Definition blk5z (p : Z) (b : ptr * ptr * ptr * ptr * ptr) : list (ptr * Z) :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, zd_dpend p); (hp, zd_dhead p); (pp, zd_dprev p); (wp, zd_dwin p); (sp, zd_dstate)].

Lemma blk5z_facts : forall p b, length (blk5z p b) = 5%nat /\ nonnegX (blk5z p b) /\ szsum (blk5z p b) <= 5 * ZDBLK.
Proof.
  intros p [[[[sp wp] pp] hp] bp]. destruct (zsizesL p) as (H1 & H2 & H3 & H4 & H5 & _). unfold blk5z.
  split; [reflexivity|]. split; [repeat constructor; cbn [snd]; lia|]. cbn [szsum fold_right snd]. lia.
Qed.

Lemma deflate_init2D_L : forall p, mspecL B (lownL c w X) (deflate_init2D ops p) (fun b => lownL c w (blk5z p b ++ X)).
Proof.
  intros p. destruct (zsizesL p) as (H1 & H2 & H3 & H4 & H5 & _). pose proof ZDBLK_small as SM. unfold deflate_init2D.
  eapply mspecL_bind_ops; [apply (must_malloc_L c w X); [apply (fitsX [] c w); [fz| nnx| fz]| fz]|]. intros sp.
  eapply mspecL_bind_ops; [apply must_malloc_L; [apply (fitsX [(sp, zd_dstate)] c w); [fz| nnx| fz]| fz]|]. intros wp.
  eapply mspecL_bind_ops; [apply must_malloc_L; [apply (fitsX [(wp, zd_dwin p); (sp, zd_dstate)] c w); [fz| nnx| fz]| fz]|]. intros pp.
  eapply mspecL_bind_ops; [apply must_malloc_L; [apply (fitsX [(pp, zd_dprev p); (wp, zd_dwin p); (sp, zd_dstate)] c w); [fz| nnx| fz]| fz]|]. intros hp.
  eapply mspecL_bind_ops; [apply must_malloc_L; [apply (fitsX [(hp, zd_dhead p); (pp, zd_dprev p); (wp, zd_dwin p); (sp, zd_dstate)] c w); [fz| nnx| fz]| fz]|]. intros bp.
  apply mspecL_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_endD_L : forall p L b c' w', mspecL B (lownL c' w' (blk5z p b ++ L)) (deflate_endD ops b) (fun _ => lownL c' w' L).
Proof.
  intros p L [[[[sp wp] pp] hp] bp] c' w'. unfold deflate_endD, blk5z. cbn [app].
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro.
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro. apply free_L.
Qed.

Lemma test_dict_deflateD_L : forall d8, 1 <= zlength d8 <= ZD_MAX ->
  mspecL B (lownL c w X) (test_dict_deflateD ops za d8)
         (fun t s mo => lownL (c + 5) (w + 5 * ZDBLK) ((tdd_cp t, tdd_cl t) :: X) s mo /\ 0 <= tdd_cl t <= CLMAX).
Proof.
  intros d8 Hlen. pose proof ZDBLK_small as SM. unfold test_dict_deflateD.
  eapply mspecL_bind_ops; [apply deflate_init2D_L|]. intros b. pose proof (blk5z_facts (pbyte d8) b) as (L1 & L2 & L3).
  destruct (dd_setdict za (dd_init za (pbyte d8)) (dictD d8)) as [ds1 rc1].
  destruct (negb (rc1 =? Z_OK)); [apply mspecL_unr_ops|].
  destruct (negb ((0 <=? dd_bound za ds1 (zlength d8)) && (dd_bound za ds1 (zlength d8) <=? ZDB_MAX))) eqn:EB; [apply mspecL_unr_ops|].
  apply negb_false_iff in EB. apply andb_true_iff in EB. destruct EB as [EB0 EB1]. apply Z.leb_le in EB0. apply Z.leb_le in EB1.
  set (cl := 100 + 2 * dd_bound za ds1 (zlength d8)).
  assert (Hcl : 0 <= cl <= CLMAX) by (subst cl; unfold CLMAX; lia). clearbody cl.
  eapply mspecL_bind_ops.
  { apply (must_malloc_L c w (blk5z (pbyte d8) b ++ X) cl); [| fz].
    apply (fitsX _ c w); [rewrite L1; lia| exact L2| fz]. }
  intros cp.
  destruct (dd_deflate za d8 ds1 cl Z_FINISH) as [[[ds2 consumed] bs] rc].
  match goal with |- mspecL _ _ (if ?cnd then _ else _) _ => destruct cnd end; [apply mspecL_unr_ops|].
  destruct (rc =? Z_STREAM_END).
  -
    eapply mspecL_bind_ops.
    { eapply mspecL_pre; [apply (deflate_endD_L (pbyte d8) ((cp, cl) :: X) b c w)|].
      intros s mo H. eapply lownL_perm; [| exact H]. apply Permutation_middle. }
    intro. eapply mspecL_bind_ops with (Q1 := fun _ => lownL c w ((cp, cl) :: X)).
    { destruct (dd_end za ds2 =? Z_OK); [apply mspecL_ret_ops; intros s mo H; exact H | apply err_L]. }
    intro. apply mspecL_ret_ops. intros s mo H. cbn [tdd_cp tdd_cl]. split; [| exact Hcl]. eapply lownL_weaken; [| | exact H]; [lia| unfold ZDBLK; lia].
  -
    eapply mspecL_bind_ops; [apply fw_L|]. intro.
    apply mspecL_ret_ops. intros s mo H. cbn [tdd_cp tdd_cl]. split; [| exact Hcl].
    assert (H' : lownL c w (blk5z (pbyte d8) b ++ (cp, cl) :: X) s mo).
    { eapply lownL_perm; [| exact H]. apply Permutation_middle. }
    apply (lownL_leak_list _ c w _ s mo L2) in H'. rewrite L1 in H'. eapply lownL_weaken; [| | exact H']; lia.
Qed.

Lemma iloopD_L : forall fuel dict dictId x wr L c' w',
  (length L + c' + 1 <= c + 9)%nat -> nonnegX L -> szsum L + w' + ZDBLK <= w + (CLMAX + 8 * ZDBLK) ->
  mspecL B (lownL c' w' (optz wr zd_wsize ++ L ++ X)) (iloopD ops za fuel dict dictId x wr)
         (fun r => match r with
                   | ILDdone _ w2 => lownL c' w' (optz w2 zd_wsize ++ L ++ X)
                   | ILDbaddict w2 => lownL c' w' (optz w2 zd_wsize ++ L ++ X)
                   | ILDerr _ w2 => lownL c' w' (optz w2 zd_wsize ++ L ++ X)
                   end).
Proof.
  destruct (zsizesL 0) as (_ & _ & _ & _ & _ & _ & HW). pose proof ZDBLK_small as SM.
  induction fuel as [|f IH]; intros dict dictId x wr L c' w' HL1 HL2 HL3; cbn [iloopD]; [apply mspecL_unr_ops|].

  eapply mspecL_bind_ops with
    (Q1 := fun r1 => lownL c' w' (optz (if id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match wr with Some _ => false | None => true end then r1 else wr)
                                      zd_wsize ++ L ++ X)).
  { destruct (id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match wr with Some _ => false | None => true end) eqn:EW.
    - apply andb_true_iff in EW. destruct EW as [_ Ew]. destruct wr as [q|]; [discriminate|]. cbn [optz app].
      apply malloc_L; [| fz]. apply (fitsX L c' w'); [lia| exact HL2| fz].
    - apply mspecL_ret_ops. intros s mo H. exact H. }
  intros r1. cbv beta.
  set (w1 := if id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match wr with Some _ => false | None => true end then r1 else wr) in *.
  destruct (id_inflate za (ids_inp x) (ids_is x) (ids_ao x) _) as [[[is' consumed] bs] rc].

  match goal with |- mspecL _ _ (bind ops (if ?cnd then _ else _) _) _ => set (wants2 := cnd) end.
  eapply mspecL_bind_ops with (Q1 := fun r2 => lownL c' w' (optz (if wants2 then r2 else w1) zd_wsize ++ L ++ X)).
  { destruct wants2 eqn:EW2.
    - subst wants2. apply andb_true_iff in EW2. destruct EW2 as [_ Ew1]. clearbody w1. destruct w1 as [q|]; [discriminate|]. cbn [optz app].
      apply malloc_L; [| fz]. apply (fitsX L c' w'); [lia| exact HL2| fz].
    - apply mspecL_ret_ops. intros s mo H. exact H. }
  intros r2. cbv beta.
  set (w2 := if wants2 then r2 else w1) in *. clearbody w2.
  destruct (idl_step za dict dictId _ _ x) as [x'|[x'|x'|rc' x'|]].
  - apply IH; assumption.
  - apply mspecL_ret_ops. intros s mo H. exact H.
  - apply mspecL_ret_ops. intros s mo H. exact H.
  - apply mspecL_ret_ops. intros s mo H. exact H.
  - apply mspecL_unr_ops.
Qed.

Lemma test_dict_inflateD_L : forall d8 t cp cl, 1 <= zlength d8 <= ZD_MAX -> 0 <= cl <= CLMAX ->
  mspecL B (lownL (c + 5) (w + 5 * ZDBLK) ((cp, cl) :: X)) (test_dict_inflateD ops za d8 t)
         (fun _ => lownL (c + 8) (w + 8 * ZDBLK) ((cp, cl) :: X)).
Proof.
  intros d8 t cp cl Hlen Hcl. destruct (zsizesL 0) as (_ & _ & _ & _ & _ & HI & HW). pose proof ZDBLK_small as SM.
  unfold test_dict_inflateD. unfold ZD_MAX in Hlen.
  eapply mspecL_bind_ops.
  { apply (must_malloc_L (c + 5) (w + 5 * ZDBLK) ((cp, cl) :: X) zd_isize); [| fz].
    apply (fitsX [(cp, cl)]); [fz| nnx| fz]. }
  intros sp.
  eapply mspecL_bind_ops.
  { apply (must_malloc_L (c + 5) (w + 5 * ZDBLK) ((sp, zd_isize) :: (cp, cl) :: X) (zlength d8)); [| fz].
    apply (fitsX [(sp, zd_isize); (cp, cl)]); [fz| nnx| fz]. }
  intros up.
  eapply mspecL_bind_ops.
  { apply (iloopD_L _ _ _ _ None [(up, zlength d8); (sp, zd_isize); (cp, cl)] (c + 5) (w + 5 * ZDBLK)); [fz| nnx| fz]. }
  intros [x' w'|w'|rc' w'].
  - destruct (id_end za (ids_is x') =? Z_OK); [| apply mspecL_unr_ops].
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro. cbn [app].
    eapply mspecL_bind_ops.
    { eapply mspecL_pre; [apply (free_L (c + 5) (w + 5 * ZDBLK) ((up, zlength d8) :: (cp, cl) :: X) sp zd_isize)|].
      intros s mo H. eapply lownL_perm; [apply perm_swap| exact H]. }
    intro. destruct (zlist_eqb (norm8 (uncomprD za (zlength d8) x')) d8).
    + eapply mspecL_post; [apply free_L|]. intros a1 s mo H. eapply lownL_weaken; [| |exact H]; unfold ZDBLK; lia.
    +
      eapply mspecL_post; [apply fw_L|]. intros a1 s mo H. apply lownL_leak in H; [| lia]. eapply lownL_weaken; [| |exact H]; unfold ZDBLK in *; lia.
  -
    eapply mspecL_post; [apply fw_L|]. intros a1 s mo H. cbv beta in H. cbn [app] in H.
    assert (EQ : optz w' zd_wsize ++ ((up, zlength d8) :: (sp, zd_isize) :: (cp, cl) :: X) = (optz w' zd_wsize ++ [(up, zlength d8); (sp, zd_isize)]) ++ (cp, cl) :: X)
      by (destruct w'; reflexivity).
    rewrite EQ in H. apply (lownL_leak_list (optz w' zd_wsize ++ [(up, zlength d8); (sp, zd_isize)])) in H.
    + destruct w'; cbn [optz app length szsum fold_right snd] in H; (eapply lownL_weaken; [| |exact H]); unfold ZDBLK in *; lia.
    + destruct w'; cbn [optz app]; repeat constructor; cbn [snd]; lia.
  -
    eapply mspecL_post; [apply err_L|]. intros a1 s mo H. cbv beta in H. cbn [app] in H.
    assert (EQ : optz w' zd_wsize ++ ((up, zlength d8) :: (sp, zd_isize) :: (cp, cl) :: X) = (optz w' zd_wsize ++ [(up, zlength d8); (sp, zd_isize)]) ++ (cp, cl) :: X)
      by (destruct w'; reflexivity).
    rewrite EQ in H. apply (lownL_leak_list (optz w' zd_wsize ++ [(up, zlength d8); (sp, zd_isize)])) in H.
    + destruct w'; cbn [optz app length szsum fold_right snd] in H; (eapply lownL_weaken; [| |exact H]); unfold ZDBLK in *; lia.
    + destruct w'; cbn [optz app]; repeat constructor; cbn [snd]; lia.
Qed.

Lemma fuzz_oneD_L : forall d,
  mspecL B (lownL c w X) (fuzz_oneD ops za d) (fun rc s mo => lownL (c + 8) (w + 8 * ZDBLK) X s mo /\ rc = 0).
Proof.
  intros d. unfold fuzz_oneD.
  destruct ((zlength d <? 1) || (ZD_MAX <? zlength d)) eqn:ER.
  { apply mspecL_ret_ops. intros s mo H. split; [eapply lownL_weaken; [| |exact H]; unfold ZDBLK; lia| reflexivity]. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  assert (Hlen : 1 <= zlength (norm8 d) <= ZD_MAX) by (rewrite norm8_length; lia).
  eapply mspecL_bind_ops; [apply (test_dict_deflateD_L (norm8 d) Hlen)|]. intros t. apply mspecL_pure. intros Hcl.
  eapply mspecL_bind_ops; [apply (test_dict_inflateD_L (norm8 d) t (tdd_cp t) (tdd_cl t) Hlen Hcl)|]. intro.
  eapply mspecL_bind_ops; [apply free_L|]. intro.
  apply mspecL_ret_ops. auto.
Qed.
End Call.

Lemma run_callsD_L : forall X d n j rc, (length X <= 2)%nat -> nonnegX X -> szsum X <= 2 * (MAX_INPUT + 1) -> (j + n <= 4)%nat -> rc = 0 ->
  mspecL B (lownL (8 * j) (Z.of_nat j * (8 * ZDBLK)) X) (run_callsD ops za d n rc)
         (fun rc' s mo => lownL (8 * (j + n)) (Z.of_nat (j + n) * (8 * ZDBLK)) X s mo /\ rc' = 0).
Proof.
  intros X d n. induction n as [|n IH]; intros j rc HX1 HX2 HX3 Hj Hrc; cbn [run_callsD].
  - apply mspecL_ret_ops. intros s mo H. rewrite Nat.add_0_r. auto.
  - eapply mspecL_bind_ops.
    { apply (fuzz_oneD_L X (8 * j) (Z.of_nat j * (8 * ZDBLK))). split; [unfold NBLK; lia|]. split; [exact HX2|]. unfold SUMMAX, ZDBLK, CLMAX, ZDB_MAX, MAX_INPUT in *. lia. }
    intros rc'. apply mspecL_pure. intros ->.
    eapply mspecL_bind_ops; [red_ops; apply (lownL_frame _ (fun X' => Hout X' _))|]. intro.
    eapply mspecL_conseq; [apply (IH (S j) 0 HX1 HX2 HX3); [lia| reflexivity]| |].
    + intros s mo H. eapply lownL_weaken; [| |exact H]; lia.
    + intros a1 s mo [H ->]. split; [|reflexivity]. replace (j + S n)%nat with (S j + n)%nat by lia. exact H.
Qed.
End TargetL.

Theorem target_run_L {St ptr : Type} (B : Z)
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St)
  (own : list (ptr * Z) -> assn St) (mal_ok : list (ptr * Z) -> Z -> Prop) :
  (forall X n, 0 <= n ->
     mspecL B (fun s mo => own X s mo /\ mal_ok X n) (raw_malloc n)
            (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end)) ->
  (forall X p n, mspecL B (own ((p, n) :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall X ps, mspecL B (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X)) ->
  (forall X bs, mspecL B (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X)) ->
  (forall X ps, mspecL B (own X) (stdout_vprintf get_so set_so ps) (fun _ => own X)) ->
  (forall X n, (length X <= NBLK)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n) ->
  forall X0 cfg payload, (length X0 <= 1)%nat -> nonnegX X0 -> szsum X0 <= MAX_INPUT + 1 -> zlength payload <= MAX_INPUT ->
  mspecL B (own X0) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ s mo => exists Y, own (Y ++ X0) s mo).
Proof.
  intros Hdm Hdf Hperm Herr Hfw Hout OK X0 cfg payload HX1 HX2 HX3 Hpl.
  unfold Target.target_run, ZTargetD.target_runD.
  pose proof (@run_callsD_L St ptr B the_zapiD raw_malloc raw_free get_so set_so own mal_ok Hdm Hdf Hperm Herr Hfw Hout OK) as RC.
  assert (Hpl0 : 0 <= zlength payload) by (unfold zlength; lia).
  assert (Hc : (Z.to_nat (Z.land cfg 3 + 1) <= 4)%nat).
  { change 3 with (Z.ones 2). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound cfg (2^2) ltac:(lia)). change (2^2) with 4 in *. lia. }
  set (lo := @lownL St ptr own).
  assert (IN : forall X s mo, own X s mo -> lo 0%nat 0 X s mo) by (intros X s mo H; exists []; repeat split; [exact H| cbn; lia| cbn; lia| constructor]).
  assert (OUT : forall c w X s mo, lo c w X s mo -> exists Y, own (Y ++ X) s mo) by (intros c w X s mo (Y & H & _); exists Y; exact H).
  eapply mspecL_bind with (Q1 := fun a s mo => match a with
                                                | None => own X0 s mo
                                                | Some None => own X0 s mo
                                                | Some (Some p) => own ((p, zlength payload) :: X0) s mo
                                                end).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecL_ret. auto.
    + cbn. eapply mspecL_bind.
      * eapply mspecL_conseq; [apply (Hdm X0 (zlength payload) Hpl0)| |intros r s mo H; exact H].
        intros s mo H. split; [exact H|]. apply OK; [unfold NBLK; lia| exact HX2| unfold SUMMAX, MAX_INPUT, CLMAX, ZDBLK, ZDB_MAX in *; lia| unfold MAX_INPUT in *; lia].
      * intros [p|]; apply mspecL_ret; intros s mo H; [exact (proj1 H)| exact H].
  - intros [[p|]|]; [| |cbn; apply mspecL_ret; intros s mo H; exists []; exact H].
    + cbn -[run_callsD MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC ((p, zlength payload) :: X0) payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - cbn [length]; lia. - constructor; [cbn; lia| exact HX2]. - cbn [szsum fold_right snd]. fold (@szsum ptr X0). lia. - lia. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply mspecL_bind; [eapply (free_L B raw_malloc raw_free get_so set_so own Hdf Hperm)|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
    + cbn -[run_callsD MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC X0 payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - lia. - exact HX2. - lia. - lia. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply (mspecL_bind B _ _ _ (fun _ => @lownL St ptr own _ _ X0)); [apply mspecL_ret; intros s mo H; exact H|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
Qed.
