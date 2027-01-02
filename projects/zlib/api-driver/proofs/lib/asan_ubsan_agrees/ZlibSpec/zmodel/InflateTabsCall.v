(*                   (U-MODEL row 02's carrier part,             's order of       ). NEW, image-free.
   The table invariant InflateTabSame.TABS (        lencode is dynamic exactly when distcode is, and both are
   dynamic in mode CODELENS) through EVERY model row the driver calls on an inflate stream (DslSpec/ZArmsGen's ops
   14 .. 23), in the forms the arms call them. InflateTabSame has the arms, the dispatch, the plain loop and the two
   pure resets; this text adds what it lists as not proved there:
     the hooked calls   inflateReset2 / inflateReset2_m, inflateInit2_m, Api14.inflateCopy14_m as a run,
                        InflateSync.V14.inflateSync_m, InflateSync.inflateResetH / inflateResetH_m,
                        inflateSetDictionary_m;
     inflate itself     InflateHead.inflate_hm: the entry's TYPE -> TYPEDO, the header loop (InflateHmBridge.hsim_loop
                        relates it to the plain loop up to is_length), the leave (updatewindow, the totals, mode MEM);
     the pure rows      inflatePrime_m, inflateUndermine_m, inflateGetHeader_m, Api14.inflateValidate14_m,
                        inflateResetKeep_m.
   HOW: [tq s t] = t has s's two table pointers, and s's mode or a mode other than CODELENS. TABS passes along tq
   (tabs_tq); every row but the resets is a tq step; a reset of a good state makes both pointers dynamic (reset_td).
   No row has a premise other than TABS at the input (inflateInit2_m: none at all). DU/ZtKeepQ's CARw rows are the
   skeletons (spec/zmodel cannot load DU, so the monad inversion is restated). No Admitted, no Axiom. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface GzHeader InflateState InflateArms Inflate
  InflateHead InflateApi2 InflateSync InflateCarrier InflateTabSame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14 InflateHmBridge InflateLxsFrame InflateCarrier14.
Import ListNotations.
Local Open Scope Z_scope.

(** ** the step relation *)
Definition tq (s t : inflate_state) : Prop :=
  is_lencode t = is_lencode s /\ is_distcode t = is_distcode s /\ (is_mode t = is_mode s \/ is_mode t <> CODELENS).

Lemma tq_refl : forall s, tq s s.
Proof. intros s. refine (conj eq_refl (conj eq_refl (or_introl eq_refl))). Qed.

Lemma tq_trans : forall s t u, tq s t -> tq t u -> tq s u.
Proof.
  intros s t u (L1 & D1 & M1) (L2 & D2 & M2). unfold tq. rewrite L2, D2.
  refine (conj L1 (conj D1 _)).
  destruct M2 as [M2|M2]; [| right; exact M2].
  destruct M1 as [M1|M1]; [left; rewrite M2; exact M1| right; rewrite M2; exact M1].
Qed.

Theorem tabs_tq : forall s t, tq s t -> TABS s -> TABS t.
Proof.
  intros s t (L & D & M) [S C]. unfold TABS, tab_same, tab_dyn. rewrite L, D.
  split; [exact S|]. intros E. destruct M as [M|M]; [apply C; rewrite <- M; exact E| exfalso; exact (M E)].
Qed.

(** close [tq s t] for a state t written with setters over s: the two pointers by computation, the mode the same or
    a constant other than CODELENS *)
Ltac tq_t := unfold tq; refine (conj _ (conj _ _));
  [ reflexivity | reflexivity | first [ left; reflexivity | right; tcb; InflateLxsFrame.mconst; lia ] ].

Lemma mbind_ret_inv_t : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b, Prog.mbind m f = Prog.MRet b ->
  exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a|bs k|c|k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

(** ** the pure rows *)
Lemma prime_tq : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> tq s s'.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; apply tq_refl|].
  destruct (bits =? 0); [injection E as <- _; apply tq_refl|].
  destruct (bits <? 0); [injection E as <- _; tq_t|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _; tq_t.
Qed.
Theorem prime_tabs : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> TABS s -> TABS s'.
Proof. intros s bits value s' rc E. exact (tabs_tq _ _ (prime_tq _ _ _ _ _ E)). Qed.

Lemma undermine_tq : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> tq s s'.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E.
  destruct (inflateStateCheck s); injection E as <- _; tq_t.
Qed.
Theorem undermine_tabs : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> TABS s -> TABS s'.
Proof. intros s c s' rc E. exact (tabs_tq _ _ (undermine_tq _ _ _ _ E)). Qed.

Lemma getheader_tq : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> tq s s'.
Proof.
  intros s hid h s' rc h' E. unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; apply tq_refl|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _ _; tq_t.
Qed.
Theorem getheader_tabs : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> TABS s -> TABS s'.
Proof. intros s hid h s' rc h' E. exact (tabs_tq _ _ (getheader_tq _ _ _ _ _ _ E)). Qed.

Lemma validate14_tq : forall s c s' rc, Api14.inflateValidate14_m s c = (s', rc) -> tq s s'.
Proof.
  intros s c s' rc E. unfold Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; apply tq_refl|].
  cbv zeta in E. injection E as <- _.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; tq_t.
Qed.
Theorem validate14_tabs : forall s c s' rc, Api14.inflateValidate14_m s c = (s', rc) -> TABS s -> TABS s'.
Proof. intros s c s' rc E. exact (tabs_tq _ _ (validate14_tq _ _ _ _ E)). Qed.

(** ** the resets *)
(** InflateTabSame's two, in equation form *)
Lemma resetkeep_tabs_e : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> TABS s -> TABS s'.
Proof. intros iv s z s' z' rc E T. pose proof (resetkeep_tabs iv s z T) as X. rewrite E in X. exact X. Qed.
Lemma reset_tabs_e : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> TABS s -> TABS s'.
Proof. intros iv s z s' z' rc E T. pose proof (reset_tabs iv s z T) as X. rewrite E in X. exact X. Qed.
Theorem resetkeep_m_tabs : forall s z s' z' rc, inflateResetKeep_m s z = (s', z', rc) -> TABS s -> TABS s'.
Proof. intros s z s' z' rc E. exact (resetkeep_tabs_e _ _ _ _ _ _ E). Qed.

(** the pure reset of a good state makes both pointers dynamic, whatever they were *)
Lemma reset_td : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> inflateStateCheck s = false -> TD s'.
Proof.
  intros iv s z s' z' rc E SC. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with (inflateStateCheck s) in E.
  rewrite SC in E. destruct (iv_aux iv); injection E as <- _ _; split; reflexivity.
Qed.

(** inflateReset2 (it may free the window first): a call that returns Z_OK gives TABS with no premise *)
Lemma reset2_tabs_gen : forall iv St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2 iv hooks s z wb g = Prog.MRet ((s', z', rc), g') -> rc = Z_OK \/ TABS s -> TABS s'.
Proof.
  intros iv St hooks s z wb g s' z' rc g' E H. unfold inflateReset2 in E.
  destruct (inflateStateCheck s) eqn:SC0;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  match type of E with context [match ?t with _ => _ end] => destruct t as [[bad wrap] wb'] eqn:ET end.
  destruct bad;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  match type of E with context [if ?c then _ else _] => destruct c eqn:EC end;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  unfold sbind in E. apply mbind_ret_inv_t in E. destruct E as ([s1 g1] & E1 & E2). cbv beta zeta in E2. cbn [fst snd] in E2.
  unfold sret in E2. injection E2 as E2 _.
  (* the state handed to the pure reset is good: s, or s with its window freed *)
  assert (K1 : inflateStateCheck s1 = false).
  { revert E1. destruct (is_window_blk s) as [b|]; [destruct (negb (is_wbits s =? wb'))|]; intros E1.
    - unfold sbind in E1. apply mbind_ret_inv_t in E1. destruct E1 as ([u gu] & _ & E1).
      cbv beta in E1. cbn [fst snd] in E1. unfold sret in E1. injection E1 as <- _. exact SC0.
    - unfold sret in E1. injection E1 as <- _. exact SC0.
    - unfold sret in E1. injection E1 as <- _. exact SC0. }
  exact (tabs_of_td _ (reset_td iv _ _ _ _ _ E2 K1)).
Qed.
Theorem reset2_m_tabs : forall St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2_m hooks s z wb g = Prog.MRet ((s', z', rc), g') -> TABS s -> TABS s'.
Proof. intros St hooks s z wb g s' z' rc g' E T. exact (reset2_tabs_gen _ _ _ _ _ _ _ _ _ _ _ E (or_intror T)). Qed.

(** inflateInit2: a state it returns went through a Z_OK inflateReset2 *)
Theorem init2_tabs : forall iv St (hooks : zhooks St) zc wb g st zr g',
  inflateInit2_m iv hooks zc wb g = Prog.MRet ((Some st, zr), g') -> TABS st.
Proof.
  intros iv St hooks zc wb g st zr g' E. unfold inflateInit2_m, sbind in E. apply mbind_ret_inv_t in E.
  destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gr]|]; [| unfold sret in E; congruence].
  cbv zeta in E. apply mbind_ret_inv_t in E. destruct E as ([[[s2 z2] ret] g2] & E1 & E). cbv beta iota in E. cbn [fst snd] in E.
  destruct (negb (ret =? Z_OK)) eqn:Hr;
    [apply mbind_ret_inv_t in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E; congruence|].
  unfold sret in E. injection E as <- _ _.
  apply (reset2_tabs_gen _ _ _ _ _ _ _ _ _ _ _ E1). left. apply Bool.negb_false_iff in Hr. apply Z.eqb_eq. exact Hr.
Qed.

(** the hooked reset (zlib 1.4's inflateReset: the driver's OP_INF_RESET and inflateSync's) *)
Theorem resetH_tabs : forall iv St (hooks : zhooks St) s z st s' z' rc st',
  inflateResetH iv hooks s z st = Prog.MRet ((s', z', rc), st') -> TABS s -> TABS s'.
Proof.
  intros iv St hooks s z st s' z' rc st' E T.
  destruct (InflateCarrier14.resetH_shape iv St hooks s z st s' z' rc st' E) as [(_ & ->)|(SC & s1 & Hs1 & _ & ER)];
    [exact T|].
  apply tabs_of_td. apply (reset_td iv _ _ _ _ _ ER).
  destruct Hs1 as [->| ->]; exact SC.
Qed.
Theorem resetH_m_tabs : forall St (hooks : zhooks St) s z st s' z' rc st',
  InflateSync.inflateResetH_m hooks s z st = Prog.MRet ((s', z', rc), st') -> TABS s -> TABS s'.
Proof. intros St hooks s z st s' z' rc st' E. exact (resetH_tabs _ _ _ _ _ _ _ _ _ _ E). Qed.

(** ** inflate *)
(** the header loop *)
Lemma loop_h_tabs : forall iv flush w hd, TABS (w_s w) -> TABS (w_s (fst (snd (inf_loop_h iv flush (w, hd))))).
Proof.
  intros iv flush w hd L.
  pose proof (InflateHmBridge.hsim_loop iv flush w w hd (or_introl eq_refl)) as (_ & S).
  pose proof (inf_loop_tabs iv flush w L) as X.
  destruct S as [E|(l & E & _)]; rewrite E; [exact X|].
  unfold InflateHmBridge.wl. cbn [w_s]. apply (tabs_tq (w_s (snd (inf_loop iv flush w)))); [tq_t| exact X].
Qed.

(** updatewindow writes the window fields only *)
Lemma uw_tq : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> tq s s'.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply mbind_ret_inv_t in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> tq s s1).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. apply tq_refl.
    - unfold sbind in E1. apply mbind_ret_inv_t in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; tq_t| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). apply (tq_trans s s1 s' H1). cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : tq s1 s2) by (subst s2; destruct (is_wsize s1 =? 0); tq_t).
  clearbody s2. apply (tq_trans s1 s2 s' H2).
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; tq_t.
Qed.

(** the leave: the totals, the check, updatewindow; mode MEM when the window cannot be had *)
Lemma ileave_tq : forall St (hooks : zhooks St) flush w g s' zr g',
  inf_leave_h hooks flush w g = Prog.MRet ((s', zr), g') -> tq (w_s w) s'.
Proof.
  intros St hooks flush w g s' zr g' E. unfold inf_leave_h, RESTORE in E. cbv zeta in E.
  match type of E with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota in E.
  all: unfold sbind in E; apply mbind_ret_inv_t in E; destruct E as ([so g1] & E1 & E2); cbv beta in E2; cbn [fst snd] in E2.
  all: destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _.
  all: match type of E1 with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: first [ apply uw_tq in E1; refine (tq_trans _ _ _ _ E1); tq_t
             | unfold sret in E1; injection E1 as <- _; tq_t
             | tq_t ].
Qed.

(** TABS through inflate_hm under any hooks, with no premise on the call *)
Theorem inflate_hm_tabs : forall iv {St} (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') -> TABS s -> TABS s'.
Proof.
  intros iv St hooks s zc flush hd g s' zr hd' g' E H. unfold inflate_hm in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; exact H|].
  cbv zeta in E.
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s) in E.
  assert (L1 : TABS s1).
  { subst s1. destruct (is_mode s =? TYPE); [| exact H]. apply (tabs_tq s); [tq_t| exact H]. }
  clearbody s1.
  match type of E with context [inf_loop_h ?iv0 ?fl ?x] =>
    pose proof (loop_h_tabs iv0 fl (fst x) (snd x) L1) as K; cbn [fst snd] in K;
    destruct (inf_loop_h iv0 fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in K.
  destruct stop; cbv beta iota in E.
  all: first [ unfold sret in E; injection E as <- _ _ _; exact K
             | unfold sbind in E; apply mbind_ret_inv_t in E; destruct E as ([[s2 zr2] g2] & E2 & E3);
               cbv beta in E3; cbn [fst snd] in E3; unfold sret in E3; injection E3 as <- _ _ _;
               exact (tabs_tq _ _ (ileave_tq _ _ _ _ _ _ _ _ E2) K) ].
Qed.

(** ** inflateSetDictionary: updatewindow, then havedict; mode MEM when the window cannot be had *)
Lemma setdict_tq : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> tq s s'.
Proof.
  intros St hooks s zc dict g s' zr g' E. unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then sret _ else _] => destruct b end).
  all: try (unfold sret in E; injection E as <- _ _; apply tq_refl).
  unfold sbind in E. apply mbind_ret_inv_t in E. destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _; [| tq_t].
  refine (tq_trans _ _ _ (uw_tq _ _ _ _ _ _ _ _ _ E1) _). tq_t.
Qed.
Theorem setdict_tabs : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> TABS s -> TABS s'.
Proof. intros St hooks s zc dict g s' zr g' E. exact (tabs_tq _ _ (setdict_tq _ _ _ _ _ _ _ _ _ E)). Qed.

(** ** inflateCopy (the 1.4 row), as a run: the copy is the source with its own blocks and window *)
Lemma copy14_tq : forall St (hooks : zhooks St) s g dd rc g',
  Api14.inflateCopy14_m hooks s g = Prog.MRet ((Some dd, rc), g') -> tq s dd.
Proof.
  intros St hooks s g dd rc g' E. unfold Api14.inflateCopy14_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; congruence|].
  unfold sbind in E. apply mbind_ret_inv_t in E. destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gb]|]; [| unfold sret in E; congruence].
  destruct (is_window_blk s).
  - unfold sbind in E. apply mbind_ret_inv_t in E. destruct E as ([r2 g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
    destruct r2 as [[wb gw]|].
    + unfold sret in E. injection E as <- _ _. tq_t.
    + unfold sbind in E. apply mbind_ret_inv_t in E. destruct E as (u & _ & E). cbv beta in E. unfold sret in E. congruence.
  - unfold sret in E. injection E as <- _ _. tq_t.
Qed.
Theorem copy14_tabs : forall St (hooks : zhooks St) s g dd rc g',
  Api14.inflateCopy14_m hooks s g = Prog.MRet ((Some dd, rc), g') -> TABS s -> TABS dd.
Proof. intros St hooks s g dd rc g' E. exact (tabs_tq _ _ (copy14_tq _ _ _ _ _ _ _ E)). Qed.

(** ** inflateSync (zlib 1.4): the search's first half sets mode SYNC and writes hold, bits, have; a full match runs
    the hooked reset and then sets flags, wrap, wbits (and frees the window), mode TYPE *)
Lemma drain_tq : forall f t acc, tq t (fst (sync_drain f t acc)).
Proof.
  induction f as [|f IH]; intros t acc; cbn [sync_drain]; [apply tq_refl|].
  destruct (8 <=? is_bits t); [| apply tq_refl].
  cbv zeta.
  match goal with |- context [sync_drain f ?t1 ?a1] => refine (tq_trans _ _ _ _ (IH t1 a1)) end. tq_t.
Qed.
Lemma sync_pre_tq : forall s, tq s (sync_pre s).
Proof.
  intros s. unfold sync_pre. destruct (negb (is_mode s =? SYNC)); [| apply tq_refl].
  cbv zeta.
  match goal with |- context [sync_drain ?f ?t []] =>
    pose proof (drain_tq f t []) as A; destruct (sync_drain f t []) as [d buf] eqn:ED end.
  rewrite ?ED in A. cbn [fst] in A.
  match goal with |- context [syncsearch ?h buf] => destruct (syncsearch h buf) as [g1 n1] end.
  refine (tq_trans _ _ _ _ (tq_trans _ _ _ A _)); tq_t.
Qed.

Theorem sync14_tabs : forall iv St (hooks : zhooks St) s zc st s' r st',
  V14.inflateSync_m iv hooks s zc st = Prog.MRet ((s', r), st') -> TABS s -> TABS s'.
Proof.
  intros iv St hooks s zc st s' r st' E T.
  destruct (InflateCarrier14.sync14_cases iv St hooks s zc st s' r st' E) as [->|(SC & g & Eg & K)]; [exact T|].
  assert (TP : forall h, TABS (iset_have (sync_pre s) h)).
  { intros h. apply (tabs_tq s); [| exact T]. refine (tq_trans _ _ _ (sync_pre_tq s) _). tq_t. }
  destruct K as [->|(z2 & s3 & z3 & rc3 & st3 & w & X & ER & _ & HX & ->)]; [exact (TP g)|].
  pose proof (resetH_tabs _ _ _ _ _ _ _ _ _ _ ER (TP g)) as T3.
  apply (tabs_tq s3); [| exact T3].
  destruct HX as [(_ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; tq_t.
Qed.
