(*        (          ; "U-MODEL row 02",             's order of       ; the text is the     's to lay): the inflate
   state's two table pointers are on the same side of codes[]: lencode is dynamic (CDyn _) exactly when distcode is.
   WHY: the UNPATCHED inflateCopy (zlib 1.4 inflate.c l.1381, without local patch 02) moves distcode under lencode's
   range test. With lencode in codes[] and distcode on a static table it subtracts pointers into two objects: the
   UBSan build stops on a trap there and the plain build stores a wrong pointer (the 1.3.1 "class A" state). With both
   on the same side the unpatched code is the patched code (DU/Zi/ZiCopyU.issued_eq_02).
   WHAT zlib 1.4 CHANGED: LENLENS sets lencode AND distcode to codes (InflateArms.arm_LENLENS, its [14] line; 1.3.1 set
   lencode alone); inflate_fixed sets both static tables (fixedtables); the resets set both to codes.
   THE INVARIANT IS NOT "same side" ALONE: CODELENS's first table store writes lencode := codes and leaves distcode,
   so from a state with static tables in mode CODELENS it would break. No such state is reachable (only LENLENS sets
   mode CODELENS, after it made both dynamic), and the invariant says so:
     TABS s := tab_same s /\ (is_mode s = CODELENS -> tab_dyn s).
   It is TN (same side, mode not CODELENS) or TD (both dynamic). Every arm but TABLE / LENLENS / CODELENS keeps TN;
   CODELENS and what it falls into keep TD; LENLENS and TABLE go from TN to TABS through LENLENS's store.
   PROVED HERE (model level; InflateWbFrame's kp pattern and InflateLxsFrame's hp): the three stores, every arm, the
   dispatch, the loop (inf_loop), inflateResetKeep, inflateReset, and the state shape inflateCopy14_m returns.
   NOT here: the calls in the hooks monad (inflateReset2, inflateInit2_m, inflateCopy14_m as an SM run,
   inflateSync, the hooked inflateResetH) and inflate_p's leave (updatewindow, the totals): none stores a table
   pointer by my reading, but that is not proved in this text. No Admitted, no Axiom. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  HarnessFacts InflatePHead InflateCall InflateWbFrame InflateLxsFrame.
Local Open Scope Z_scope.

(** ** The predicates *)
Definition cdyn (p : codeptr) : bool := match p with CDyn _ => true | _ => false end.
Definition tab_same (s : inflate_state) : Prop := cdyn (is_lencode s) = cdyn (is_distcode s).
Definition tab_dyn (s : inflate_state) : Prop := cdyn (is_lencode s) = true /\ cdyn (is_distcode s) = true.
(** same side, outside CODELENS *)
Definition TN (s : inflate_state) : Prop := tab_same s /\ is_mode s <> CODELENS.
(** both dynamic, in any mode *)
Definition TD (s : inflate_state) : Prop := tab_dyn s.
(** THE INVARIANT *)
Definition TABS (s : inflate_state) : Prop := tab_same s /\ (is_mode s = CODELENS -> tab_dyn s).

Lemma tabs_of_tn : forall s, TN s -> TABS s.
Proof. intros s [S N]. split; [exact S| intros E; exfalso; exact (N E)]. Qed.
Lemma tabs_of_td : forall s, TD s -> TABS s.
Proof. intros s [L D]. split; [unfold tab_same; rewrite L, D; reflexivity| intros _; split; assumption]. Qed.
Lemma tabs_cases : forall s, TABS s -> TN s \/ TD s.
Proof.
  intros s [S C]. destruct (Z.eq_dec (is_mode s) CODELENS) as [E|N]; [right; exact (C E)| left; split; assumption].
Qed.
Lemma tabs_same : forall s, TABS s -> cdyn (is_lencode s) = cdyn (is_distcode s).
Proof. intros s [S _]. exact S. Qed.

(** a state with the same two pointers and the same mode *)
Lemma TABS_fields : forall s t, is_lencode t = is_lencode s -> is_distcode t = is_distcode s -> is_mode t = is_mode s ->
  TABS s -> TABS t.
Proof. intros s t E1 E2 E3 H. unfold TABS, tab_same, tab_dyn in *. rewrite E1, E2, E3. exact H. Qed.

(** ** The three stores *)
(** inflate_fixed: both static *)
Lemma fixedtables_same : forall s, tab_same (fixedtables s).
Proof. intros s. reflexivity. Qed.
(** LENLENS's store (zlib 1.4): lencode := distcode := codes *)
Lemma lenlens_store_dyn : forall s tbl next lenbits work,
  tab_dyn (iset_work (iset_lenbits (iset_next (iset_lencode (iset_distcode (iset_codes s tbl) (CDyn 0)) (CDyn 0)) next) lenbits) work).
Proof. intros. split; reflexivity. Qed.
(** CODELENS's two stores keep "both dynamic" *)
Lemma codelens_store1_dyn : forall s tbl next lenbits work, tab_dyn s ->
  tab_dyn (iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work).
Proof. intros s tbl next lenbits work [_ D]. split; [reflexivity| exact D]. Qed.
Lemma codelens_store2_dyn : forall s tbl o next distbits work, tab_dyn s ->
  tab_dyn (iset_work (iset_distbits (iset_next (iset_distcode (iset_codes s tbl) (CDyn o)) next) distbits) work).
Proof. intros s tbl o next distbits work [L _]. split; [exact L| reflexivity]. Qed.

(** ** The steps *)
Ltac tcb := cbn [cdyn is_mode is_lencode is_distcode iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax
  iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits
  iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist
  iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits].

(** close TN of a setter state: the pointers unchanged or both static (fixedtables), the mode unchanged or a constant
    other than CODELENS *)
Ltac tn_close Hs :=
  let H1 := fresh "H1" in let H2 := fresh "H2" in
  destruct Hs as [H1 H2]; unfold TN, tab_same, fixedtables; tcb;
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  (split; [ first [exact H1 | reflexivity] | first [exact H2 | mconst; lia] ]).
Ltac tn_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  tn_close Hs.
(** close TD of a setter state: each pointer unchanged or set to a dynamic one *)
Ltac td_close Hs :=
  let H1 := fresh "H1" in let H2 := fresh "H2" in
  destruct Hs as [H1 H2]; unfold TD, tab_dyn; tcb;
  split; first [exact H1 | exact H2 | reflexivity].
Ltac td_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  td_close Hs.

(** inflate_fast stores neither pointer *)
Lemma fast_tabs : forall w, is_lencode (w_s (inflate_fast w)) = is_lencode (w_s w)
  /\ is_distcode (w_s (inflate_fast w)) = is_distcode (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; split; reflexivity.
Qed.

Lemma kp_crc_input_tn : forall n, kp TN (crc_input n). Proof. intros n [s c r] H. exact H. Qed.
Lemma kp_crc_input_td : forall n, kp TD (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

Lemma kp_fast_tn : kp TN (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w Hw.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  destruct (fast_tabs (RESTORE w)) as (F1 & F2).
  assert (HR : TN (w_s (RESTORE w))) by (destruct w as [s c r]; exact Hw).
  destruct HR as [S N]. split.
  - unfold tab_same in *. rewrite F1, F2. exact S.
  - destruct (fast_mode_lx (RESTORE w)) as [E|[E|E]]; rewrite E; [exact N| mconst; lia| mconst; lia].
Qed.
Lemma kp_fast_td : kp TD (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w Hw.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  destruct (fast_tabs (RESTORE w)) as (F1 & F2).
  assert (HR : TD (w_s (RESTORE w))) by (destruct w as [s c r]; exact Hw).
  unfold TD, tab_dyn in *. rewrite F1, F2. exact HR.
Qed.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac tk :=
    first [assumption | tk0]
  with tk0 :=
    cbv zeta;   (* a plain `let x := v in ..` in front of a step (HEAD's `let len := ..`) hides the step's head *)
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; tk
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; tk
    | |- kp _ (abind _ _) => apply kp_bind; [tk| intros ?; tk]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; intros ?; tk
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; tk
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; tk
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp TN (us _) => apply kp_us; tn_us
    | |- kp TD (us _) => apply kp_us; td_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp TN (crc_input _) => apply kp_crc_input_tn
    | |- kp TD (crc_input _) => apply kp_crc_input_td
    | |- kp TN (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_tn
    | |- kp TD (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_td
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | tn_close Hw | td_close Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat;
                    tk
    | |- kp _ _ => progress cbv zeta; tk
    end.

  Lemma kp_lenlens_while1_tn : forall k, kp TN (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; tk. Qed.
  Lemma kp_lenlens_while2_tn : forall k, kp TN (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; tk. Qed.
  Lemma kp_codelens_body_tn : kp TN codelens_body.
  Proof. unfold codelens_body. tk. Qed.
  Lemma kp_codelens_while_tn : forall k, kp TN (codelens_while k).
  Proof. pose proof kp_codelens_body_tn. induction k as [|k IH]; cbn [codelens_while]; tk. Qed.
  Lemma kp_codelens_body_td : kp TD codelens_body.
  Proof. unfold codelens_body. tk. Qed.
  Lemma kp_codelens_while_td : forall k, kp TD (codelens_while k).
  Proof. pose proof kp_codelens_body_td. induction k as [|k IH]; cbn [codelens_while]; tk. Qed.

  Ltac arms_unfold := unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC,
    name_like, arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS,
    arm_CODELENS, arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
    arm_BAD, arm_MEM, arm_SYNC.
  Ltac arm_tk := pose proof (kp_codelens_while_tn 321); pose proof (kp_codelens_while_td 321); arms_unfold; tk.

  (** every arm but TABLE / LENLENS / CODELENS keeps TN (TYPEDO's inflate_fixed store among them) *)
  Lemma kp_HEAD_tn : kp TN (arm_HEAD iv). Proof. arm_tk. Qed.
  Lemma kp_FLAGS_tn : kp TN arm_FLAGS. Proof. arm_tk. Qed.
  Lemma kp_TIME_tn : kp TN arm_TIME. Proof. arm_tk. Qed.
  Lemma kp_OS_tn : kp TN arm_OS. Proof. arm_tk. Qed.
  Lemma kp_EXLEN_tn : kp TN arm_EXLEN. Proof. arm_tk. Qed.
  Lemma kp_EXTRA_tn : kp TN arm_EXTRA. Proof. arm_tk. Qed.
  Lemma kp_NAME_tn : kp TN arm_NAME. Proof. arm_tk. Qed.
  Lemma kp_COMMENT_tn : kp TN arm_COMMENT. Proof. arm_tk. Qed.
  Lemma kp_HCRC_tn : kp TN arm_HCRC. Proof. arm_tk. Qed.
  Lemma kp_DICTID_tn : kp TN (arm_DICTID iv flush). Proof. arm_tk. Qed.
  Lemma kp_DICT_tn : kp TN (arm_DICT iv flush). Proof. arm_tk. Qed.
  Lemma kp_TYPE_tn : kp TN (arm_TYPE iv flush). Proof. arm_tk. Qed.
  Lemma kp_TYPEDO_tn : kp TN (arm_TYPEDO iv flush). Proof. arm_tk. Qed.
  Lemma kp_STORED_tn : kp TN (arm_STORED iv flush). Proof. arm_tk. Qed.
  Lemma kp_COPY__tn : kp TN arm_COPY_. Proof. arm_tk. Qed.
  Lemma kp_COPY_tn : kp TN arm_COPY. Proof. arm_tk. Qed.
  Lemma kp_LEN__tn : kp TN (arm_LEN_ iv). Proof. arm_tk. Qed.
  Lemma kp_LEN_tn : kp TN (arm_LEN iv). Proof. arm_tk. Qed.
  Lemma kp_LENEXT_tn : kp TN (arm_LENEXT iv). Proof. arm_tk. Qed.
  Lemma kp_DIST_tn : kp TN (arm_DIST iv). Proof. arm_tk. Qed.
  Lemma kp_DISTEXT_tn : kp TN (arm_DISTEXT iv). Proof. arm_tk. Qed.
  Lemma kp_MATCH_tn : kp TN (arm_MATCH iv). Proof. arm_tk. Qed.
  Lemma kp_LIT_tn : kp TN arm_LIT. Proof. arm_tk. Qed.
  Lemma kp_CHECK_tn : kp TN arm_CHECK. Proof. arm_tk. Qed.
  Lemma kp_LENGTH_tn : kp TN arm_LENGTH. Proof. arm_tk. Qed.
  Lemma kp_DONE_tn : kp TN arm_DONE. Proof. arm_tk. Qed.
  Lemma kp_BAD_tn : kp TN arm_BAD. Proof. arm_tk. Qed.
  Lemma kp_MEM_tn : kp TN arm_MEM. Proof. arm_tk. Qed.
  Lemma kp_SYNC_tn : kp TN arm_SYNC. Proof. arm_tk. Qed.

  (** CODELENS (and LEN_ / LEN, which it falls into) keeps "both dynamic": its two stores, codelens_store1 / 2 *)
  Lemma kp_CODELENS_td : kp TD (arm_CODELENS iv flush). Proof. arm_tk. Qed.

  (** LENLENS: TN up to its store, which makes both dynamic; then CODELENS *)
  Lemma hp_LENLENS : hp TN TABS (arm_LENLENS iv flush).
  Proof.
    unfold arm_LENLENS.
    apply (hp_bind TN TN TABS); [apply hp_kp; [apply kp_lenlens_while1_tn| intros s H; exact H]| intros _| exact tabs_of_tn].
    apply (hp_bind TN TN TABS); [apply hp_kp; [apply kp_lenlens_while2_tn| intros s H; exact H]| intros _| exact tabs_of_tn].
    apply hp_gs. intros s0 _. cbv zeta.
    match goal with |- hp _ _ (match ?e with pair _ _ => _ end) => destruct e as [[[[ret tbl] next] lenbits] work] end.
    apply (hp_bind (fun t => TN t /\ t = s0) TD TABS); [| intros _| exact tabs_of_td].
    - apply hp_us. intros s _. unfold TD. apply lenlens_store_dyn.
    - apply hp_kp; [| exact tabs_of_td].
      pose proof kp_CODELENS_td. unfold go_bad, set_msg, set_mode. tk.
  Qed.

  (** TABLE: TN, then LENLENS *)
  Lemma hp_TABLE : hp TN TABS (arm_TABLE iv flush).
  Proof.
    assert (K : forall {A B} (m : AM A) (k : A -> AM B), kp TN m -> (forall a, hp TN TABS (k a)) -> hp TN TABS (abind m k)).
    { intros A B m k Km Hk. apply (hp_bind TN TN TABS); [apply hp_kp; [exact Km| intros s H; exact H]| exact Hk| exact tabs_of_tn]. }
    unfold arm_TABLE.
    apply K; [tk| intros _].
    apply K; [tk| intros v1]. apply K; [tk| intros _]. apply K; [tk| intros _].
    apply K; [tk| intros v2]. apply K; [tk| intros _]. apply K; [tk| intros _].
    apply K; [tk| intros v3]. apply K; [tk| intros _]. apply K; [tk| intros _].
    apply hp_gs. intros s0 _.
    apply (hp_weaken TN TABS _ (fun t => TN t /\ t = s0)); [intros t [H _]; exact H|].
    apply hp_ifd; intros _.
    - apply hp_kp; [tk| exact tabs_of_tn].
    - apply K; [tk| intros _]. apply K; [tk| intros _]. exact hp_LENLENS.
  Qed.

  (** ** The dispatch keeps the invariant *)
  Ltac dsp_tn E :=
    apply (hp_weaken TN TABS);
    [ let t := fresh "t" in let T := fresh "T" in intros t [T ->]; split; [exact (proj1 T)| rewrite E; mconst; lia]
    | apply hp_kp; [| exact tabs_of_tn] ].

  Lemma kp_dispatch_tabs : kp TABS (dispatch iv flush).
  Proof.
    enough (G : hp TABS TABS (dispatch iv flush)) by (intros w Hw; exact (G w Hw)).
    unfold dispatch. apply hp_gs. intros s0 T0. cbv zeta.
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_HEAD_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_FLAGS_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_TIME_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_OS_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_EXLEN_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_EXTRA_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_NAME_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_COMMENT_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_HCRC_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_DICTID_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_DICT_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_TYPE_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_TYPEDO_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_STORED_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_COPY__tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_COPY_tn| clear E].
    apply hp_ifd; intros E.
    { (* TABLE *)
      apply Z.eqb_eq in E. apply (hp_weaken TN TABS); [| exact hp_TABLE].
      intros t [T ->]. split; [exact (proj1 T)| rewrite E; mconst; lia]. }
    clear E. apply hp_ifd; intros E.
    { (* LENLENS *)
      apply Z.eqb_eq in E. apply (hp_weaken TN TABS); [| exact hp_LENLENS].
      intros t [T ->]. split; [exact (proj1 T)| rewrite E; mconst; lia]. }
    clear E. apply hp_ifd; intros E.
    { (* CODELENS: the invariant's second half gives "both dynamic" *)
      apply Z.eqb_eq in E. apply (hp_weaken TD TABS); [| apply hp_kp; [apply kp_CODELENS_td| exact tabs_of_td]].
      intros t [T ->]. exact (proj2 T E). }
    clear E.
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_LEN__tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_LEN_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_LENEXT_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_DIST_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_DISTEXT_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_MATCH_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_LIT_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_CHECK_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_LENGTH_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_DONE_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_BAD_tn| clear E].
    apply hp_ifd; intros E; [apply Z.eqb_eq in E; dsp_tn E; apply kp_MEM_tn| clear E].
    (* SYNC (and any mode beyond): a return, the state untouched *)
    apply hp_kp; [apply kp_return| intros t [T _]; exact T].
  Qed.

  (** ** The loop keeps the invariant *)
  Theorem inf_loop_tabs : forall w, TABS (w_s w) -> TABS (w_s (snd (inf_loop iv flush w))).
  Proof.
    intros w Hw. unfold inf_loop.
    apply (iterZ_inv (fun w => TABS (w_s w)) (fun p => TABS (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
    intros a Ha. pose proof (kp_dispatch_tabs a Ha) as X.
    destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
  Qed.

  (** ** The resets: both pointers := codes *)
  Lemma resetkeep_tabs : forall s z, TABS s -> TABS (fst (fst (inflateResetKeep iv s z))).
  Proof.
    intros s z T. unfold inflateResetKeep. destruct (inflateStateCheck s); [exact T|].
    cbv zeta. cbn [fst]. unfold auxp. apply tabs_of_td.
    destruct (iv_aux iv); split; reflexivity.
  Qed.
  Lemma reset_tabs : forall s z, TABS s -> TABS (fst (fst (inflateReset iv s z))).
  Proof.
    intros s z T. unfold inflateReset. destruct (inflateStateCheck s); [exact T|].
    cbv zeta. apply resetkeep_tabs. apply (TABS_fields s); [reflexivity ..| exact T].
  Qed.
End Arms.

(** ** inflateCopy14_m's result state: the source with its own block, window block and window (Api14 l.260 .. 261) *)
Lemma copy_shape_tabs : forall s b wb w, TABS s -> TABS (iset_window (iset_window_blk (iset_self_blk s b) wb) w).
Proof. intros s b wb w T. apply (TABS_fields s); [reflexivity ..| exact T]. Qed.
