(* pc-inflate            (CAR v3,                    ): one inflate call keeps LXN, the part of the carrier's LXSw a
   state-only keep-walk carries (wrap, wbits, flags, havedict and FLAGS clauses; LXSw adds bk_ok). Only HEAD writes wbits
   and flags (0), only FLAGS writes flags (swrap32 hold, under a gzip wrap), and no arm writes wrap or havedict. Every
   other step keeps PH (8 <= wbits <= 23, flags in a mode-free case), which carries LXN across any mode change but
   FLAGS's. InflateWbFrame's kp pattern, with a predicate for the arms after the header (LXP = LXN /\ PH), one for
   FLAGS's chain (LXG = LXP /\ a gzip wrap), and HEAD by hand. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  HarnessFacts InflatePHead InflateCall InflateWbFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge.
Local Open Scope Z_scope.

Definition GZW (w : Z) : Prop := w = 2 \/ w = 3 \/ w = 6 \/ w = 7.
(** LXSw (InflateCarDef) without its bk_ok clause *)
Definition LXN (s : inflate_state) : Prop :=
  (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
  /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = SYNC)) \/ 8 <= is_wbits s <= 23)
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = SYNC)) \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
  /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
(** after the header: wbits set, flags in a mode-free case *)
Definition PH (s : inflate_state) : Prop :=
  8 <= is_wbits s <= 23
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31)).
Definition LXP (s : inflate_state) : Prop := LXN s /\ PH s.
Definition LXG (s : inflate_state) : Prop := LXP s /\ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).

Lemma lxp_of_lxn : forall s, LXN s -> is_mode s <> HEAD -> is_mode s <> BAD -> is_mode s <> SYNC -> LXP s.
Proof.
  intros s L N1 N2 N3. split; [exact L|]. destruct L as (_ & Hb & Hf & _).
  split.
  - destruct Hb as [(_ & [X|[X|X]])|X]; [exfalso; exact (N1 X)| exfalso; exact (N2 X)| exfalso; exact (N3 X)| exact X].
  - destruct Hf as [X|[(_ & [Y|[Y|Y]])|[X|X]]];
      [left; exact X| exfalso; exact (N1 Y)| exfalso; exact (N2 Y)| exfalso; exact (N3 Y)| right; left; exact X| right; right; exact X].
Qed.

Ltac cbl := cbn [is_mode is_wbits is_wrap is_flags is_havedict iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax
  iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits
  iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist
  iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits].

Ltac mconst := unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY,
  TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in *.

(** close LXP of a setter state from LXP of the old one: wrap / havedict unchanged, wbits / flags from PH, any new mode
    but FLAGS *)
Ltac lxp_close Hs :=
  let Hw := fresh "Hw" in let Hb := fresh "Hb" in let Hf := fresh "Hf" in let Hd := fresh "Hd" in
  let HF := fresh "HF" in let Pb := fresh "Pb" in let Pf := fresh "Pf" in
  destruct Hs as ((Hw & Hb & Hf & Hd & HF) & (Pb & Pf)); unfold LXP, LXN, PH; cbl;
  refine (conj (conj Hw (conj _ (conj _ (conj Hd _)))) (conj Pb Pf));
  [ first [exact Hb | right; exact Pb]
  | first [exact Hf | let X := fresh "X" in destruct Pf as [X|[X|X]];
                      [left; exact X| right; right; left; exact X| right; right; right; exact X]]
  | first [exact HF | let X := fresh "X" in intros X; exfalso; mconst; lia] ].

Ltac lxp_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  lxp_close Hs.

(** inflate_fast stops in TYPE or BAD, or where it started (InflateTot.fast_mode's proof) *)
Lemma fast_mode_lx : forall w,
  is_mode (w_s (inflate_fast w)) = is_mode (w_s w) \/ is_mode (w_s (inflate_fast w)) = TYPE
  \/ is_mode (w_s (inflate_fast w)) = BAD.
Proof.
  intros [s c r]. unfold inflate_fast. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f0 mm] eqn:EI.
  assert (INV : mm = None \/ exists mode msg, mm = Some (mode, msg) /\ (mode = TYPE \/ mode = BAD)).
  { change mm with (snd (f0, mm)). rewrite <- EI. apply InflateHmBridge.iterZ_inv.
    - intros a. left. reflexivity.
    - intros a b E. destruct (fast_trip _ _ a) as [f'|f' mode msg] eqn:F.
      + destruct (_ && _); [discriminate| injection E as <-; left; reflexivity].
      + injection E as <-. right. exists mode, msg. split; [reflexivity|]. unfold fast_trip in F.
        eapply InflateHmBridge.dolen_brk. exact F. }
  destruct INV as [->|(mode & msg & -> & [->| ->])].
  - left. reflexivity.
  - right; left. destruct msg; reflexivity.
  - right; right. destruct msg; reflexivity.
Qed.

Lemma fast_fields : forall w, is_wrap (w_s (inflate_fast w)) = is_wrap (w_s w) /\ is_wbits (w_s (inflate_fast w)) = is_wbits (w_s w)
  /\ is_flags (w_s (inflate_fast w)) = is_flags (w_s w) /\ is_havedict (w_s (inflate_fast w)) = is_havedict (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; repeat split; reflexivity.
Qed.

Section P.
  Variable P : inflate_state -> Prop.
  (** a P that only reads wrap, wbits, flags, havedict and the mode, with every mode but FLAGS allowed after any step *)
  Hypothesis P_mode : forall s m, P s -> m <> FLAGS -> P (iset_mode s m).
  Hypothesis P_fields : forall s t, is_wrap t = is_wrap s -> is_wbits t = is_wbits s -> is_flags t = is_flags s ->
    is_havedict t = is_havedict s -> is_mode t = is_mode s -> P s -> P t.
  Lemma kp_fast_P : kp P (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    apply kp_amodify. intros w Hw.
    change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
    destruct (fast_fields (RESTORE w)) as (F1 & F2 & F3 & F4).
    assert (HR : P (w_s (RESTORE w))) by (destruct w as [s c r]; apply (P_fields s); try reflexivity; exact Hw).
    destruct (fast_mode_lx (RESTORE w)) as [E|[E|E]].
    - exact (P_fields _ _ F1 F2 F3 F4 E HR).
    - apply (P_fields (iset_mode (w_s (RESTORE w)) TYPE)); cbl; try assumption.
      apply P_mode; [exact HR| mconst; lia].
    - apply (P_fields (iset_mode (w_s (RESTORE w)) BAD)); cbl; try assumption.
      apply P_mode; [exact HR| mconst; lia].
  Qed.
End P.

Lemma LXP_mode : forall s m, LXP s -> m <> FLAGS -> LXP (iset_mode s m).
Proof.
  intros s m Hs N. destruct Hs as ((Hw & Hb & Hf & Hd & HF) & (Pb & Pf)). unfold LXP, LXN, PH. cbl.
  refine (conj (conj Hw (conj (or_intror Pb) (conj _ (conj Hd _)))) (conj Pb Pf)).
  - destruct Pf as [X|[X|X]]; [left; exact X| right; right; left; exact X| right; right; right; exact X].
  - intros X. exfalso. exact (N X).
Qed.
Lemma LXP_fields : forall s t, is_wrap t = is_wrap s -> is_wbits t = is_wbits s -> is_flags t = is_flags s ->
  is_havedict t = is_havedict s -> is_mode t = is_mode s -> LXP s -> LXP t.
Proof. intros s t E1 E2 E3 E4 E5 H. unfold LXP, LXN, PH in *. rewrite E1, E2, E3, E4, E5. exact H. Qed.
Lemma LXG_mode : forall s m, LXG s -> m <> FLAGS -> LXG (iset_mode s m).
Proof. intros s m [H G] N. split; [exact (LXP_mode s m H N)| exact G]. Qed.
Lemma LXG_fields : forall s t, is_wrap t = is_wrap s -> is_wbits t = is_wbits s -> is_flags t = is_flags s ->
  is_havedict t = is_havedict s -> is_mode t = is_mode s -> LXG s -> LXG t.
Proof. intros s t E1 E2 E3 E4 E5 [H G]. split; [exact (LXP_fields s t E1 E2 E3 E4 E5 H)| rewrite E1; exact G]. Qed.

(** LXG's step: as LXP's, plus FLAGS's flags write (a gzip wrap, swrap32's range) *)
Ltac lxg_close Hs :=
  let H := fresh "H" in let G := fresh "G" in destruct Hs as [H G];
  let Hw := fresh "Hw" in let Hb := fresh "Hb" in let Hf := fresh "Hf" in let Hd := fresh "Hd" in
  let HF := fresh "HF" in let Pb := fresh "Pb" in let Pf := fresh "Pf" in
  destruct H as ((Hw & Hb & Hf & Hd & HF) & (Pb & Pf)); unfold LXG, LXP, LXN, PH; cbl;
  refine (conj (conj (conj Hw (conj _ (conj _ (conj Hd _)))) (conj Pb _)) G);
  [ first [exact Hb | right; exact Pb]
  | first [exact Hf | let X := fresh "X" in destruct Pf as [X|[X|X]];
                      [left; exact X| right; right; left; exact X| right; right; right; exact X]
          | right; right; right; split; [exact G| apply swrap32_range]]
  | first [exact HF | intros _; exact G | let X := fresh "X" in intros X; exfalso; mconst; lia]
  | first [exact Pf | right; right; split; [exact G| apply swrap32_range]] ].
Ltac lxg_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  lxg_close Hs.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.
  Hypothesis H16 : iv_16 iv = true.

  Lemma kp_crc_input_lxp : forall n, kp LXP (crc_input n). Proof. intros n [s c r] H. exact H. Qed.
  Lemma kp_crc_input_lxg : forall n, kp LXG (crc_input n). Proof. intros n [s c r] H. exact H. Qed.
  Lemma kp_fast_lxp : kp LXP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof. exact (kp_fast_P LXP LXP_mode LXP_fields). Qed.
  Lemma kp_fast_lxg : kp LXG (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof. exact (kp_fast_P LXG LXG_mode LXG_fields). Qed.

  Ltac kp_t :=
    first [assumption | kp_t0]
  with kp_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp_t
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp_t| intros ?; kp_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E;
                                       first [rewrite H16 in E; discriminate E | kp_t]
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp LXP (us _) => apply kp_us; lxp_us
    | |- kp LXG (us _) => apply kp_us; lxg_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp LXP (crc_input _) => apply kp_crc_input_lxp
    | |- kp LXG (crc_input _) => apply kp_crc_input_lxg
    | |- kp LXP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_lxp
    | |- kp LXG (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_lxg
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | lxp_close Hw | lxg_close Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat;
                    kp_t
    | |- kp _ _ => progress cbv zeta; kp_t
    end.

  Lemma kp_lenlens_while1_lx : forall k, kp LXP (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp_t. Qed.
  Lemma kp_lenlens_while2_lx : forall k, kp LXP (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp_t. Qed.
  Ltac kp_1 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?
    | |- kp _ (abind aget _) => apply kp_aget; intros ?
    | |- kp _ (abind _ _) => apply kp_bind; [| intros ?]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp LXP (us _) => apply kp_us; lxp_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat
    | |- kp _ _ => progress cbv zeta
    end.
  Lemma kp_codelens_body_lx : kp LXP codelens_body.
  Proof. unfold codelens_body. kp_t. Qed.
  Lemma kp_codelens_while_lx : forall k, kp LXP (codelens_while k).
  Proof. pose proof kp_codelens_body_lx. induction k as [|k IH]; cbn [codelens_while]; kp_t. Qed.

  Ltac arms_unfold := unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC,
    name_like, arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS,
    arm_CODELENS, arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
    arm_BAD, arm_MEM, arm_SYNC.
  Ltac arm_kp := pose proof (kp_lenlens_while1_lx 19); pose proof (kp_lenlens_while2_lx 19);
    pose proof (kp_codelens_while_lx 321); arms_unfold; kp_t.

  (** every arm after the header keeps LXP (FLAGS's flags write is LXG's; HEAD below) *)
  Lemma kp_TIME_lx : kp LXP arm_TIME. Proof. arm_kp. Qed.
  Lemma kp_OS_lx : kp LXP arm_OS. Proof. arm_kp. Qed.
  Lemma kp_EXLEN_lx : kp LXP arm_EXLEN. Proof. arm_kp. Qed.
  Lemma kp_EXTRA_lx : kp LXP arm_EXTRA. Proof. arm_kp. Qed.
  Lemma kp_NAME_lx : kp LXP arm_NAME. Proof. arm_kp. Qed.
  Lemma kp_COMMENT_lx : kp LXP arm_COMMENT. Proof. arm_kp. Qed.
  Lemma kp_HCRC_lx : kp LXP arm_HCRC. Proof. arm_kp. Qed.
  Lemma kp_DICTID_lx : kp LXP (arm_DICTID iv flush). Proof. arm_kp. Qed.
  Lemma kp_DICT_lx : kp LXP (arm_DICT iv flush). Proof. arm_kp. Qed.
  Lemma kp_TYPE_lx : kp LXP (arm_TYPE iv flush). Proof. arm_kp. Qed.
  Lemma kp_TYPEDO_lx : kp LXP (arm_TYPEDO iv flush). Proof. arm_kp. Qed.
  Lemma kp_STORED_lx : kp LXP (arm_STORED iv flush). Proof. arm_kp. Qed.
  Lemma kp_COPY__lx : kp LXP arm_COPY_. Proof. arm_kp. Qed.
  Lemma kp_COPY_lx : kp LXP arm_COPY. Proof. arm_kp. Qed.
  Lemma kp_TABLE_lx : kp LXP (arm_TABLE iv flush). Proof. arm_kp. Qed.
  Lemma kp_LENLENS_lx : kp LXP (arm_LENLENS iv flush). Proof. arm_kp. Qed.
  Lemma kp_CODELENS_lx : kp LXP (arm_CODELENS iv flush). Proof. arm_kp. Qed.
  Lemma kp_LEN__lx : kp LXP (arm_LEN_ iv). Proof. arm_kp. Qed.
  Lemma kp_LEN_lx : kp LXP (arm_LEN iv). Proof. arm_kp. Qed.
  Lemma kp_LENEXT_lx : kp LXP (arm_LENEXT iv). Proof. arm_kp. Qed.
  Lemma kp_DIST_lx : kp LXP (arm_DIST iv). Proof. arm_kp. Qed.
  Lemma kp_DISTEXT_lx : kp LXP (arm_DISTEXT iv). Proof. arm_kp. Qed.
  Lemma kp_MATCH_lx : kp LXP (arm_MATCH iv). Proof. arm_kp. Qed.
  Lemma kp_LIT_lx : kp LXP arm_LIT. Proof. arm_kp. Qed.
  Lemma kp_CHECK_lx : kp LXP arm_CHECK. Proof. arm_kp. Qed.
  Lemma kp_LENGTH_lx : kp LXP arm_LENGTH. Proof. arm_kp. Qed.
  Lemma kp_DONE_lx : kp LXP arm_DONE. Proof. arm_kp. Qed.
  (** FLAGS writes flags under the gzip wrap its mode guarantees (LXN's FLAGS clause) *)
  Lemma kp_FLAGS_lx : kp LXG arm_FLAGS. Proof. arms_unfold; kp_t. Qed.
End Arms.

(** ** HEAD by hand: a pre / post walk (hp), since HEAD's mode change needs the wbits / flags it just wrote *)
Definition hp {A} (P Q : inflate_state -> Prop) (m : AM A) : Prop := forall w, P (w_s w) -> rkp Q (m w).
Section Hp.
  Variables P Q R : inflate_state -> Prop.
  Lemma hp_bind : forall {A B} (m : AM A) (k : A -> AM B), hp P Q m -> (forall a, hp Q R (k a)) -> (forall s, Q s -> R s) ->
    hp P R (abind m k).
  Proof.
    intros A B m k Hm Hk QR w H. unfold abind. pose proof (Hm w H) as X.
    destruct (m w) as [a w'|w'|rc w']; cbn [rkp] in X |- *; [apply Hk; exact X| exact (QR _ X)| exact (QR _ X)].
  Qed.
  Lemma hp_kp : forall {A} (m : AM A), kp P m -> (forall s, P s -> Q s) -> hp P Q m.
  Proof.
    intros A m K PQ w H. pose proof (K w H) as X. destruct (m w); cbn [rkp] in X |- *; exact (PQ _ X).
  Qed.
  Lemma hp_us : forall f, (forall s, P s -> Q (f s)) -> hp P Q (us f).
  Proof. intros f Hf [s c r] H. exact (Hf s H). Qed.
  Lemma hp_ifd : forall {A} (b : bool) (m1 m2 : AM A), (b = true -> hp P Q m1) -> (b = false -> hp P Q m2) ->
    hp P Q (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; [apply H1| apply H2]; reflexivity. Qed.
  Lemma hp_gs : forall {B} (k : inflate_state -> AM B),
    (forall s0, P s0 -> hp (fun t => P t /\ t = s0) Q (k s0)) -> hp P Q (abind (gs (fun s => s)) k).
  Proof. intros B k Hk w H. unfold abind, gs. apply (Hk (w_s w) H). split; [exact H| reflexivity]. Qed.
  Lemma hp_gr : forall {A B} (f : iregs -> A) (k : A -> AM B), (forall r, hp P Q (k (f r))) -> hp P Q (abind (gr f) k).
  Proof. intros A B f k Hk w H. unfold abind, gr. apply (Hk (w_r w)). exact H. Qed.
  Lemma hp_weaken : forall {A} (m : AM A) (P' : inflate_state -> Prop), (forall s, P' s -> P s) -> hp P Q m -> hp P' Q m.
  Proof. intros A m P' W H w HP. exact (H w (W _ HP)). Qed.
End Hp.

(** HEAD at mode HEAD: wrap 0 goes to TYPEDO (raw: wbits >= 8 already), the gzip magic to FLAGS (wbits 15 if 0), the zlib
    header to DICTID / TYPE (wbits = the header's size if 0, flags 0); every other exit is a leave or BAD *)
Lemma head_lx : forall iv, iv_16 iv = true ->
  hp (fun s => LXN s /\ is_mode s = HEAD) LXN (arm_HEAD iv).
Proof.
  intros iv H16. unfold arm_HEAD.
  set (PH0 := fun s : inflate_state => LXN s /\ is_mode s = HEAD).
  (* (C) (                 ; the statement is untouched): the local fact `KN : forall {A} (m : AM A), kp PH0 m -> hp
     PH0 LXN m` stood here; no step of the proof used it, and its binder A put a fresh universe level into the proof
     term (the reason the replay kit kept this proof as tactic text). It is dropped. *)
  assert (GB : forall msg Pre, (forall s, Pre s -> LXN s) -> hp Pre LXN (go_bad msg)).
  { intros msg Pre PL. unfold go_bad, set_msg, set_mode. apply (hp_bind Pre Pre LXN).
    - apply hp_kp; [apply kp_uc| intros s H; exact H].
    - intros _. apply hp_us. intros s Hs. pose proof (PL s Hs) as (Hw & Hb & Hf & Hd & HF). unfold LXN. cbl.
      refine (conj Hw (conj _ (conj _ (conj Hd _)))).
      + destruct Hb as [(H0 & _)|H]; [left; split; [exact H0| right; left; reflexivity]| right; exact H].
      + destruct Hf as [H|[(H0 & _)|H]]; [left; exact H| right; left; split; [exact H0| right; left; reflexivity]| right; right; exact H].
      + intros X. exfalso. mconst. lia.
    - exact PL. }
  apply hp_gs. intros s0 [L0 M0].
  apply hp_ifd; intros Ew.
  - (* raw: TYPEDO *)
    unfold set_mode. apply hp_us.
    intros t [[(Hw & Hb & Hf & Hd & HF) _] ->]. apply Z.eqb_eq in Ew. unfold LXN. cbl.
    assert (W8 : 8 <= is_wbits s0) by (destruct Hw as [[[X|X]|(_ & X)]|[X|[X|[X|X]]]]; first [rewrite Ew in X; discriminate X | exact X]).
    refine (conj Hw (conj (or_intror _) (conj _ (conj Hd _)))).
    + destruct Hb as [(H0 & _)|H]; [lia| exact H].
    + destruct Hf as [H|[(H0 & _)|H]]; [left; exact H| right; right; left; split; [exact H0| exact Ew]| right; right; exact H].
    + intros X. exfalso. mconst. lia.
  - apply Z.eqb_neq in Ew.
    set (P1 := fun t : inflate_state => LXN t /\ is_mode t = HEAD /\ t = s0).
    apply (hp_bind _ P1 LXN); [apply hp_kp; [apply kp_NEEDBITS_k| intros t [[H1 H2] H3]; split; [exact H1| split; [exact H2| exact H3]]]| |
                                intros t (H & _); exact H].
    intros _. unfold HOLD. apply hp_gr. intros r.
    apply hp_ifd; intros Eg.
    + (* gzip: wbits 15 if 0, the check, CRC2, INITBITS, FLAGS *)
      apply Bool.andb_true_iff in Eg as [Eg _]. apply Bool.negb_true_iff, Z.eqb_neq in Eg.
      assert (GZ : is_wrap s0 = 2 \/ is_wrap s0 = 3 \/ is_wrap s0 = 6 \/ is_wrap s0 = 7).
      { destruct L0 as (Hw & _). clear - Hw Eg.
        destruct Hw as [[[X|X]|(X & _)]|X]; [rewrite X in Eg; exfalso; apply Eg; reflexivity
                                         | rewrite X in Eg; exfalso; apply Eg; reflexivity
                                         | rewrite X in Eg; exfalso; apply Eg; reflexivity| exact X]. }
      set (P2 := fun t : inflate_state => LXN t /\ is_mode t = HEAD /\ is_wrap t = is_wrap s0 /\ 8 <= is_wbits t <= 23).
      apply (hp_bind _ P2 LXN); [| | intros t (H & _); exact H].
      * apply hp_ifd; intros E0.
        -- apply hp_us. intros t (Lt & Mt & ->). apply Z.eqb_eq in E0.
           destruct Lt as (Hw & Hb & Hf & Hd & HF). unfold P2, LXN. cbl.
           refine (conj (conj _ (conj (or_intror _) (conj Hf (conj Hd HF)))) (conj Mt (conj eq_refl _))).
           ++ destruct Hw as [[X|(X & _)]|X]; [left; left; exact X| left; right; split; [exact X| lia]| right; exact X].
           ++ lia.
           ++ lia.
        -- apply hp_kp; [apply kp_ret|]. intros t (Lt & Mt & ->). apply Z.eqb_neq in E0. unfold P2.
           refine (conj Lt (conj Mt (conj eq_refl _))). destruct Lt as (_ & Hb & _). destruct Hb as [(H0 & _)|H]; [lia| exact H].
      * intros _. apply (hp_bind _ P2 LXN); [apply hp_us; intros t Ht; exact Ht| |
                                            intros t (H & _); exact H].
        intros _. unfold CRC2. apply (hp_bind _ P2 LXN); [apply hp_us; intros t Ht; exact Ht| |
                                                         intros t (H & _); exact H].
        intros _. unfold INITBITS. apply (hp_bind _ P2 LXN); [apply hp_kp; [apply kp_ur| intros t Ht; exact Ht]| |
                                                             intros t (H & _); exact H].
        intros _. unfold set_mode. apply hp_us.
        intros t ((Hw & Hb & Hf & Hd & HF) & Mt & Wt & Bt). unfold LXN. cbl. rewrite Wt in *.
        refine (conj Hw (conj (or_intror Bt) (conj _ (conj Hd (fun _ => GZ))))).
        right; right; right. split; [exact GZ|].
        destruct Hf as [X|[(X & _)|[(X & Y)|(_ & X)]]]; [rewrite X; lia | rewrite X; lia | exfalso; rewrite Y in GZ; lia | exact X].
    + (* zlib: two header checks, then (iv_16) the size check, wbits = len if 0, flags 0, DICTID / TYPE *)
      assert (KP1 : forall t, P1 t -> LXN t) by (intros t (H & _); exact H).
      unfold BITS. apply hp_gr. intros r1.
      apply hp_ifd; intros Eb1; [apply GB; exact KP1|].
      apply hp_gr. intros r2.
      apply hp_ifd; intros Eb2; [apply GB; exact KP1|].
      unfold DROPBITS. apply (hp_bind _ P1 LXN); [apply hp_kp; [apply kp_ur| intros t Ht; exact Ht]| | exact KP1].
      intros _. apply hp_gr. intros r3. cbv zeta. rewrite H16.
      apply hp_gs. intros s1 P1s1.
      pose proof (InflateGarbBase.BITSv_bound (ir_hold r3) 4 ltac:(lia)) as B4. change (2 ^ 4) with 16 in B4.
      set (len := BITSv (ir_hold r3) 4 + 8) in *.
      assert (KS : forall t, (P1 t /\ t = s1) -> LXN t) by (intros t ((H & _) & _); exact H).
      apply hp_ifd; intros Eb3; [apply GB; exact KS|].
      apply Bool.orb_false_iff in Eb3 as [Eb3 Eb4]. apply Z.ltb_ge in Eb3.
      set (P3 := fun t : inflate_state => LXN t /\ is_mode t = HEAD /\ 8 <= is_wbits t <= 23).
      assert (K3 : forall t, P3 t -> LXN t) by (intros t (H & _); exact H).
      apply (hp_bind _ P3 LXN); [| | exact K3].
      { apply hp_ifd; intros E0.
        - apply hp_us. intros t ((Lt & Mt & Et) & ->). apply Z.eqb_eq in E0.
          destruct Lt as (Hw & Hb & Hf & Hd & HF). unfold P3, LXN. cbl.
          (*                the [lia] goals here are [8 <= len <= 23] (len's body and B4); the LXN disjunctions Hw Hb Hf
             Hd HF are cleared first, since micromega case-split them (37 s and 6 s).  Statement unchanged. *)
          refine (conj (conj _ (conj (or_intror _) (conj Hf (conj Hd HF)))) (conj Mt _));
            [| clear Hw Hb Hf Hd HF; lia| clear Hw Hb Hf Hd HF; lia].
          destruct Hw as [[X|(X & _)]|X];
            [left; left; exact X| left; right; split; [exact X| clear Hb Hf Hd HF; lia]| right; exact X].
        - apply hp_kp; [apply kp_ret|]. intros t ((Lt & Mt & _) & ->). apply Z.eqb_neq in E0. unfold P3.
          refine (conj Lt (conj Mt _)). destruct Lt as (_ & Hb & _). destruct Hb as [(H0 & _)|H]; [lia| exact H]. }
      intros _. unfold aux.
      apply (hp_bind _ P3 LXN); [apply hp_ifd; intros _; [apply hp_us; intros t Ht; exact Ht| apply hp_kp; [apply kp_ret| intros t Ht; exact Ht]]| | exact K3].
      intros _.
      set (P4 := fun t : inflate_state => P3 t /\ is_flags t = 0).
      assert (K4 : forall t, P4 t -> LXN t) by (intros t ((H & _) & _); exact H).
      apply (hp_bind _ P4 LXN); [| | exact K4].
      { apply hp_us. intros t ((Hw & Hb & Hf & Hd & HF) & Mt & Bt). unfold P4, P3, LXN. cbl.
        refine (conj (conj (conj Hw (conj Hb (conj (or_introl eq_refl) (conj Hd HF)))) (conj Mt Bt)) eq_refl). }
      intros _. unfold set_adler_check.
      apply (hp_bind _ P4 LXN); [apply (hp_bind _ P4 P4); [apply hp_us; intros t Ht; exact Ht| intros _; apply hp_kp; [apply kp_uc| intros t Ht; exact Ht]| intros t Ht; exact Ht]| | exact K4].
      intros _. unfold HOLD. apply hp_gr. intros r4.
      apply (hp_bind _ LXN LXN); [| | intros t Ht; exact Ht].
      { unfold set_mode. apply hp_us. intros t (((Hw & Hb & Hf & Hd & HF) & Mt & Bt) & Ft). unfold LXN. cbl.
        refine (conj Hw (conj (or_intror Bt) (conj (or_introl Ft) (conj Hd _)))).
        intros X. exfalso. destruct (negb (Z.land (ir_hold r4) 512 =? 0)); mconst; lia. }
      intros _. unfold INITBITS. apply hp_kp; [apply kp_ur| intros t Ht; exact Ht].
Qed.

(** ** the dispatch and the loop keep LXN *)
Lemma lxn_mode : forall s m, LXN s -> is_mode s <> HEAD -> is_mode s <> BAD -> is_mode s <> SYNC -> m <> FLAGS ->
  LXN (iset_mode s m).
Proof. intros s m L N1 N2 N3 N. exact (proj1 (LXP_mode s m (lxp_of_lxn s L N1 N2 N3) N)). Qed.

(** t has s's wrap, wbits, flags, havedict and mode *)
Definition F5 (s t : inflate_state) : Prop :=
  is_wrap t = is_wrap s /\ is_wbits t = is_wbits s /\ is_flags t = is_flags s /\ is_havedict t = is_havedict s
  /\ is_mode t = is_mode s.
Lemma lxn_f5 : forall s t, F5 s t -> LXN s -> LXN t.
Proof. intros s t (E1 & E2 & E3 & E4 & E5) H. unfold LXN in *. rewrite E1, E2, E3, E4, E5. exact H. Qed.
Lemma f5_trans : forall s u t, F5 s u -> F5 u t -> F5 s t.
Proof. intros s u t (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5). unfold F5. rewrite B1, B2, B3, B4, B5. auto. Qed.

(** the call entry's TYPE -> TYPEDO *)
Lemma lxn_sent : forall s, LXN s -> LXN (if is_mode s =? TYPE then iset_mode s TYPEDO else s).
Proof.
  intros s L. destruct (is_mode s =? TYPE) eqn:E; [| exact L]. apply Z.eqb_eq in E.
  apply lxn_mode; [exact L| first [rewrite E| idtac]; mconst; lia ..].
Qed.

Lemma hp_arm_lxp : forall {A} (m : AM A) (s0 : inflate_state), kp LXP m ->
  is_mode s0 <> HEAD -> is_mode s0 <> BAD -> is_mode s0 <> SYNC -> hp (fun t => LXN t /\ t = s0) LXN m.
Proof.
  intros A m s0 K N1 N2 N3. apply (hp_weaken LXP LXN m); [intros t (L & ->); apply lxp_of_lxn; assumption|].
  apply hp_kp; [exact K| intros t [L _]; exact L].
Qed.
Lemma hp_arm_any : forall {A} (m : AM A) (s0 : inflate_state), (forall P, kp P m) -> hp (fun t => LXN t /\ t = s0) LXN m.
Proof. intros A m s0 K. apply hp_kp; [apply K| intros t [L _]; exact L]. Qed.

Ltac kp_arm_lx :=
  lazymatch goal with
  | |- kp LXP arm_TIME => eapply kp_TIME_lx
  | |- kp LXP arm_OS => eapply kp_OS_lx
  | |- kp LXP arm_EXLEN => eapply kp_EXLEN_lx
  | |- kp LXP arm_EXTRA => eapply kp_EXTRA_lx
  | |- kp LXP arm_NAME => eapply kp_NAME_lx
  | |- kp LXP arm_COMMENT => eapply kp_COMMENT_lx
  | |- kp LXP arm_HCRC => eapply kp_HCRC_lx
  | |- kp LXP (arm_DICTID _ _) => eapply kp_DICTID_lx
  | |- kp LXP (arm_DICT _ _) => eapply kp_DICT_lx
  | |- kp LXP (arm_TYPE _ _) => eapply kp_TYPE_lx
  | |- kp LXP (arm_TYPEDO _ _) => eapply kp_TYPEDO_lx
  | |- kp LXP (arm_STORED _ _) => eapply kp_STORED_lx
  | |- kp LXP arm_COPY_ => eapply kp_COPY__lx
  | |- kp LXP arm_COPY => eapply kp_COPY_lx
  | |- kp LXP (arm_TABLE _ _) => eapply kp_TABLE_lx
  | |- kp LXP (arm_LENLENS _ _) => eapply kp_LENLENS_lx
  | |- kp LXP (arm_CODELENS _ _) => eapply kp_CODELENS_lx
  | |- kp LXP (arm_LEN_ _) => eapply kp_LEN__lx
  | |- kp LXP (arm_LEN _) => eapply kp_LEN_lx
  | |- kp LXP (arm_LENEXT _) => eapply kp_LENEXT_lx
  | |- kp LXP (arm_DIST _) => eapply kp_DIST_lx
  | |- kp LXP (arm_DISTEXT _) => eapply kp_DISTEXT_lx
  | |- kp LXP (arm_MATCH _) => eapply kp_MATCH_lx
  | |- kp LXP arm_LIT => eapply kp_LIT_lx
  | |- kp LXP arm_CHECK => eapply kp_CHECK_lx
  | |- kp LXP arm_LENGTH => eapply kp_LENGTH_lx
  | |- kp LXP arm_DONE => eapply kp_DONE_lx
  end.

Ltac dsp_one H16 :=
  apply hp_ifd;
  [ let E := fresh "E" in intros E; apply Z.eqb_eq in E;
    solve [ lazymatch goal with
            | |- hp _ _ arm_BAD => apply hp_arm_any; intros ?; unfold arm_BAD; apply kp_bind; [apply kp_ur| intros ?; apply kp_leave]
            | |- hp _ _ arm_MEM => apply hp_arm_any; intros ?; apply kp_return
            | |- _ => apply hp_arm_lxp; [kp_arm_lx; try exact H16| rewrite E; mconst; lia ..]
            end ]
  | intros ? ].

Lemma kp_dispatch_lx : forall iv flush, iv_16 iv = true -> kp LXN (dispatch iv flush).
Proof.
  intros iv flush H16.
  enough (G : hp LXN LXN (dispatch iv flush)) by (intros w Hw; exact (G w Hw)).
  unfold dispatch. apply hp_gs. intros s0 L0. cbv zeta.
  apply hp_ifd; intros E0.
  { apply Z.eqb_eq in E0. apply (hp_weaken (fun s => LXN s /\ is_mode s = HEAD) LXN); [intros t (L & ->); split; assumption|].
    apply head_lx. exact H16. }
  apply hp_ifd; intros E.
  { (* FLAGS: its mode gives the gzip wrap (LXN's last clause) *)
    apply Z.eqb_eq in E. apply (hp_weaken LXG LXN).
    - intros t (L & ->). split; [apply lxp_of_lxn; [exact L| rewrite E; mconst; lia ..]|].
      destruct L as (_ & _ & _ & _ & HF). exact (HF E).
    - apply hp_kp; [eapply kp_FLAGS_lx; try exact H16| intros t [[L _] _]; exact L]. }
  repeat dsp_one H16.
  apply hp_arm_any. intros ?. apply kp_return.
Qed.

Lemma inf_loop_lxn : forall iv flush w, iv_16 iv = true -> LXN (w_s w) -> LXN (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H16 Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => LXN (w_s w)) (fun p => LXN (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp_dispatch_lx iv flush H16 a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.
