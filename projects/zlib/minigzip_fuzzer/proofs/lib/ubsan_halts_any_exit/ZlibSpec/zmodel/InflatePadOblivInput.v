(** * spec/zmodel/InflatePadOblivInput: the inflate loop never writes its input array (pc-inflate, 2026-10-31;       's
    04:35Z PAD_OBLIV ask, the zero-pad case). [kI m]: whatever m returns (run, leave or return), the record's ic_input
    is the one it started with. Every arm is kI (InflatePadObliv's arm automation with the commutation replaced by
    this frame, and no precondition: inflate_fast included), so the dispatch, gstep and the loop are.
    LIA-NEUTRAL: loads only Prog / ZIface / InflateState / Inftrees / InflateFast / InflateArms / InflateGarb. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateGarb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition ares_w {A} (x : ares A) : iw := match x with ARun _ w => w | ALeave w => w | ARet _ w => w end.
Definition kI {A} (m : AM A) : Prop := forall w, ic_input (w_c (ares_w (m w))) = ic_input (w_c w).

(** ** The primitives *)

Lemma kI_bind : forall {A B} (m : AM A) (f : A -> AM B), kI m -> (forall a, kI (f a)) -> kI (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; cbn [ares_w] in *; [rewrite Hf| |]; exact Hm.
Qed.
Lemma kI_if : forall {A} (b : bool) (m1 m2 : AM A), kI m1 -> kI m2 -> kI (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma kI_aret : forall {A} (a : A), kI (aret a). Proof. intros A a w. reflexivity. Qed.
Lemma kI_gs : forall {A} (f : inflate_state -> A), kI (gs f). Proof. intros A f w. reflexivity. Qed.
Lemma kI_gc : forall {A} (f : icall -> A), kI (gc f). Proof. intros A f w. reflexivity. Qed.
Lemma kI_gr : forall {A} (f : iregs -> A), kI (gr f). Proof. intros A f w. reflexivity. Qed.
Lemma kI_us : forall f, kI (us f). Proof. intros f w. reflexivity. Qed.
Lemma kI_ur : forall f, kI (ur f). Proof. intros f w. reflexivity. Qed.
Lemma kI_uc : forall f, (forall c, ic_input (f c) = ic_input c) -> kI (uc f).
Proof. intros f Hf w. cbn [uc ares_w wset_c w_c]. apply Hf. Qed.
Lemma kI_amodify : forall F, (forall w, ic_input (w_c (F w)) = ic_input (w_c w)) -> kI (amodify F).
Proof. intros F HF w. exact (HF w). Qed.
Lemma kI_areturn : forall {A} rc, kI (@areturn A rc). Proof. intros A rc w. reflexivity. Qed.
Lemma kI_aleave : forall {A}, kI (@aleave A). Proof. intros A w. reflexivity. Qed.

Lemma kI_PULLBYTE : kI PULLBYTE.
Proof. intros w. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.
Lemma kI_NEEDBITS_k : forall k n, kI (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kI_aret|].
  apply kI_bind; [apply kI_gr|]. intros b. apply kI_if; [| apply kI_aret].
  apply kI_bind; [apply kI_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kI_NEEDBITS : forall n, kI (NEEDBITS n). Proof. intros n. apply kI_NEEDBITS_k. Qed.
Lemma kI_BITS : forall n, kI (BITS n). Proof. intros n. apply kI_gr. Qed.
Lemma kI_HOLD : kI HOLD. Proof. apply kI_gr. Qed.
Lemma kI_DROPBITS : forall n, kI (DROPBITS n). Proof. intros n. apply kI_ur. Qed.
Lemma kI_INITBITS : kI INITBITS. Proof. apply kI_ur. Qed.
Lemma kI_BYTEBITS : kI BYTEBITS. Proof. apply kI_ur. Qed.
Lemma kI_set_mode : forall m, kI (set_mode m). Proof. intros m. apply kI_us. Qed.
Lemma kI_set_msg : forall m, kI (set_msg m). Proof. intros m. apply kI_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma kI_go_bad : forall m, kI (go_bad m).
Proof. intros m. unfold go_bad. apply kI_bind; [apply kI_set_msg | intros ?; apply kI_set_mode]. Qed.
Lemma kI_set_adler_check : forall v, kI (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply kI_bind; [apply kI_us | intros ?; apply kI_uc].
  intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity.
Qed.
Lemma kI_DECODE_k : forall k p' index need, kI (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kI_bind; [apply kI_HOLD | intros h; apply kI_gs].
  - apply kI_bind; [apply kI_HOLD | intros h]. apply kI_bind; [apply kI_gr | intros b]. apply kI_bind; [apply kI_gs | intros here].
    apply kI_if; [apply kI_aret|]. apply kI_bind; [apply kI_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kI_DECODE1 : forall p' n, kI (DECODE1 p' n). Proof. intros. apply kI_DECODE_k. Qed.
Lemma kI_DECODE2 : forall p' l, kI (DECODE2 p' l). Proof. intros. apply kI_DECODE_k. Qed.
Lemma kI_crc_input : forall copy, kI (crc_input copy). Proof. intros copy w. reflexivity. Qed.
Lemma kI_CRC2 : forall v, kI (CRC2 v). Proof. intros v. apply kI_us. Qed.
Lemma kI_CRC4 : forall v, kI (CRC4 v). Proof. intros v. apply kI_us. Qed.

(** inflate_fast rebuilds the call from the old one with the input field untouched; RESTORE and LOAD too *)
Lemma inflate_fast_input : forall w, ic_input (w_c (inflate_fast w)) = ic_input (w_c w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta.
  lazymatch goal with |- context [iterZ ?n ?st ?fin ?f0] => destruct (iterZ n st fin f0) as [f mm] end.
  destruct mm as [[mode [msg|]]|]; destruct c; reflexivity.
Qed.
Lemma kI_fast : kI (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kI_amodify. intros [s c r]. unfold LOAD. cbn [wset_r w_c]. rewrite inflate_fast_input.
  unfold RESTORE. cbv zeta. destruct c; reflexivity.
Qed.

(** ** The automation *)

Create HintDb idb discriminated.
Hint Resolve kI_aret kI_gs kI_gc kI_gr kI_us kI_ur kI_areturn kI_aleave kI_PULLBYTE
  kI_NEEDBITS_k kI_NEEDBITS kI_BITS kI_HOLD kI_DROPBITS kI_INITBITS kI_BYTEBITS kI_set_mode kI_set_msg kI_go_bad
  kI_set_adler_check kI_DECODE_k kI_DECODE1 kI_DECODE2 kI_crc_input kI_CRC2 kI_CRC4 kI_fast : idb.

(** a call update that leaves the input alone *)
Ltac input_eq := intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity.

Ltac i1 :=
  lazymatch goal with
  | |- kI (abind _ _) => apply kI_bind; [ | intros ? ]
  | |- kI (if _ then _ else _) => apply kI_if
  | |- kI (match ?x with _ => _ end) => destruct x
  | |- kI (uc _) => apply kI_uc; input_eq
  | |- kI (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kI_fast
  | |- kI (amodify _) => apply kI_amodify; intros [? [? ? ? ? ? ? ? ? ? ? ?] ?]; reflexivity
  | |- kI (fun _ => _) => intros [?s [?c0 ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10] ?r]; cbv beta;
                           repeat match goal with |- context [let '(_, _) := ?e in _] => destruct e end;
                           repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                           reflexivity
  | |- kI _ => solve [auto 2 with idb nocore]
  end.
Ltac icrush := repeat i1.

(** ** The arms *)

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma kI_aux : forall f, kI (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply kI_us | apply kI_aret]. Qed.
  Lemma kI_set_back : forall v, kI (set_back iv v). Proof. intros v. apply kI_aux. Qed.
  Lemma kI_add_back : forall v, kI (add_back iv v). Proof. intros v. apply kI_aux. Qed.
  Hint Resolve kI_aux kI_set_back kI_add_back : idb.

  Lemma i_DONE : kI arm_DONE. Proof. unfold arm_DONE. icrush. Qed.
  Hint Resolve i_DONE : idb.
  Lemma i_LENGTH : kI arm_LENGTH. Proof. unfold arm_LENGTH. icrush. Qed.
  Hint Resolve i_LENGTH : idb.
  Lemma i_CHECK : kI arm_CHECK. Proof. unfold arm_CHECK. icrush. Qed.
  Hint Resolve i_CHECK : idb.
  Lemma i_LIT : kI arm_LIT. Proof. unfold arm_LIT. icrush. Qed.
  Hint Resolve i_LIT : idb.
  Lemma i_MATCH : kI (arm_MATCH iv). Proof. unfold arm_MATCH. icrush. Qed.
  Hint Resolve i_MATCH : idb.
  Lemma i_DISTEXT : kI (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. icrush. Qed.
  Hint Resolve i_DISTEXT : idb.
  Lemma i_DIST : kI (arm_DIST iv). Proof. unfold arm_DIST. icrush. Qed.
  Hint Resolve i_DIST : idb.
  Lemma i_LENEXT : kI (arm_LENEXT iv). Proof. unfold arm_LENEXT. icrush. Qed.
  Hint Resolve i_LENEXT : idb.
  Lemma i_TYPEDO : kI (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. icrush. Qed.
  Hint Resolve i_TYPEDO : idb.
  Lemma i_TYPE : kI (arm_TYPE iv flush). Proof. unfold arm_TYPE. icrush. Qed.
  Hint Resolve i_TYPE : idb.
  Lemma i_DICT : kI (arm_DICT iv flush). Proof. unfold arm_DICT. icrush. Qed.
  Hint Resolve i_DICT : idb.
  Lemma i_DICTID : kI (arm_DICTID iv flush). Proof. unfold arm_DICTID. icrush. Qed.
  Hint Resolve i_DICTID : idb.
  Lemma i_HCRC : kI arm_HCRC. Proof. unfold arm_HCRC. icrush. Qed.
  Hint Resolve i_HCRC : idb.
  Lemma i_name_like : forall f, kI (name_like f).
  Proof. intros f. unfold name_like. icrush. Qed.
  Hint Resolve i_name_like : idb.
  Lemma i_COMMENT : kI arm_COMMENT. Proof. unfold arm_COMMENT. icrush. Qed.
  Hint Resolve i_COMMENT : idb.
  Lemma i_NAME : kI arm_NAME. Proof. unfold arm_NAME. icrush. Qed.
  Hint Resolve i_NAME : idb.
  Lemma i_HEAD : kI (arm_HEAD iv). Proof. unfold arm_HEAD. icrush. Qed.
  Hint Resolve i_HEAD : idb.
  Lemma i_BAD : kI arm_BAD. Proof. unfold arm_BAD. icrush. Qed.
  Hint Resolve i_BAD : idb.
  Lemma i_MEM : kI arm_MEM. Proof. unfold arm_MEM. icrush. Qed.
  Hint Resolve i_MEM : idb.
  Lemma i_SYNC : kI arm_SYNC. Proof. unfold arm_SYNC. icrush. Qed.
  Hint Resolve i_SYNC : idb.
  Lemma i_COPY : kI arm_COPY. Proof. unfold arm_COPY. icrush. Qed.
  Hint Resolve i_COPY : idb.
  Lemma i_EXTRA : kI arm_EXTRA. Proof. unfold arm_EXTRA. icrush. Qed.
  Hint Resolve i_EXTRA : idb.
  Lemma i_LEN : kI (arm_LEN iv). Proof. unfold arm_LEN. icrush. Qed.
  Hint Resolve i_LEN : idb.
  Lemma i_LEN_ : kI (arm_LEN_ iv). Proof. unfold arm_LEN_. icrush. Qed.
  Hint Resolve i_LEN_ : idb.
  Lemma i_set_lens : forall i v, kI (set_lens i v). Proof. intros. unfold set_lens. icrush. Qed.
  Hint Resolve i_set_lens : idb.
  Lemma i_lens_repeat : forall c l, kI (lens_repeat c l).
  Proof. intros c l. unfold lens_repeat. apply kI_us. Qed.
  Hint Resolve i_lens_repeat : idb.
  Lemma i_codelens_body : kI codelens_body. Proof. unfold codelens_body. icrush. Qed.
  Hint Resolve i_codelens_body : idb.
  Lemma i_codelens_while : forall k, kI (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; icrush. Qed.
  Hint Resolve i_codelens_while : idb.
  Lemma i_CODELENS : kI (arm_CODELENS iv flush). Proof. unfold arm_CODELENS. icrush. Qed.
  Hint Resolve i_CODELENS : idb.
  Lemma i_lenlens_while1 : forall k, kI (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; icrush. Qed.
  Hint Resolve i_lenlens_while1 : idb.
  Lemma i_lenlens_while2 : forall k, kI (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; icrush. Qed.
  Hint Resolve i_lenlens_while2 : idb.
  Lemma i_LENLENS : kI (arm_LENLENS iv flush). Proof. unfold arm_LENLENS. icrush. Qed.
  Hint Resolve i_LENLENS : idb.
  Lemma i_TABLE : kI (arm_TABLE iv flush). Proof. unfold arm_TABLE. icrush. Qed.
  Hint Resolve i_TABLE : idb.
  Lemma i_COPY_ : kI arm_COPY_. Proof. unfold arm_COPY_. icrush. Qed.
  Hint Resolve i_COPY_ : idb.
  Lemma i_STORED : kI (arm_STORED iv flush). Proof. unfold arm_STORED. icrush. Qed.
  Hint Resolve i_STORED : idb.
  Lemma i_EXLEN : kI arm_EXLEN. Proof. unfold arm_EXLEN. icrush. Qed.
  Hint Resolve i_EXLEN : idb.
  Lemma i_OS : kI arm_OS. Proof. unfold arm_OS. icrush. Qed.
  Hint Resolve i_OS : idb.
  Lemma i_TIME : kI arm_TIME. Proof. unfold arm_TIME. icrush. Qed.
  Hint Resolve i_TIME : idb.
  Lemma i_FLAGS : kI arm_FLAGS. Proof. unfold arm_FLAGS. icrush. Qed.
  Hint Resolve i_FLAGS : idb.

  (** every arm, so the dispatch, keeps the input array *)
  Theorem kI_dispatch : kI (dispatch iv flush).
  Proof. unfold dispatch. icrush. Qed.

  Lemma iterK_input : forall n w,
    ic_input (w_c (match iterK_nat n (gstep iv flush) w with inl w' => w' | inr (_, w') => w' end)) = ic_input (w_c w).
  Proof.
    induction n as [|n IH]; intros w; [reflexivity|].
    rewrite iterK_gstep_S. pose proof (kI_dispatch w) as D.
    destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [ares_w] in D; [rewrite IH| |]; exact D.
  Qed.

  (** the loop's record keeps the input array *)
  Theorem inf_loop_input : forall w, ic_input (w_c (snd (inf_loop iv flush w))) = ic_input (w_c w).
  Proof.
    intros w. rewrite inf_loop_iter. pose proof (iterK_input (Z.to_nat (gfuel w)) w) as H.
    destruct (iterK_nat _ _ w) as [w'|[st w']]; exact H.
  Qed.
End Arms.
