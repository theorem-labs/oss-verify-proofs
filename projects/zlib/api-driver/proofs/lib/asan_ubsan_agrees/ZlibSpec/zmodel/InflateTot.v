(* unit-d            (TOT_INFLATE,          ; mmap-port's        text): inflate_hm's total_out grows by exactly the bytes
   it returns, on every return. IPOST (InflateCall) gives it except at Z_NEED_DICT, Z_MEM_ERROR and Z_STREAM_ERROR; here:
   - inflateStateCheck: nothing written, the caller's totals;
   - a direct return of the loop (DICT's Z_NEED_DICT, MEM's Z_MEM_ERROR, SYNC's Z_STREAM_ERROR): the loop has written
     nothing yet. Part 1: a step that has written nothing (NoOut) stays so through every header arm, and a block arm
     (TYPE .. BAD) never goes back to a header mode and never returns directly;
   - the leave, the denied window grant included: inf_leave_h stores the totals before updatewindow, and E9z's CROSS
     (InfcLoop, on the head-erased state as in InflateHmBridge.rg_exit) ties them to the bytes written (Part 2).
   LIA: this file loads InflateHmBridge / InfcCall (InflateInvKit's zify flag); load it only where no lia follows, or take
   TOT_INFLATE as a hypothesis and instantiate it at the end (DU/Zc/ZcU2TotP, as INF_STUCK / ZcU2StuckP). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms GzHeader
  InflateHead Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge InflatePHead InflateInv InflateInvApi
  InflateInvCall InflateInvC InflateInvW InflatePad InfcLoop InfcCall InflateCarDef.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Unset Lia Cache.

(* ======================================================================== *)
(** ** Part 1: the loop's direct returns write nothing *)
(* ======================================================================== *)

(** the block and trailer modes, TYPE .. BAD *)
Definition blk_mode (m : Z) : bool :=
  (m =? TYPE) || (m =? TYPEDO) || (m =? STORED) || (m =? COPY_) || (m =? COPY) || (m =? TABLE) || (m =? LENLENS)
  || (m =? CODELENS) || (m =? LEN_) || (m =? LEN) || (m =? LENEXT) || (m =? DIST) || (m =? DISTEXT) || (m =? MATCH)
  || (m =? LIT) || (m =? CHECK) || (m =? LENGTH) || (m =? DONE) || (m =? BAD).
Definition Blk (w : iw) : Prop := blk_mode (is_mode (w_s w)) = true.

(** from a block mode, m stays in one and never returns directly *)
Definition BP {A} (m : AM A) : Prop :=
  forall w, Blk w -> match m w with ARun _ w' => Blk w' | ALeave _ => True | ARet _ _ => False end.

Create HintDb bpdb discriminated.
Create HintDb fpdb discriminated.
Create HintDb hqdb discriminated.

Lemma BP_bind : forall {A B} (m : AM A) (k : A -> AM B), BP m -> (forall a, BP (k a)) -> BP (abind m k).
Proof.
  intros A B m k Hm Hk w P. unfold abind. specialize (Hm w P).
  destruct (m w) as [a w'|w'|rc w']; [exact (Hk a w' Hm)| exact I| exact Hm].
Qed.
Lemma BP_if : forall {A} (b : bool) (m1 m2 : AM A), BP m1 -> BP m2 -> BP (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma BP_aret : forall {A} (a : A), BP (aret a).
Proof. intros A a w P. exact P. Qed.
Lemma BP_aleave : forall {A}, BP (@aleave A).
Proof. intros A w P. exact I. Qed.
Lemma BP_gs : forall {A} (f : inflate_state -> A), BP (gs f).
Proof. intros A f w P. exact P. Qed.
Lemma BP_gr : forall {A} (f : iregs -> A), BP (gr f).
Proof. intros A f w P. exact P. Qed.
Lemma BP_gc : forall {A} (f : icall -> A), BP (gc f).
Proof. intros A f w P. exact P. Qed.
Lemma BP_aget : BP aget.
Proof. intros w P. exact P. Qed.
Lemma BP_raw : forall {A} (f : iw -> A), BP (fun w => ARun (f w) w).
Proof. intros A f w P. exact P. Qed.
Lemma BP_uc : forall f, BP (uc f).
Proof. intros f w P. exact P. Qed.
Lemma BP_ur : forall f, BP (ur f).
Proof. intros f w P. exact P. Qed.
Lemma BP_us : forall f, (forall s, is_mode (f s) = is_mode s) -> BP (us f).
Proof. intros f E w P. unfold us, Blk in *. cbv beta iota. cbn [w_s wset_s]. rewrite E. exact P. Qed.
Lemma BP_set_mode : forall M, blk_mode M = true -> BP (set_mode M).
Proof. intros M HM w P. exact HM. Qed.
Lemma BP_PULLBYTE : BP PULLBYTE.
Proof. intros w P. unfold PULLBYTE. cbv zeta. destruct (ir_have (w_r w) =? 0); [exact I| exact P]. Qed.
Lemma BP_NEEDBITS_k : forall k n, BP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply BP_aret|].
  apply BP_bind; [apply BP_gr| intros b]. apply BP_if; [apply BP_bind; [apply BP_PULLBYTE| intros _; apply IH]| apply BP_aret].
Qed.
Lemma BP_NEEDBITS : forall n, BP (NEEDBITS n).
Proof. intros n. apply BP_NEEDBITS_k. Qed.
Lemma BP_HOLD : BP HOLD.
Proof. apply BP_gr. Qed.
Lemma BP_BITS : forall n, BP (BITS n).
Proof. intros n. apply BP_gr. Qed.
Lemma BP_DROPBITS : forall n, BP (DROPBITS n).
Proof. intros n. apply BP_ur. Qed.
Lemma BP_INITBITS : BP INITBITS.
Proof. apply BP_ur. Qed.
Lemma BP_BYTEBITS : BP BYTEBITS.
Proof. apply BP_ur. Qed.
Lemma BP_DECODE_k : forall k p idx need, BP (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply BP_bind; [apply BP_HOLD| intros h; apply BP_gs].
  - apply BP_bind; [apply BP_HOLD| intros h]. apply BP_bind; [apply BP_gr| intros b]. apply BP_bind; [apply BP_gs| intros here].
    apply BP_if; [apply BP_aret| apply BP_bind; [apply BP_PULLBYTE| intros _; apply IH]].
Qed.
Lemma BP_DECODE1 : forall p n, BP (DECODE1 p n).
Proof. intros p n. apply BP_DECODE_k. Qed.
Lemma BP_DECODE2 : forall p l, BP (DECODE2 p l).
Proof. intros p l. apply BP_DECODE_k. Qed.
Lemma BP_set_msg : forall m, BP (set_msg m).
Proof. intros m. apply BP_uc. Qed.
Lemma BP_go_bad : forall m, BP (go_bad m).
Proof. intros m. unfold go_bad. apply BP_bind; [apply BP_set_msg| intros _; apply BP_set_mode; reflexivity]. Qed.
Lemma BP_set_adler_check : forall v, BP (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply BP_bind; [apply BP_us; intros s; reflexivity| intros _; apply BP_uc]. Qed.
Lemma BP_match_copy_step : forall from copy,
  BP (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
               ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
Proof. intros from copy w P. cbv beta. destruct (match_copy _ _) as [[[ob put] x3] x4]. exact P. Qed.
Lemma BP_set_lens : forall i v, BP (set_lens i v).
Proof. intros i v. unfold set_lens. apply BP_us. intros s. reflexivity. Qed.
Lemma BP_lens_repeat : forall c l, BP (lens_repeat c l).
Proof. intros c l. unfold lens_repeat. apply BP_us. intros s. cbv beta. destruct (loopZ _ _ _) as [[lens have] x]. reflexivity. Qed.

(** inflate_fast stops in TYPE or BAD, or where it started (InflateHmBridge.fast_dead's argument) *)
Lemma fast_mode : forall w,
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
Lemma BP_fast : BP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  intros w P. unfold amodify. cbv beta iota. unfold Blk in *.
  change (is_mode (w_s (LOAD (inflate_fast (RESTORE w))))) with (is_mode (w_s (inflate_fast (RESTORE w)))).
  destruct (fast_mode (RESTORE w)) as [E|[E|E]]; rewrite E; [exact P| reflexivity| reflexivity].
Qed.

#[local] Hint Resolve BP_aret BP_aleave BP_gs BP_gr BP_gc BP_aget BP_uc BP_ur BP_PULLBYTE BP_NEEDBITS_k BP_NEEDBITS
  BP_HOLD BP_BITS BP_DROPBITS BP_INITBITS BP_BYTEBITS BP_DECODE_k BP_DECODE1 BP_DECODE2 BP_set_msg BP_go_bad
  BP_set_adler_check BP_match_copy_step BP_set_lens BP_lens_repeat : bpdb.

Ltac bp1 :=
  lazymatch goal with
  | |- BP (abind _ _) => apply BP_bind; [ | intros ? ]
  | |- BP (if _ then _ else _) => apply BP_if
  | |- BP (match ?x with _ => _ end) => destruct x
  | |- BP (set_mode _) => apply BP_set_mode; reflexivity
  | |- BP (us _) => apply BP_us; intros ?; reflexivity
  | |- BP (amodify _) => apply BP_fast
  | |- BP _ => first [solve [auto 2 with bpdb nocore] | apply BP_raw]
  end.
Ltac bpcrush := repeat bp1.

Section Arms.
  Variables (iv : ivariant) (flush T0 : Z).

  Lemma BP_aux : forall f, (forall s, is_mode (f s) = is_mode s) -> BP (aux iv f).
  Proof. intros f E. unfold aux. destruct (iv_aux iv); [apply BP_us; exact E| apply BP_aret]. Qed.
  Lemma BP_set_back : forall v, BP (set_back iv v).
  Proof. intros v. apply BP_aux. intros s. reflexivity. Qed.
  Lemma BP_add_back : forall v, BP (add_back iv v).
  Proof. intros v. apply BP_aux. intros s. reflexivity. Qed.
  #[local] Hint Resolve BP_set_back BP_add_back : bpdb.
  #[local] Hint Extern 1 (BP (aux _ _)) => apply BP_aux; intros ?; reflexivity : bpdb.

  (** the block arms *)
  Lemma bp_DONE : BP arm_DONE.
  Proof. unfold arm_DONE. bpcrush. Qed.
  #[local] Hint Resolve bp_DONE : bpdb.
  Lemma bp_LENGTH : BP arm_LENGTH.
  Proof. unfold arm_LENGTH. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_LENGTH : bpdb.
  Lemma bp_CHECK : BP arm_CHECK.
  Proof. unfold arm_CHECK. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_CHECK : bpdb.
  Lemma bp_LIT : BP arm_LIT.
  Proof. unfold arm_LIT. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_LIT : bpdb.
  Lemma bp_MATCH : BP (arm_MATCH iv).
  Proof. unfold arm_MATCH. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_MATCH : bpdb.
  Lemma bp_DISTEXT : BP (arm_DISTEXT iv).
  Proof. unfold arm_DISTEXT. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_DISTEXT : bpdb.
  Lemma bp_DIST : BP (arm_DIST iv).
  Proof. unfold arm_DIST. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_DIST : bpdb.
  Lemma bp_LENEXT : BP (arm_LENEXT iv).
  Proof. unfold arm_LENEXT. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_LENEXT : bpdb.
  Lemma bp_LEN : BP (arm_LEN iv).
  Proof. unfold arm_LEN. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_LEN : bpdb.
  Lemma bp_LEN_ : BP (arm_LEN_ iv).
  Proof. unfold arm_LEN_. bpcrush. Qed.
  #[local] Hint Resolve bp_LEN_ : bpdb.
  Lemma bp_codelens_body : BP codelens_body.
  Proof. unfold codelens_body. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_codelens_body : bpdb.
  Lemma bp_codelens_while : forall k, BP (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; bpcrush. Qed.
  #[local] Hint Resolve bp_codelens_while : bpdb.
  Lemma bp_CODELENS : BP (arm_CODELENS iv flush).
  Proof. unfold arm_CODELENS. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_CODELENS : bpdb.
  Lemma bp_lenlens_while1 : forall k, BP (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; bpcrush. Qed.
  #[local] Hint Resolve bp_lenlens_while1 : bpdb.
  Lemma bp_lenlens_while2 : forall k, BP (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; bpcrush. Qed.
  #[local] Hint Resolve bp_lenlens_while2 : bpdb.
  Lemma bp_LENLENS : BP (arm_LENLENS iv flush).
  Proof. unfold arm_LENLENS. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_LENLENS : bpdb.
  Lemma bp_TABLE : BP (arm_TABLE iv flush).
  Proof. unfold arm_TABLE. bpcrush. Qed.
  #[local] Hint Resolve bp_TABLE : bpdb.
  Lemma bp_COPY : BP arm_COPY.
  Proof. unfold arm_COPY. cbv zeta. bpcrush. Qed.
  #[local] Hint Resolve bp_COPY : bpdb.
  Lemma bp_COPY_ : BP arm_COPY_.
  Proof. unfold arm_COPY_. bpcrush. Qed.
  #[local] Hint Resolve bp_COPY_ : bpdb.
  Lemma bp_STORED : BP (arm_STORED iv flush).
  Proof. unfold arm_STORED. bpcrush. Qed.
  #[local] Hint Resolve bp_STORED : bpdb.
  Lemma bp_TYPEDO : BP (arm_TYPEDO iv flush).
  Proof. unfold arm_TYPEDO. bpcrush. Qed.
  #[local] Hint Resolve bp_TYPEDO : bpdb.
  Lemma bp_TYPE : BP (arm_TYPE iv flush).
  Proof. unfold arm_TYPE. bpcrush. Qed.
  #[local] Hint Resolve bp_TYPE : bpdb.
  Lemma bp_BAD : BP arm_BAD.
  Proof. unfold arm_BAD. bpcrush. Qed.
  #[local] Hint Resolve bp_BAD : bpdb.

  (** nothing written yet: the call's output position and the registers' are 0, total_out the caller's *)
  Definition NoOut (w : iw) : Prop := ic_next_out (w_c w) = 0 /\ ir_put (w_r w) = 0 /\ ic_total_out (w_c w) = T0.
  (** m keeps NoOut (any return included) *)
  Definition FP {A} (m : AM A) : Prop :=
    forall w, NoOut w -> match m w with ARun _ w' => NoOut w' | ALeave _ => True | ARet _ w' => NoOut w' end.
  (** m keeps NoOut, or ends in a block mode *)
  Definition HQ {A} (m : AM A) : Prop :=
    forall w, NoOut w -> match m w with ARun _ w' => NoOut w' \/ Blk w' | ALeave _ => True | ARet _ w' => NoOut w' end.

  Lemma FP_bind : forall {A B} (m : AM A) (k : A -> AM B), FP m -> (forall a, FP (k a)) -> FP (abind m k).
  Proof.
    intros A B m k Hm Hk w F. unfold abind. specialize (Hm w F).
    destruct (m w) as [a w'|w'|rc w']; [exact (Hk a w' Hm)| exact I| exact Hm].
  Qed.
  Lemma FP_if : forall {A} (b : bool) (m1 m2 : AM A), FP m1 -> FP m2 -> FP (if b then m1 else m2).
  Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
  Lemma FP_aret : forall {A} (a : A), FP (aret a).
  Proof. intros A a w F. exact F. Qed.
  Lemma FP_aleave : forall {A}, FP (@aleave A).
  Proof. intros A w F. exact I. Qed.
  Lemma FP_areturn : forall {A} rc, FP (@areturn A rc).
  Proof. intros A rc w F. exact F. Qed.
  Lemma FP_gs : forall {A} (f : inflate_state -> A), FP (gs f).
  Proof. intros A f w F. exact F. Qed.
  Lemma FP_gr : forall {A} (f : iregs -> A), FP (gr f).
  Proof. intros A f w F. exact F. Qed.
  Lemma FP_gc : forall {A} (f : icall -> A), FP (gc f).
  Proof. intros A f w F. exact F. Qed.
  Lemma FP_aget : FP aget.
  Proof. intros w F. exact F. Qed.
  Lemma FP_raw : forall {A} (f : iw -> A), FP (fun w => ARun (f w) w).
  Proof. intros A f w F. exact F. Qed.
  Lemma FP_us : forall f, FP (us f).
  Proof. intros f w F. exact F. Qed.
  Lemma FP_uc : forall f, (forall c, ic_next_out (f c) = ic_next_out c /\ ic_total_out (f c) = ic_total_out c) -> FP (uc f).
  Proof.
    intros f E w (F1 & F2 & F3). unfold uc, NoOut. cbn [wset_c w_c w_r]. destruct (E (w_c w)) as [E1 E2].
    rewrite E1, E2. repeat split; assumption.
  Qed.
  Lemma FP_ur : forall f, (forall r, ir_put (f r) = ir_put r) -> FP (ur f).
  Proof. intros f E w (F1 & F2 & F3). unfold ur, NoOut. cbn [wset_r w_c w_r]. rewrite E. repeat split; assumption. Qed.
  Lemma FP_set_mode : forall M, FP (set_mode M).
  Proof. intros M. apply FP_us. Qed.
  Lemma FP_PULLBYTE : FP PULLBYTE.
  Proof. intros w F. unfold PULLBYTE. cbv zeta. destruct (ir_have (w_r w) =? 0); [exact I| exact F]. Qed.
  Lemma FP_NEEDBITS_k : forall k n, FP (NEEDBITS_k k n).
  Proof.
    induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply FP_aret|].
    apply FP_bind; [apply FP_gr| intros b]. apply FP_if; [apply FP_bind; [apply FP_PULLBYTE| intros _; apply IH]| apply FP_aret].
  Qed.
  Lemma FP_NEEDBITS : forall n, FP (NEEDBITS n).
  Proof. intros n. apply FP_NEEDBITS_k. Qed.
  Lemma FP_HOLD : FP HOLD.
  Proof. apply FP_gr. Qed.
  Lemma FP_BITS : forall n, FP (BITS n).
  Proof. intros n. apply FP_gr. Qed.
  Lemma FP_DROPBITS : forall n, FP (DROPBITS n).
  Proof. intros n. apply FP_ur. intros r. reflexivity. Qed.
  Lemma FP_INITBITS : FP INITBITS.
  Proof. apply FP_ur. intros r. reflexivity. Qed.
  Lemma FP_BYTEBITS : FP BYTEBITS.
  Proof. apply FP_ur. intros r. reflexivity. Qed.
  Lemma FP_set_msg : forall m, FP (set_msg m).
  Proof. intros m. apply FP_uc. intros c. split; reflexivity. Qed.
  Lemma FP_go_bad : forall m, FP (go_bad m).
  Proof. intros m. unfold go_bad. apply FP_bind; [apply FP_set_msg| intros _; apply FP_set_mode]. Qed.
  Lemma FP_set_adler_check : forall v, FP (set_adler_check v).
  Proof. intros v. unfold set_adler_check. apply FP_bind; [apply FP_us| intros _; apply FP_uc; intros c; split; reflexivity]. Qed.
  Lemma FP_crc_input : forall n, FP (crc_input n).
  Proof. intros n w F. exact F. Qed.
  Lemma FP_CRC2 : forall v, FP (CRC2 v).
  Proof. intros v. apply FP_us. Qed.
  Lemma FP_CRC4 : forall v, FP (CRC4 v).
  Proof. intros v. apply FP_us. Qed.
  Lemma FP_aux : forall f, FP (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply FP_us| apply FP_aret]. Qed.
  (** DICT's RESTORE before its return: next_out takes put, 0 *)
  Lemma FP_RESTORE : FP (amodify RESTORE).
  Proof. intros [s c r] (F1 & F2 & F3). unfold amodify, RESTORE, NoOut in *. cbn in *. repeat split; assumption. Qed.

  #[local] Hint Resolve FP_aret FP_aleave FP_areturn FP_gs FP_gr FP_gc FP_aget FP_set_mode FP_PULLBYTE FP_NEEDBITS_k
    FP_NEEDBITS FP_HOLD FP_BITS FP_DROPBITS FP_INITBITS FP_BYTEBITS FP_set_msg FP_go_bad FP_set_adler_check FP_crc_input
    FP_CRC2 FP_CRC4 FP_aux FP_RESTORE : fpdb.

  Ltac fp1 :=
    lazymatch goal with
    | |- FP (abind _ _) => apply FP_bind; [ | intros ? ]
    | |- FP (if _ then _ else _) => apply FP_if
    | |- FP (match ?x with _ => _ end) => destruct x
    | |- FP (us _) => apply FP_us
    | |- FP (uc _) => apply FP_uc; intros ?; split; reflexivity
    | |- FP (ur _) => apply FP_ur; intros ?; reflexivity
    | |- FP _ => first [solve [auto 2 with fpdb nocore] | apply FP_raw]
    end.
  Ltac fpcrush := repeat fp1.

  (** the header arms write nothing *)
  Lemma fp_HCRC : FP arm_HCRC.
  Proof. unfold arm_HCRC. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_HCRC : fpdb.
  Lemma fp_name_like : forall f, FP (name_like f).
  Proof. intros f. unfold name_like. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_name_like : fpdb.
  Lemma fp_COMMENT : FP arm_COMMENT.
  Proof. unfold arm_COMMENT. fpcrush. Qed.
  #[local] Hint Resolve fp_COMMENT : fpdb.
  Lemma fp_NAME : FP arm_NAME.
  Proof. unfold arm_NAME. fpcrush. Qed.
  #[local] Hint Resolve fp_NAME : fpdb.
  Lemma fp_EXTRA : FP arm_EXTRA.
  Proof. unfold arm_EXTRA. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_EXTRA : fpdb.
  Lemma fp_EXLEN : FP arm_EXLEN.
  Proof. unfold arm_EXLEN. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_EXLEN : fpdb.
  Lemma fp_OS : FP arm_OS.
  Proof. unfold arm_OS. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_OS : fpdb.
  Lemma fp_TIME : FP arm_TIME.
  Proof. unfold arm_TIME. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_TIME : fpdb.
  Lemma fp_FLAGS : FP arm_FLAGS.
  Proof. unfold arm_FLAGS. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_FLAGS : fpdb.
  Lemma fp_HEAD : FP (arm_HEAD iv).
  Proof. unfold arm_HEAD. cbv zeta. fpcrush. Qed.
  #[local] Hint Resolve fp_HEAD : fpdb.

  Lemma FP_HQ : forall {A} (m : AM A), FP m -> HQ m.
  Proof. intros A m H w F. specialize (H w F). destruct (m w); [left; exact H| exact H| exact H]. Qed.
  Lemma HQ_bind : forall {A B} (m : AM A) (k : A -> AM B), FP m -> (forall a, HQ (k a)) -> HQ (abind m k).
  Proof.
    intros A B m k Hm Hk w F. unfold abind. specialize (Hm w F).
    destruct (m w) as [a w'|w'|rc w']; [exact (Hk a w' Hm)| exact I| exact Hm].
  Qed.
  Lemma HQ_if : forall {A} (b : bool) (m1 m2 : AM A), HQ m1 -> HQ m2 -> HQ (if b then m1 else m2).
  Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
  (** a header arm going on into a block arm *)
  Lemma HQ_blk : forall {B} M (k : AM B), blk_mode M = true -> BP k -> HQ (set_mode M ;; k).
  Proof.
    intros B M k HM Hk w F. unfold abind.
    change (set_mode M w) with (ARun tt (wset_s w (iset_mode (w_s w) M))). cbv beta iota.
    specialize (Hk (wset_s w (iset_mode (w_s w) M)) HM).
    destruct (k (wset_s w (iset_mode (w_s w) M))); [right; exact Hk| exact I| destruct Hk].
  Qed.

  Lemma hq_DICT : HQ (arm_DICT iv flush).
  Proof.
    unfold arm_DICT. apply HQ_bind; [apply FP_gs| intros s]. apply HQ_if.
    - (* zlib 1.4 (            ,           ): the DICT arm also stores total_in before Z_NEED_DICT; that write keeps
         next_out and total_out *)
      apply FP_HQ. apply FP_bind; [apply FP_RESTORE| intros _]. apply FP_bind; [apply FP_gr| intros r].
      apply FP_bind; [apply FP_uc; intros c; split; reflexivity| intros _; apply FP_areturn].
    - apply HQ_bind; [apply FP_set_adler_check| intros _]. apply HQ_blk; [reflexivity| apply bp_TYPE].
  Qed.
  Lemma hq_DICTID : HQ (arm_DICTID iv flush).
  Proof.
    unfold arm_DICTID. apply HQ_bind; [apply FP_NEEDBITS| intros _]. apply HQ_bind; [apply FP_HOLD| intros hold].
    apply HQ_bind; [apply FP_set_adler_check| intros _]. apply HQ_bind; [apply FP_INITBITS| intros _].
    apply HQ_bind; [apply FP_set_mode| intros _]. apply hq_DICT.
  Qed.
  Lemma hq_HEAD : HQ (arm_HEAD iv). Proof. exact (FP_HQ _ fp_HEAD). Qed.
  Lemma hq_FLAGS : HQ arm_FLAGS. Proof. exact (FP_HQ _ fp_FLAGS). Qed.
  Lemma hq_TIME : HQ arm_TIME. Proof. exact (FP_HQ _ fp_TIME). Qed.
  Lemma hq_OS : HQ arm_OS. Proof. exact (FP_HQ _ fp_OS). Qed.
  Lemma hq_EXLEN : HQ arm_EXLEN. Proof. exact (FP_HQ _ fp_EXLEN). Qed.
  Lemma hq_EXTRA : HQ arm_EXTRA. Proof. exact (FP_HQ _ fp_EXTRA). Qed.
  Lemma hq_NAME : HQ arm_NAME. Proof. exact (FP_HQ _ fp_NAME). Qed.
  Lemma hq_COMMENT : HQ arm_COMMENT. Proof. exact (FP_HQ _ fp_COMMENT). Qed.
  Lemma hq_HCRC : HQ arm_HCRC. Proof. exact (FP_HQ _ fp_HCRC). Qed.
  Lemma hq_MEM : HQ arm_MEM. Proof. exact (FP_HQ _ (FP_areturn _)). Qed.
  #[local] Hint Resolve hq_DICT hq_DICTID hq_HEAD hq_FLAGS hq_TIME hq_OS hq_EXLEN hq_EXTRA hq_NAME hq_COMMENT hq_HCRC
    hq_MEM : hqdb.

  (** the loop invariant: nothing written yet, or in a block mode *)
  Definition NJ (w : iw) : Prop := NoOut w \/ Blk w.
  Definition NJR (r : ares unit) : Prop :=
    match r with ARun _ w' => NJ w' | ALeave _ => True | ARet _ w' => NoOut w' end.

  Lemma J_blk : forall (A : AM unit) w, BP A -> Blk w -> NJR (A w).
  Proof. intros A w H P. specialize (H w P). unfold NJR, NJ. destruct (A w); [right; exact H| exact I| destruct H]. Qed.
  Lemma J_hdr : forall (A : AM unit) w, HQ A -> NJ w -> ~ Blk w -> NJR (A w).
  Proof. intros A w H [F|P] NP; [| exfalso; exact (NP P)]. specialize (H w F). unfold NJR, NJ. destruct (A w); exact H. Qed.

  Lemma dispatch_J : forall w, NJ w -> NJR (dispatch iv flush w).
  Proof.
    intros w HJ. unfold dispatch, abind, gs. cbv beta iota zeta.
    repeat match goal with
           | |- NJR ((if is_mode (w_s w) =? ?M then ?A else _) w) =>
               let E := fresh "E" in
               destruct (is_mode (w_s w) =? M) eqn:E; cbv beta iota;
               [apply Z.eqb_eq in E;
                first [ (apply (J_blk A w); [solve [auto 1 with bpdb nocore] | unfold Blk; rewrite E; reflexivity])
                      | (apply (J_hdr A w); [solve [auto 1 with hqdb nocore] | exact HJ
                                            | unfold Blk; rewrite E; intros X; cbv in X; discriminate X]) ]
               | ]
           end.
    destruct HJ as [F|P]; [exact F| exfalso].
    unfold Blk, blk_mode in P.
    repeat match goal with E : (is_mode (w_s w) =? _) = false |- _ => rewrite E in P; clear E end.
    cbn in P. discriminate P.
  Qed.

  Lemma iterK_nat_J : forall {A B} (I : A -> Prop) (P : B -> Prop) n (f : A -> A + B) a,
    (forall a, I a -> match f a with inl a' => I a' | inr b => P b end) -> I a ->
    match iterK_nat n f a with inl a' => I a' | inr b => P b end.
  Proof.
    intros A B I P n. induction n as [|n IH]; intros f a Hf Ha; cbn [iterK_nat]; [exact Ha|].
    pose proof (Hf a Ha) as H1. destruct (f a) as [a'|b]; [apply IH; assumption| exact H1].
  Qed.

  Definition TLR (r : istop * iw) : Prop := match r with (SRet _, w') => NoOut w' | (SLeave, _) => True end.

  (** THE LOOP: from a state that has written nothing, a direct return has written nothing *)
  Theorem loop_noout : forall w, NJ w -> TLR (inf_loop iv flush w).
  Proof.
    intros w HJ. unfold inf_loop. rewrite iterZ_nat.
    match goal with |- TLR (match iterK_nat ?n ?f w with inl a => _ | inr b => _ end) =>
      assert (X : match iterK_nat n f w with inl a' => NJ a' | inr b => TLR b end);
      [ apply (iterK_nat_J NJ TLR n f w); [| exact HJ];
        intros a Ja; cbv beta; pose proof (dispatch_J a Ja) as D;
        destruct (dispatch iv flush a) as [u w'|w'|rc w']; exact D
      | destruct (iterK_nat n f w); [exact I| exact X] ]
    end.
  Qed.
End Arms.

(* ======================================================================== *)
(** ** Part 2: the leave stores the totals of the bytes written *)
(* ======================================================================== *)

(** inf_leave_h's pre-window step stores total_out + out, and next_out = put *)
Lemma lv_pre_tot : forall w,
  ic_total_out (snd (InflateHmBridge.lv_pre w)) = wrap64 (ic_total_out (w_c w) + wrap32 (ir_out (w_r w) - ir_left (w_r w)))
  /\ ic_next_out (snd (InflateHmBridge.lv_pre w)) = ir_put (w_r w).
Proof.
  intros [s c r]. unfold InflateHmBridge.lv_pre, RESTORE. cbv zeta. cbn [w_s w_c w_r].
  destruct (_ && _); split; reflexivity.
Qed.

Lemma lv_fin_snd : forall flush w so,
  exists rc, snd (InflateHmBridge.lv_fin flush w so) = zret_of_icall (snd (InflateHmBridge.lv_pre w)) rc.
Proof. intros flush w [s'|]; eexists; reflexivity. Qed.

(** the plain exit's CROSS and u32 out / left / put (E9z's loop invariant on the head-erased state, carried back by
    InflatePHead as in InflateHmBridge.rg_exit) *)
Lemma exit_cross : forall iv flush s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  let w := snd (inf_loop iv flush (InflateHmBridge.went s zc)) in
  wrap64 (ic_total_out (w_c w) + (ir_out (w_r w) - ir_left (w_r w))) = wrap64 (zs_total_out (zc_strm zc) + ir_put (w_r w))
  /\ 0 <= ir_left (w_r w) <= ir_out (w_r w) /\ ir_out (w_r w) < 2 ^ 32 /\ 0 <= ir_put (w_r w).
Proof.
  intros iv flush s zc U ZC N4 WC. cbv zeta.
  enough (G : let w := snd (inf_loop iv flush (InflateHmBridge.went (iset_head s 0) zc)) in
              wrap64 (ic_total_out (w_c w) + (ir_out (w_r w) - ir_left (w_r w)))
              = wrap64 (zs_total_out (zc_strm zc) + ir_put (w_r w))
              /\ 0 <= ir_left (w_r w) <= ir_out (w_r w) /\ ir_out (w_r w) < 2 ^ 32 /\ 0 <= ir_put (w_r w)).
  { change (InflateHmBridge.went (iset_head s 0) zc)
      with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in G.
    rewrite InflatePHead.inf_loop_entry_head in G. cbv zeta in G. cbn [snd] in G. exact G. }
  cbv zeta.
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
  (* zlib 1.4 (            ,           ): the padded run ends at the plain world with SOME total_in t (rt14's
     inf_loop_pad_ex); CROSS reads total_out, which tin_set keeps *)
  destruct (InflatePad.inf_loop_pad_ex iv flush (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))) as (t & EP & _).
  rewrite EP in X. cbv zeta in X. cbn [fst snd] in X.
  rewrite InflateHmBridge.went_W1M.
  destruct (inf_loop iv flush (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))) as [stop [s' c' r']].
  cbn [fst snd] in X |- *. rewrite InflatePad.tin_set_eq in X. rewrite InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
  change (ic_total_out (InflatePad.padc (icset_total_in c' t))) with (ic_total_out c') in *.
  destruct X as (LR & _). apply InflateInv.LRNGq_iff in LR. destruct LR as (_ & _ & RI & _ & CR).
  unfold InflateInv.RINV in RI. destruct RI as (_ & _ & _ & Rpt & Rlf & _ & _ & Rout & _).
  unfold InflateInv.CROSS in CR.
  change (ir_left (InflatePad.padr r')) with (ir_left r') in *.
  change (ir_out (InflatePad.padr r')) with (ir_out r') in *.
  change (ir_put (InflatePad.padr r')) with (ir_put r') in *.
  change (ic_total_out (InflatePad.padc c')) with (ic_total_out c') in *.
  cbn [w_c w_r]. split; [exact CR| lia].
Qed.

(* ======================================================================== *)
(** ** TOT_INFLATE *)
(* ======================================================================== *)

(** inflate_hm (any variant, any hooks), when it returns: total_out is the caller's plus the bytes returned *)
Theorem inflate_hm_tot : forall iv (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z)
    (hd : gz_header) (st : St) (x : (inflate_state * ZRet) * gz_header) (st' : St),
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') -> InflateCarDef.CAR s ->
  zs_total_out (zr_strm (snd (fst x))) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output (snd (fst x)))).
Proof.
  intros iv St hooks s zc flush hd st x st' ZC N4 H CR.
  destruct CR as (U & WC & _ & _).
  pose proof ZC as (_ & _ & _ & _ & HT0 & _).
  assert (W0 : wrap64 (zs_total_out (zc_strm zc)) = zs_total_out (zc_strm zc)) by (apply wrap64_id; exact HT0).
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_hm in H. rewrite Hc in H. unfold sret in H. injection H as <- _. cbn [fst snd].
    unfold zret_of_icall, zstrm_of_icall, icall_of_zcall.
    cbn [zr_strm zr_output zs_total_out ic_total_out ic_outbuf ic_next_out]. rewrite arr_slice_length.
    change (Z.max 0 0) with 0. rewrite Z.add_0_r. symmetry. exact W0.
  - rewrite (InflateHmBridge.inflate_hm_went iv hooks s zc flush hd Hc) in H.
    pose proof (InflateHmBridge.hsim_loop iv flush (InflateHmBridge.went s zc) (InflateHmBridge.went s zc) hd
                  (InflateHmBridge.srel_refl _)) as LRL.
    assert (F0 : NoOut (zs_total_out (zc_strm zc)) (InflateHmBridge.went s zc)) by (split; [reflexivity| split; reflexivity]).
    pose proof (loop_noout iv flush (zs_total_out (zc_strm zc)) (InflateHmBridge.went s zc) (or_introl F0)) as LF.
    pose proof (exit_cross iv flush s zc U ZC N4 WC) as XC. cbv zeta in XC.
    revert H LRL LF XC.
    destruct (inf_loop_h iv flush (InflateHmBridge.went s zc, hd)) as [stop1 [wh hd1]].
    destruct (inf_loop iv flush (InflateHmBridge.went s zc)) as [stop2 wp].
    intros H [Est S] LF XC. cbn [fst snd] in Est, S, XC. subst stop2.
    assert (ECc : w_c wh = w_c wp) by (destruct S as [-> | (l & -> & _ & _)]; reflexivity).
    cbv beta iota in H.
    destruct stop1 as [|rc]; cbv beta iota in H.
    + (* the leave, the denied window grant included *)
      unfold sbind in H. destruct (inf_leave_h hooks flush wh st) as [[r st1]| | |] eqn:EH; cbn [mbind] in H;
        try discriminate H.
      unfold sret in H. cbn [fst snd] in H. injection H as <- _. cbn [fst snd].
      destruct (InflateHmBridge.inf_leave_h_ret hooks flush wh st r st1 EH) as [a ->].
      destruct (lv_fin_snd flush wh (InflateHmBridge.lv_so flush wh a)) as [rc' ->].
      assert (EP : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct S as [-> | (l & -> & _ & _)]; [reflexivity| rewrite InflateHmBridge.lv_pre_len; reflexivity]. }
      rewrite EP. destruct (lv_pre_tot wp) as [Et En].
      unfold zret_of_icall, zstrm_of_icall. cbn [zr_strm zr_output zs_total_out]. rewrite Et, En, arr_slice_length.
      destruct XC as (CRS & Hl & Ho & Hp).
      rewrite (Z.max_r 0 (ir_put (w_r wp)) Hp). rewrite (wrap32_id (ir_out (w_r wp) - ir_left (w_r wp))) by lia.
      exact CRS.
    + (* a direct return: nothing written *)
      unfold sret in H. injection H as <- _. cbn [fst snd].
      cbn [TLR] in LF. destruct LF as (F1 & F2 & F3).
      unfold zret_of_icall, zstrm_of_icall. cbn [zr_strm zr_output zs_total_out]. rewrite ECc, F1, F3, arr_slice_length.
      change (Z.max 0 0) with 0. rewrite Z.add_0_r. symmetry. exact W0.
Qed.
