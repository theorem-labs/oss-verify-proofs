(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateArms InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateFast Inflate InflateHmBridge InflateRc GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS GzReadDeadS GzReadDeadPf.
Import ListNotations.
Local Open Scope Z_scope.

Definition d2rt (w : iw) : Z := ir_ret (w_r w).
Definition d2INV (w : iw) : Prop := d2rt w = Z_OK \/ is_mode (w_s w) = BAD.
Definition d2LV (w : iw) : Prop := d2rt w = Z_OK \/ d2rt w = Z_STREAM_END \/ is_mode (w_s w) = BAD.
Definition d2DD (w : iw) : Prop := GzReadCarS.deadst (w_s w) = true.

 
Definition kp {A} (m : AM A) : Prop :=
  forall w, match m w with ARun _ w' => d2rt w' = d2rt w | ALeave w' => d2rt w' = d2rt w | ARet _ _ => False end.

Lemma kp_bind : forall {A B} (m : AM A) (f : A -> AM B), kp m -> (forall a, kp (f a)) -> kp (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w1|w1|rc w1]; [|exact Hm|contradiction].
  specialize (Hf a w1). destruct (f a w1) as [b w2|w2|rc w2]; [rewrite Hf; exact Hm | rewrite Hf; exact Hm | exact Hf].
Qed.
Lemma kp_if : forall {A} (b : bool) (m1 m2 : AM A), kp m1 -> kp m2 -> kp (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma kp_aret : forall {A} (a : A), kp (aret a).
Proof. intros A a w. reflexivity. Qed.
Lemma kp_gs : forall {A} (f : inflate_state -> A), kp (gs f).
Proof. intros A f w. reflexivity. Qed.
Lemma kp_gc : forall {A} (f : icall -> A), kp (gc f).
Proof. intros A f w. reflexivity. Qed.
Lemma kp_gr : forall {A} (f : iregs -> A), kp (gr f).
Proof. intros A f w. reflexivity. Qed.
Lemma kp_agets : forall {A} (f : iw -> A), kp (agets f).
Proof. intros A f w. reflexivity. Qed.
Lemma kp_aget : kp aget.
Proof. intros w. reflexivity. Qed.
Lemma kp_us : forall f, kp (us f).
Proof. intros f w. reflexivity. Qed.
Lemma kp_uc : forall f, kp (uc f).
Proof. intros f w. reflexivity. Qed.
Lemma kp_aleave : forall {A}, kp (@aleave A).
Proof. intros A w. reflexivity. Qed.
Lemma kp_ur : forall f, (forall r, ir_ret (f r) = ir_ret r) -> kp (ur f).
Proof. intros f H w. exact (H (w_r w)). Qed.
Lemma kp_amodify : forall F, (forall w, d2rt (F w) = d2rt w) -> kp (amodify F).
Proof. intros F H w. exact (H w). Qed.

Lemma rt_LOAD : forall w, d2rt (LOAD w) = d2rt w.
Proof. reflexivity. Qed.
Lemma rt_RESTORE : forall w, d2rt (RESTORE w) = d2rt w.
Proof. reflexivity. Qed.
Lemma rt_fast : forall w, d2rt (InflateFast.inflate_fast w) = d2rt w.
Proof. intros w. unfold d2rt. rewrite InflateRc.inflate_fast_r. reflexivity. Qed.

Create HintDb kdb discriminated.
#[local] Hint Resolve kp_aret kp_gs kp_gc kp_gr kp_agets kp_aget kp_us kp_uc kp_aleave : kdb.

Ltac kc1 :=
  lazymatch goal with
  | |- kp (abind _ _) => apply kp_bind; [ | intros ? ]
  | |- kp (if _ then _ else _) => apply kp_if
  | |- kp (match ?x with _ => _ end) => destruct x; cbv beta iota
  | |- kp (ur _) => apply kp_ur; intros ?; reflexivity
  | |- kp (amodify _) => apply kp_amodify; intros ?; cbv beta; rewrite ?rt_LOAD, ?rt_fast, ?rt_RESTORE; reflexivity
  | |- kp (fun _ => _) =>
      let w := fresh "w" in intros w; cbv beta;
      first [reflexivity | destruct (match_copy _ _) as [[[? ?] ?] ?]; reflexivity]
  | |- kp _ => solve [auto with kdb nocore]
  end.
Ltac kc := repeat kc1.

Lemma kp_PULLBYTE : kp PULLBYTE.
Proof. intros w. unfold PULLBYTE. cbv beta zeta. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.
#[local] Hint Resolve kp_PULLBYTE : kdb.
Lemma kp_NEEDBITS_k : forall k n, kp (NEEDBITS_k k n).
Proof. induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; kc. Qed.
#[local] Hint Resolve kp_NEEDBITS_k : kdb.
Lemma kp_NEEDBITS : forall n, kp (NEEDBITS n).
Proof. intros n. apply kp_NEEDBITS_k. Qed.
Lemma kp_BITS : forall n, kp (BITS n).
Proof. intros n. apply kp_gr. Qed.
Lemma kp_HOLD : kp HOLD.
Proof. apply kp_gr. Qed.
Lemma kp_DROPBITS : forall n, kp (DROPBITS n).
Proof. intros n. unfold DROPBITS. kc. Qed.
Lemma kp_INITBITS : kp INITBITS.
Proof. unfold INITBITS. kc. Qed.
Lemma kp_BYTEBITS : kp BYTEBITS.
Proof. unfold BYTEBITS. kc. Qed.
Lemma kp_set_mode : forall m, kp (set_mode m).
Proof. intros m. apply kp_us. Qed.
Lemma kp_set_msg : forall m, kp (set_msg m).
Proof. intros m. apply kp_uc. Qed.
Lemma kp_go_bad : forall m, kp (go_bad m).
Proof. intros m. unfold go_bad. apply kp_bind; [apply kp_set_msg | intros _; apply kp_set_mode]. Qed.
Lemma kp_set_adler_check : forall v, kp (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply kp_bind; [apply kp_us | intros _; apply kp_uc]. Qed.
#[local] Hint Resolve kp_NEEDBITS kp_BITS kp_HOLD kp_DROPBITS kp_INITBITS kp_BYTEBITS kp_set_mode kp_set_msg kp_go_bad
  kp_set_adler_check : kdb.
Lemma kp_DECODE_k : forall k p index need, kp (DECODE_k k p index need).
Proof. induction k as [|k IH]; intros p index need; cbn [DECODE_k]; kc. Qed.
#[local] Hint Resolve kp_DECODE_k : kdb.
Lemma kp_DECODE1 : forall p n, kp (DECODE1 p n).
Proof. intros p n. apply kp_DECODE_k. Qed.
Lemma kp_DECODE2 : forall p l, kp (DECODE2 p l).
Proof. intros p l. apply kp_DECODE_k. Qed.
Lemma kp_crc_input : forall c, kp (crc_input c).
Proof. intros c w. reflexivity. Qed.
Lemma kp_CRC2 : forall v, kp (CRC2 v).
Proof. intros v. apply kp_us. Qed.
Lemma kp_CRC4 : forall v, kp (CRC4 v).
Proof. intros v. apply kp_us. Qed.
#[local] Hint Resolve kp_DECODE1 kp_DECODE2 kp_crc_input kp_CRC2 kp_CRC4 : kdb.

 
Definition qa {A} (m : AM A) : Prop :=
  forall w, d2rt w = Z_OK -> match m w with ARun _ w' => d2INV w' | ALeave w' => d2LV w' | ARet _ w' => d2DD w' end.

Lemma qa_of_kp : forall {A} (m : AM A), kp m -> qa m.
Proof.
  intros A m Hm w H. specialize (Hm w). destruct (m w); [left | left | contradiction]; rewrite Hm; exact H.
Qed.
Lemma qa_bind : forall {A B} (m : AM A) (f : A -> AM B), kp m -> (forall a, qa (f a)) -> qa (abind m f).
Proof.
  intros A B m f Hm Hf w H. unfold abind. specialize (Hm w).
  destruct (m w) as [a w1|w1|rc w1]; [apply Hf; rewrite Hm; exact H | left; rewrite Hm; exact H | contradiction].
Qed.
Lemma qa_if : forall {A} (b : bool) (m1 m2 : AM A), qa m1 -> qa m2 -> qa (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma qa_DONE : qa arm_DONE.
Proof. intros w H. cbv [arm_DONE abind ur aleave d2LV d2rt wset_r irset_ret w_r ir_ret]. right; left. reflexivity. Qed.
Lemma qa_table : forall ret msg (k : AM unit), qa k ->
  qa (abind (ur (fun r => irset_ret r ret)) (fun _ => if negb (ret =? 0) then go_bad msg else k)).
Proof.
  intros ret msg k Hk w H. cbv beta iota delta [abind ur]. destruct (ret =? 0) eqn:E; cbn [negb].
  - apply Hk. apply Z.eqb_eq in E. exact E.
  - cbv beta iota delta [go_bad set_msg set_mode abind uc us d2INV wset_s wset_c]. right. reflexivity.
Qed.

Create HintDb qdb discriminated.
#[local] Hint Resolve qa_DONE : qdb.

Section D2.
  Variable iv : ivariant.
  Variable fl : Z.

  Lemma kp_aux : forall f, kp (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply kp_us | apply kp_aret]. Qed.
  Lemma kp_set_back : forall v, kp (set_back iv v).
  Proof. intros v. apply kp_aux. Qed.
  Lemma kp_add_back : forall v, kp (add_back iv v).
  Proof. intros v. apply kp_aux. Qed.
  #[local] Hint Resolve kp_aux kp_set_back kp_add_back : kdb.
  Lemma kp_set_lens : forall i v, kp (set_lens i v).
  Proof. intros i v. apply kp_us. Qed.
  Lemma kp_lens_repeat : forall c l, kp (lens_repeat c l).
  Proof. intros c l. apply kp_us. Qed.
  #[local] Hint Resolve kp_set_lens kp_lens_repeat : kdb.
  Lemma kp_codelens_body : kp codelens_body.
  Proof. unfold codelens_body. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_codelens_body : kdb.
  Lemma kp_codelens_while : forall k, kp (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; kc. Qed.
  Lemma kp_lenlens_while1 : forall k, kp (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kc. Qed.
  Lemma kp_lenlens_while2 : forall k, kp (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kc. Qed.
  Lemma kp_name_like : forall f, kp (name_like f).
  Proof. intros f. unfold name_like. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_codelens_while kp_lenlens_while1 kp_lenlens_while2 kp_name_like : kdb.

   
  Lemma kp_LIT : kp arm_LIT.
  Proof. unfold arm_LIT. cbv zeta. kc. Qed.
  Lemma kp_MATCH : kp (arm_MATCH iv).
  Proof. unfold arm_MATCH. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_LIT kp_MATCH : kdb.
  Lemma kp_DISTEXT : kp (arm_DISTEXT iv).
  Proof. unfold arm_DISTEXT. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_DISTEXT : kdb.
  Lemma kp_DIST : kp (arm_DIST iv).
  Proof. unfold arm_DIST. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_DIST : kdb.
  Lemma kp_LENEXT : kp (arm_LENEXT iv).
  Proof. unfold arm_LENEXT. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_LENEXT : kdb.
  Lemma kp_LEN : kp (arm_LEN iv).
  Proof. unfold arm_LEN. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_LEN : kdb.
  Lemma kp_LEN_ : kp (arm_LEN_ iv).
  Proof. unfold arm_LEN_. kc. Qed.
  #[local] Hint Resolve kp_LEN_ : kdb.
  Lemma kp_COPY : kp arm_COPY.
  Proof. unfold arm_COPY. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_COPY : kdb.
  Lemma kp_COPY_ : kp arm_COPY_.
  Proof. unfold arm_COPY_. kc. Qed.
  #[local] Hint Resolve kp_COPY_ : kdb.
  Lemma kp_STORED : kp (arm_STORED iv fl).
  Proof. unfold arm_STORED. cbv zeta. kc. Qed.
  Lemma kp_TYPEDO : kp (arm_TYPEDO iv fl).
  Proof. unfold arm_TYPEDO. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_STORED kp_TYPEDO : kdb.
  Lemma kp_TYPE : kp (arm_TYPE iv fl).
  Proof. unfold arm_TYPE. kc. Qed.
  #[local] Hint Resolve kp_TYPE : kdb.
  Lemma kp_HCRC : kp arm_HCRC.
  Proof. unfold arm_HCRC. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_HCRC : kdb.
  Lemma kp_COMMENT : kp arm_COMMENT.
  Proof. unfold arm_COMMENT. kc. Qed.
  #[local] Hint Resolve kp_COMMENT : kdb.
  Lemma kp_NAME : kp arm_NAME.
  Proof. unfold arm_NAME. kc. Qed.
  #[local] Hint Resolve kp_NAME : kdb.
  Lemma kp_EXTRA : kp arm_EXTRA.
  Proof. unfold arm_EXTRA. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_EXTRA : kdb.
  Lemma kp_EXLEN : kp arm_EXLEN.
  Proof. unfold arm_EXLEN. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_EXLEN : kdb.
  Lemma kp_OS : kp arm_OS.
  Proof. unfold arm_OS. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_OS : kdb.
  Lemma kp_TIME : kp arm_TIME.
  Proof. unfold arm_TIME. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_TIME : kdb.
  Lemma kp_FLAGS : kp arm_FLAGS.
  Proof. unfold arm_FLAGS. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_FLAGS : kdb.
  Lemma kp_HEAD : kp (arm_HEAD iv).
  Proof. unfold arm_HEAD. cbv zeta. kc. Qed.
  #[local] Hint Resolve kp_HEAD : kdb.

   
  Lemma qa_DICT_at : forall w, is_mode (w_s w) = DICT -> d2rt w = Z_OK ->
    match arm_DICT iv fl w with ARun _ w' => d2INV w' | ALeave w' => d2LV w' | ARet _ w' => d2DD w' end.
  Proof.
    intros w E H. unfold arm_DICT. rewrite abind_run. unfold gs at 1. cbv beta iota.
    destruct (is_havedict (w_s w) =? 0) eqn:HD.
    - cbv beta iota delta [abind amodify gr uc areturn]. unfold d2DD. apply GzReadDeadPf.deadst_of.
      right; right; right. split; [exact E | apply Z.eqb_eq in HD; exact HD].
    - assert (KB : kp (abind (set_adler_check iadler32_init) (fun _ => abind (set_mode TYPE) (fun _ => arm_TYPE iv fl))))
        by kc.
      exact (qa_of_kp _ KB w H).
  Qed.
  Lemma qa_DICT_tail : qa (abind (set_mode DICT) (fun _ => arm_DICT iv fl)).
  Proof.
    intros w H. rewrite abind_run. cbv beta iota delta [set_mode us]. apply qa_DICT_at; [reflexivity | exact H].
  Qed.

  Ltac qc1 :=
    lazymatch goal with
    | |- qa (abind (ur (fun r => irset_ret r ?ret)) (fun _ => if negb (?ret =? 0) then go_bad _ else _)) =>
        apply qa_table
    | |- qa (abind (set_mode DICT) (fun _ => arm_DICT _ _)) => apply qa_DICT_tail
    | |- qa (abind _ _) => apply qa_bind; [ | intros ? ]
    | |- qa (if _ then _ else _) => apply qa_if
    | |- qa (match ?x with _ => _ end) => destruct x; cbv beta iota
    | |- qa _ => first [solve [auto with qdb nocore] | apply qa_of_kp]
    end.
  Ltac qc := repeat (first [qc1 | kc1]).

  Lemma qa_LENGTH : qa arm_LENGTH.
  Proof. unfold arm_LENGTH. cbv zeta. qc. Qed.
  #[local] Hint Resolve qa_LENGTH : qdb.
  Lemma qa_CHECK : qa arm_CHECK.
  Proof. unfold arm_CHECK. cbv zeta. qc. Qed.
  #[local] Hint Resolve qa_CHECK : qdb.
  Lemma qa_CODELENS : qa (arm_CODELENS iv fl).
  Proof. unfold arm_CODELENS. cbv zeta. qc. Qed.
  #[local] Hint Resolve qa_CODELENS : qdb.
  Lemma qa_LENLENS : qa (arm_LENLENS iv fl).
  Proof. unfold arm_LENLENS. cbv zeta. qc. Qed.
  #[local] Hint Resolve qa_LENLENS : qdb.
  Lemma qa_TABLE : qa (arm_TABLE iv fl).
  Proof. unfold arm_TABLE. cbv zeta. qc. Qed.
  #[local] Hint Resolve qa_TABLE : qdb.
  Lemma qa_DICTID : qa (arm_DICTID iv fl).
  Proof. unfold arm_DICTID. cbv zeta. qc. Qed.
  #[local] Hint Resolve qa_DICTID : qdb.
End D2.

 
Definition named (m : Z) : bool :=
  (m =? HEAD) || (m =? FLAGS) || (m =? TIME) || (m =? OS) || (m =? EXLEN) || (m =? EXTRA) || (m =? NAME)
  || (m =? COMMENT) || (m =? HCRC) || (m =? DICTID) || (m =? DICT) || (m =? TYPE) || (m =? TYPEDO) || (m =? STORED)
  || (m =? COPY_) || (m =? COPY) || (m =? TABLE) || (m =? LENLENS) || (m =? CODELENS) || (m =? LEN_) || (m =? LEN)
  || (m =? LENEXT) || (m =? DIST) || (m =? DISTEXT) || (m =? MATCH) || (m =? LIT) || (m =? CHECK) || (m =? LENGTH)
  || (m =? DONE) || (m =? BAD) || (m =? MEM).

Lemma named_range : forall k, (k < 32)%nat -> named (16180 + Z.of_nat k) = false -> 16180 + Z.of_nat k = SYNC.
Proof.
  intros k Hk.
  do 32 (destruct k as [|k]; [cbv; intros X; first [reflexivity | discriminate X] |]).
  lia.
Qed.

Lemma sync_dead : forall s, named (is_mode s) = false -> GzReadCarS.deadst s = true.
Proof.
  intros s N. unfold GzReadCarS.deadst, Inflate.inflateStateCheck.
  destruct (Z.ltb_spec (is_mode s) HEAD) as [L|L]; [rewrite !orb_true_r; reflexivity|].
  destruct (Z.ltb_spec SYNC (is_mode s)) as [L2|L2]; [rewrite !orb_true_r; reflexivity|].
  unfold HEAD, SYNC in L, L2.
  assert (EQ : is_mode s = 16180 + Z.of_nat (Z.to_nat (is_mode s - 16180))) by lia.
  rewrite EQ in N.
  pose proof (named_range (Z.to_nat (is_mode s - 16180)) ltac:(lia) N) as ES. rewrite <- EQ in ES.
  rewrite ES. reflexivity.
Qed.

Definition d2Dm (r : ares unit) : Prop :=
  match r with ARun _ w' => d2INV w' | ALeave w' => d2LV w' | ARet _ w' => d2DD w' end.

Lemma Dm_of_qa : forall (m : AM unit) w, qa m -> d2rt w = Z_OK -> d2Dm (m w).
Proof. intros m w Q H. exact (Q w H). Qed.

Lemma d_ok : forall iv fl w, d2rt w = Z_OK -> d2Dm (dispatch iv fl w).
Proof.
  intros iv fl w H. unfold dispatch. rewrite abind_run. unfold gs at 1. cbv beta iota zeta.
  repeat match goal with |- d2Dm ((if ?c then _ else _) _) => destruct c eqn:?; cbv beta iota end.
  all: lazymatch goal with
       | |- d2Dm (arm_DICT _ _ _) =>
           match goal with E : (_ =? DICT) = true |- _ => exact (qa_DICT_at iv fl w (proj1 (Z.eqb_eq _ _) E) H) end
       | |- d2Dm (arm_BAD _) =>
           match goal with E : (_ =? BAD) = true |- _ =>
             cbv [arm_BAD abind ur aleave d2Dm d2LV wset_r]; right; right; exact (proj1 (Z.eqb_eq _ _) E) end
       | |- d2Dm (arm_MEM _) =>
           match goal with E : (_ =? MEM) = true |- _ =>
             cbv [arm_MEM areturn d2Dm d2DD]; apply GzReadDeadPf.deadst_of; right; left; exact (proj1 (Z.eqb_eq _ _) E) end
       | |- d2Dm (arm_SYNC _) =>
           cbv [arm_SYNC areturn d2Dm d2DD]; apply sync_dead; unfold named;
           repeat match goal with E : (_ =? _) = false |- _ => rewrite E; clear E end; reflexivity
       | |- d2Dm (?m ?x) =>
           apply Dm_of_qa; [ | exact H ];
           lazymatch m with
           | context [arm_LENGTH] => apply qa_LENGTH
           | context [arm_CHECK] => apply qa_CHECK
           | context [arm_CODELENS] => apply qa_CODELENS
           | context [arm_LENLENS] => apply qa_LENLENS
           | context [arm_TABLE] => apply qa_TABLE
           | context [arm_DICTID] => apply qa_DICTID
           | context [arm_DONE] => apply qa_DONE
           | context [arm_HEAD] => apply qa_of_kp; apply kp_HEAD
           | context [arm_FLAGS] => apply qa_of_kp; apply kp_FLAGS
           | context [arm_TIME] => apply qa_of_kp; apply kp_TIME
           | context [arm_OS] => apply qa_of_kp; apply kp_OS
           | context [arm_EXLEN] => apply qa_of_kp; apply kp_EXLEN
           | context [arm_EXTRA] => apply qa_of_kp; apply kp_EXTRA
           | context [arm_NAME] => apply qa_of_kp; apply kp_NAME
           | context [arm_COMMENT] => apply qa_of_kp; apply kp_COMMENT
           | context [arm_HCRC] => apply qa_of_kp; apply kp_HCRC
           | context [arm_TYPEDO] => apply qa_of_kp; apply kp_TYPEDO
           | context [arm_TYPE] => apply qa_of_kp; apply kp_TYPE
           | context [arm_STORED] => apply qa_of_kp; apply kp_STORED
           | context [arm_COPY_] => apply qa_of_kp; apply kp_COPY_
           | context [arm_COPY] => apply qa_of_kp; apply kp_COPY
           | context [arm_LEN_] => apply qa_of_kp; apply kp_LEN_
           | context [arm_LENEXT] => apply qa_of_kp; apply kp_LENEXT
           | context [arm_LEN] => apply qa_of_kp; apply kp_LEN
           | context [arm_DISTEXT] => apply qa_of_kp; apply kp_DISTEXT
           | context [arm_DIST] => apply qa_of_kp; apply kp_DIST
           | context [arm_MATCH] => apply qa_of_kp; apply kp_MATCH
           | context [arm_LIT] => apply qa_of_kp; apply kp_LIT
           end
       end.
Qed.

 
Definition rth (x : hw) : Z := d2rt (fst x).
Definition kh {A} (m : AMH A) : Prop :=
  forall x, match m x with HRun _ x' => rth x' = rth x | HLeave x' => rth x' = rth x | HRet _ _ => False end.

Lemma kh_bind : forall {A B} (m : AMH A) (f : A -> AMH B), kh m -> (forall a, kh (f a)) -> kh (hbind m f).
Proof.
  intros A B m f Hm Hf x. unfold hbind. specialize (Hm x).
  destruct (m x) as [a x1|x1|rc x1]; [|exact Hm|contradiction].
  specialize (Hf a x1). destruct (f a x1) as [b x2|x2|rc x2]; [rewrite Hf; exact Hm | rewrite Hf; exact Hm | exact Hf].
Qed.
Lemma kh_if : forall {A} (b : bool) (m1 m2 : AMH A), kh m1 -> kh m2 -> kh (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma kh_hret : forall {A} (a : A), kh (hret a).
Proof. intros A a x. reflexivity. Qed.
Lemma kh_hgs : forall {A} (f : inflate_state -> A), kh (hgs f).
Proof. intros A f x. reflexivity. Qed.
Lemma kh_hgr : forall {A} (f : iregs -> A), kh (hgr f).
Proof. intros A f x. reflexivity. Qed.
Lemma kh_hgw : kh hgw.
Proof. intros x. reflexivity. Qed.
Lemma kh_hgh : kh hgh.
Proof. intros x. reflexivity. Qed.
Lemma kh_hleave : forall {A}, kh (@hleave A).
Proof. intros A x. reflexivity. Qed.
Lemma kh_head_upd : forall f, kh (head_upd f).
Proof. intros f [w h]. unfold head_upd. cbv beta iota. destruct (is_head (w_s w) =? 0); reflexivity. Qed.
Lemma kh_hlift : forall {A} (m : AM A), kp m -> kh (hlift m).
Proof.
  intros A m Hm [w h]. unfold hlift. cbv beta iota. specialize (Hm w).
  destruct (m w); [exact Hm | exact Hm | contradiction].
Qed.
Lemma kh_hus : forall f, kh (hus f).
Proof. intros f. apply kh_hlift. apply kp_us. Qed.
Lemma kh_hur : forall f, (forall r, ir_ret (f r) = ir_ret r) -> kh (hur f).
Proof. intros f H. apply kh_hlift. apply kp_ur. exact H. Qed.

Create HintDb khdb discriminated.
#[local] Hint Resolve kh_hret kh_hgs kh_hgr kh_hgw kh_hgh kh_hleave kh_head_upd kh_hus : khdb.

Ltac khc1 :=
  lazymatch goal with
  | |- kh (hbind _ _) => apply kh_bind; [ | intros ? ]
  | |- kh (if _ then _ else _) => apply kh_if
  | |- kh (match ?x with _ => _ end) => destruct x; cbv beta iota
  | |- kh (hur _) => apply kh_hur; intros ?; reflexivity
  | |- kh (hlift _) => apply kh_hlift
  | |- kh _ => solve [auto with khdb nocore]
  end.
Ltac khc := repeat (first [khc1 | kc1]).

Section D2H.
  Variable iv : ivariant.
  Variable fl : Z.
  #[local] Hint Resolve kp_NEEDBITS kp_BITS kp_HOLD kp_DROPBITS kp_INITBITS kp_BYTEBITS kp_set_mode kp_set_msg
    kp_go_bad kp_set_adler_check kp_crc_input kp_CRC2 kp_CRC4 kp_aux : kdb.

  Lemma kh_HCRC : kh harm_HCRC.
  Proof. unfold harm_HCRC. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_HCRC : khdb.
  Lemma kh_hname_like : forall flag getb getmax setb, kh (hname_like flag getb getmax setb).
  Proof. intros flag getb getmax setb. unfold hname_like. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_hname_like : khdb.
  Lemma kh_COMMENT : kh harm_COMMENT.
  Proof. unfold harm_COMMENT. khc. Qed.
  #[local] Hint Resolve kh_COMMENT : khdb.
  Lemma kh_NAME : kh harm_NAME.
  Proof. unfold harm_NAME. khc. Qed.
  #[local] Hint Resolve kh_NAME : khdb.
  Lemma kh_EXTRA : kh harm_EXTRA.
  Proof. unfold harm_EXTRA. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_EXTRA : khdb.
  Lemma kh_EXLEN : kh harm_EXLEN.
  Proof. unfold harm_EXLEN. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_EXLEN : khdb.
  Lemma kh_OS : kh harm_OS.
  Proof. unfold harm_OS. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_OS : khdb.
  Lemma kh_TIME : kh harm_TIME.
  Proof. unfold harm_TIME. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_TIME : khdb.
  Lemma kh_FLAGS : kh harm_FLAGS.
  Proof. unfold harm_FLAGS. cbv zeta. khc. Qed.
  #[local] Hint Resolve kh_FLAGS : khdb.
  Lemma kh_HEAD : kh (harm_HEAD iv).
  Proof. unfold harm_HEAD. cbv zeta. khc. Qed.
End D2H.

Definition d2DHm (r : hres unit) : Prop :=
  match r with HRun _ x' => d2INV (fst x') | HLeave x' => d2LV (fst x') | HRet _ x' => d2DD (fst x') end.

Lemma kh_DHm : forall (m : AMH unit) x, kh m -> rth x = Z_OK -> d2DHm (m x).
Proof.
  intros m x Km H. specialize (Km x). unfold d2DHm, d2INV, d2LV.
  destruct (m x) as [a x'|x'|rc x']; [left | left | contradiction]; unfold rth in Km, H; rewrite Km; exact H.
Qed.

Lemma dh_ok : forall iv fl w hd, d2INV w -> d2DHm (dispatch_h iv fl (w, hd)).
Proof.
  intros iv fl w hd [H|B].
  2:{ rewrite (GzReadDeadPf.dh_BAD iv fl w hd B). cbv [d2DHm d2LV fst]. right; right. exact B. }
  unfold dispatch_h, hbind, hgs. cbn [fst].
  repeat match goal with |- d2DHm ((if ?c then _ else _) _) => destruct c eqn:?; cbv beta iota end.
  all: lazymatch goal with
       | |- d2DHm (hlift _ _) =>
           unfold hlift; cbv beta iota zeta; pose proof (d_ok iv fl w H) as D; unfold d2Dm in D;
           destruct (dispatch iv fl w); exact D
       | |- d2DHm (?m ?x) =>
           apply kh_DHm; [ first [ apply kh_HEAD | apply kh_FLAGS | apply kh_TIME | apply kh_OS | apply kh_EXLEN
                                 | apply kh_EXTRA | apply kh_NAME | apply kh_COMMENT | apply kh_HCRC ] | exact H ]
       end.
Qed.

 
Definition d2L (r : istop * hw) : Prop :=
  match fst r with SLeave => d2LV (fst (snd r)) | SRet _ => d2DD (fst (snd r)) end.

Lemma ilh_ok : forall iv fl x, d2INV (fst x) -> d2L (inf_loop_h iv fl x).
Proof.
  intros iv fl x H0. unfold inf_loop_h. cbv beta.
  generalize (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64)) as n. intros n.
  remember (Z.to_nat n) as k eqn:Ek. revert n x H0 Ek. induction k as [|k IH]; intros n x H0 Ek.
  - rewrite ZIface.iterZ_le0 by lia. cbv [d2L fst snd]. destruct H0 as [H0|H0]; [left; exact H0 | right; right; exact H0].
  - rewrite ZIface.iterZ_step by lia. destruct x as [w hd]. cbv beta.
    pose proof (dh_ok iv fl w hd H0) as D. unfold d2DHm in D.
    destruct (dispatch_h iv fl (w, hd)) as [a x'|x'|rc x'].
    + apply (IH (n - 1) x' D). lia.
    + exact D.
    + exact D.
Qed.

 
Definition errl : list Z := [Z_DATA_ERROR; Z_MEM_ERROR; Z_STREAM_ERROR; Z_NEED_DICT].
Lemma errl_ok : ~ In Z_OK errl.
Proof. cbv. intros R. repeat (destruct R as [R|R]; [discriminate R|]). exact R. Qed.
Lemma errl_buf : ~ In Z_BUF_ERROR errl.
Proof. cbv. intros R. repeat (destruct R as [R|R]; [discriminate R|]). exact R. Qed.
Lemma errl_se : ~ In Z_STREAM_END errl.
Proof. cbv. intros R. repeat (destruct R as [R|R]; [discriminate R|]). exact R. Qed.

Lemma lvret_bad : forall fl w, d2LV w -> In (InflateHmBridge.lv_ret fl w) errl -> is_mode (w_s w) = BAD.
Proof.
  intros fl w L R. destruct L as [L|[L|L]]; [exfalso | exfalso | exact L].
  - unfold InflateHmBridge.lv_ret in R. unfold d2rt in L. rewrite L in R.
    destruct (((InflateHmBridge.lv_in w =? 0) && (InflateHmBridge.lv_out w =? 0)) || (fl =? Z_FINISH));
      [exact (errl_buf R) | exact (errl_ok R)].
  - unfold InflateHmBridge.lv_ret in R. unfold d2rt in L. rewrite L in R.
    destruct (((InflateHmBridge.lv_in w =? 0) && (InflateHmBridge.lv_out w =? 0)) || (fl =? Z_FINISH));
      exact (errl_se R).
Qed.

Lemma dead_none : forall w, GzReadCarS.deadst (iset_mode (fst (InflateHmBridge.lv_pre w)) MEM) = true.
Proof. intros w. apply GzReadDeadPf.deadst_of. right; left. reflexivity. Qed.
Lemma dead_some : forall fl w a s', InflateHmBridge.lv_so fl w a = Some s' -> d2LV w ->
  In (InflateHmBridge.lv_ret fl w) errl -> GzReadCarS.deadst s' = true.
Proof.
  intros fl w a s' ES L R. apply GzReadDeadPf.deadst_of. left.
  rewrite (InflateHmBridge.lv_so_mode fl w a s' ES). exact (lvret_bad fl w L R).
Qed.

Lemma fin_some : forall fl w s', InflateHmBridge.lv_fin fl w (Some s')
  = (s', InflateState.zret_of_icall (snd (InflateHmBridge.lv_pre w)) (InflateHmBridge.lv_ret fl w)).
Proof. intros fl w s'. reflexivity. Qed.
Lemma fin_none : forall fl w, InflateHmBridge.lv_fin fl w None
  = (iset_mode (fst (InflateHmBridge.lv_pre w)) MEM, InflateState.zret_of_icall (snd (InflateHmBridge.lv_pre w)) Z_MEM_ERROR).
Proof. intros fl w. reflexivity. Qed.
Lemma fst_pair2 : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pair2 : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

Lemma leave_dead' : forall fl w a, d2LV w ->
  In (zr_rc (snd (InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a)))) errl ->
  GzReadCarS.deadst (fst (InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a))) = true.
Proof.
  intros fl w a L R.
  destruct (InflateHmBridge.lv_so fl w a) as [s'|] eqn:ES.
  - rewrite (fin_some fl w s') in R |- *. rewrite snd_pair2 in R. rewrite fst_pair2.
    rewrite GzReadDeadPf.rc_of in R. exact (dead_some fl w a s' ES L R).
  - rewrite (fin_none fl w). rewrite fst_pair2. exact (dead_none w).
Qed.

Lemma leave_dead : forall fl w a st' zr,
  (st', zr) = InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a) -> d2LV w ->
  In (zr_rc zr) [Z_DATA_ERROR; Z_MEM_ERROR; Z_STREAM_ERROR; Z_NEED_DICT] -> GzReadCarS.deadst st' = true.
Proof.
  intros fl w a st' zr EX L R.
  assert (S1 : st' = fst (InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a))) by (rewrite <- EX; reflexivity).
  assert (S2 : zr = snd (InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a))) by (rewrite <- EX; reflexivity).
  rewrite S1. rewrite S2 in R. exact (leave_dead' fl w a L R).
Qed.

 
Lemma gz_inflate_hm_errdead : GzReadCarS.gz_inflate_hm_errdead_stmt.
Proof.
  intros St hooks st zc fl hd g st' zr hd' g' Hm Hrc.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  - unfold InflateHead.inflate_hm in Hm. rewrite C in Hm. unfold ZIface.sret in Hm.
    injection Hm as E1 E2 E3 E4. subst st'. unfold GzReadCarS.deadst. rewrite C, orb_true_r. reflexivity.
  - rewrite (InflateHmBridge.inflate_hm_went ivar_16 hooks st zc fl hd C) in Hm.
    assert (I0 : d2INV (InflateHmBridge.went st zc)).
    { left. unfold d2rt, InflateHmBridge.went. destruct (is_mode st =? TYPE); reflexivity. }
    pose proof (ilh_ok ivar_16 fl (InflateHmBridge.went st zc, hd) I0) as L.
    revert Hm L. destruct (inf_loop_h ivar_16 fl (InflateHmBridge.went st zc, hd)) as [stop [w1 hd1]].
    intros Hm L. cbv beta iota in Hm. unfold d2L in L. cbn [fst snd] in L.
    destruct stop as [|rc].
    + unfold ZIface.sbind in Hm.
      destruct (InflateHead.inf_leave_h hooks fl w1 g) as [[x g1]| | |] eqn:ELV; cbn [Prog.mbind] in Hm; try discriminate.
      unfold ZIface.sret in Hm. cbn [fst snd] in Hm. injection Hm as E1 E2 E3. subst x.
      destruct (InflateHmBridge.inf_leave_h_ret hooks fl w1 g (st', zr) g1 ELV) as [a EX].
      exact (leave_dead fl w1 a st' zr EX L Hrc).
    + unfold ZIface.sret in Hm. injection Hm as E1 E2 E3 E4. subst st'. exact L.
Qed.
