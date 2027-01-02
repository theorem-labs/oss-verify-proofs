(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (Part D, SEQ_INFL16,          ,           ): inflate's loop keeps the call's input array and data_type. No arm
   writes them (the arms write msg, adler, total_out, outbuf and the next / avail positions only), so after the loop they
   are the ones the call came in with. SEQ_INFL16 needs both:
   - data_type on the paths whose result carries the loop's call record as is (the NEED_DICT / MEM / SYNC returns and the
     leave's MEM path): the garbage congruence's WEQ lets the second run's data_type float;
   - the input array to take the two padded runs (InflateInvC.wpad) back to the plain call records: arr_pad4 is not
     injective, so WEQ of the padded records alone does not give equal plain inputs.
   A one-sided invariant over the AM monad, arm by arm in InflatePad's order: [dkeep m] says no run of [m] moves the
   call's frame [cfr]; values are free, so a bind's continuation is taken at every value. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflatePad.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** the work record a run ends in *)
Definition aw {A} (a : ares A) : iw := match a with ARun _ w => w | ALeave w => w | ARet _ w => w end.
(** the call's frame: its input array and data_type *)
Definition cfr (c : icall) : arr * Z := (ic_input c, ic_data_type c).
(** no run of [m] moves the call's frame *)
Definition dkeep {A} (m : AM A) : Prop := forall w, cfr (w_c (aw (m w))) = cfr (w_c w).

Lemma dk_bind : forall {A B} (m : AM A) (f : A -> AM B), dkeep m -> (forall a, dkeep (f a)) -> dkeep (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; cbn [aw] in Hm |- *; [rewrite (Hf a w'); exact Hm | exact Hm | exact Hm].
Qed.
Lemma dk_ret : forall {A} (a : A), dkeep (aret a).          Proof. intros A a w. reflexivity. Qed.
Lemma dk_leave : forall {A}, dkeep (@aleave A).             Proof. intros A w. reflexivity. Qed.
Lemma dk_return : forall {A} rc, dkeep (@areturn A rc).     Proof. intros A rc w. reflexivity. Qed.
Lemma dk_aget : dkeep aget.                                 Proof. intros w. reflexivity. Qed.
Lemma dk_agets : forall {A} (f : iw -> A), dkeep (agets f). Proof. intros A f w. reflexivity. Qed.
Lemma dk_gs : forall {A} (f : inflate_state -> A), dkeep (gs f). Proof. intros A f w. reflexivity. Qed.
Lemma dk_gc : forall {A} (f : icall -> A), dkeep (gc f).    Proof. intros A f w. reflexivity. Qed.
Lemma dk_gr : forall {A} (f : iregs -> A), dkeep (gr f).    Proof. intros A f w. reflexivity. Qed.
Lemma dk_us : forall f, dkeep (us f).                       Proof. intros f w. reflexivity. Qed.
Lemma dk_ur : forall f, dkeep (ur f).                       Proof. intros f w. reflexivity. Qed.
Lemma dk_uc : forall f, (forall c, cfr (f c) = cfr c) -> dkeep (uc f).
Proof. intros f H w. exact (H (w_c w)). Qed.
Lemma dk_amodify : forall f, (forall w, cfr (w_c (f w)) = cfr (w_c w)) -> dkeep (amodify f).
Proof. intros f H w. exact (H w). Qed.
Lemma dk_PULLBYTE : dkeep PULLBYTE.
Proof. intros [s c r]. unfold PULLBYTE. cbv zeta. cbn [w_r]. destruct (ir_have r =? 0); reflexivity. Qed.
Lemma dk_crc_input : forall copy, dkeep (crc_input copy).
Proof. intros copy w. reflexivity. Qed.
Lemma dk_NEEDBITS_k : forall k n, dkeep (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply dk_ret|].
  apply dk_bind; [apply dk_gr|]. intros b. destruct (b <? n); [| apply dk_ret].
  apply dk_bind; [exact dk_PULLBYTE | intros _; apply IH].
Qed.
Lemma dk_DECODE_k : forall k p index need, dkeep (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k]; unfold HOLD.
  - apply dk_bind; [apply dk_gr | intros h; apply dk_gs].
  - apply dk_bind; [apply dk_gr | intros h]. apply dk_bind; [apply dk_gr | intros b]. apply dk_bind; [apply dk_gs | intros e].
    destruct (need e <=? b); [apply dk_ret|]. apply dk_bind; [exact dk_PULLBYTE | intros _; apply IH].
Qed.

(** the decomposition: binds at every value, both sides of an if, every case of a match; the leaves by head symbol *)
Ltac dk_hyp := match goal with H : dkeep ?a |- dkeep ?b => constr_eq a b; exact H end.
Ltac dk_leaf :=
  lazymatch goal with
  | |- dkeep (aret _) => apply dk_ret
  | |- dkeep aleave => apply dk_leave
  | |- dkeep (areturn _) => apply dk_return
  | |- dkeep aget => apply dk_aget
  | |- dkeep (agets _) => apply dk_agets
  | |- dkeep (gs _) => apply dk_gs
  | |- dkeep (gc _) => apply dk_gc
  | |- dkeep (gr _) => apply dk_gr
  | |- dkeep (us _) => apply dk_us
  | |- dkeep (ur _) => apply dk_ur
  | |- dkeep (uc _) => apply dk_uc; intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity
  | |- dkeep PULLBYTE => exact dk_PULLBYTE
  | |- dkeep (crc_input _) => apply dk_crc_input
  | |- dkeep (NEEDBITS_k _ _) => apply dk_NEEDBITS_k
  | |- dkeep (DECODE_k _ _ _ _) => apply dk_DECODE_k
  | |- dkeep (amodify _) => apply dk_amodify; intros [? [? ? ? ? ? ? ? ? ? ? ?] ?]; reflexivity
  | |- dkeep (fun _ => _) =>
      intros [?s ?c ?r]; cbv beta;
      repeat match goal with |- context [match ?t with _ => _ end] => destruct t end; reflexivity
  | |- _ => dk_hyp
  end.
Ltac dk_t :=
  repeat first
    [ solve [dk_hyp]
    | match goal with |- dkeep (if ?b then _ else _) => destruct b end
    | match goal with |- dkeep (match ?t with _ => _ end) => destruct t end
    | lazymatch goal with |- dkeep (abind _ _) => apply dk_bind; [| intros ?] end
    | solve [dk_leaf]
    | progress unfold NEEDBITS, BITS, HOLD, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad, set_adler_check,
                      CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat, name_like ].

(** inflate_fast writes the call's outbuf, positions and msg only *)
Lemma dk_inflate_fast : forall w, cfr (w_c (inflate_fast w)) = cfr (w_c w).
Proof.
  intros w. rewrite InflatePad.inflate_fast_eq. destruct (iterZ _ _ _ _) as [f mm]. unfold InflatePad.fast_fin. cbv zeta.
  destruct mm as [[mode [msg|]]|]; reflexivity.
Qed.
Lemma dk_fastmod : dkeep (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. apply dk_amodify. intros w. cbn [LOAD w_c wset_r]. rewrite dk_inflate_fast. destruct w as [s c r]. reflexivity. Qed.

Section ArmsDk.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac dk_arm := dk_t.

  Lemma dk_arm_DONE : dkeep arm_DONE.                    Proof. unfold arm_DONE. dk_arm. Qed.
  Lemma dk_arm_HCRC : dkeep arm_HCRC.                    Proof. unfold arm_HCRC. dk_arm. Qed.
  Lemma dk_arm_COMMENT : dkeep arm_COMMENT.              Proof. pose proof dk_arm_HCRC. unfold arm_COMMENT. dk_arm. Qed.
  Lemma dk_arm_NAME : dkeep arm_NAME.                    Proof. pose proof dk_arm_COMMENT. unfold arm_NAME. dk_arm. Qed.
  Lemma dk_arm_EXTRA : dkeep arm_EXTRA.                  Proof. pose proof dk_arm_NAME. unfold arm_EXTRA. dk_arm. Qed.
  Lemma dk_arm_EXLEN : dkeep arm_EXLEN.                  Proof. pose proof dk_arm_EXTRA. unfold arm_EXLEN. dk_arm. Qed.
  Lemma dk_arm_OS : dkeep arm_OS.                        Proof. pose proof dk_arm_EXLEN. unfold arm_OS. dk_arm. Qed.
  Lemma dk_arm_TIME : dkeep arm_TIME.                    Proof. pose proof dk_arm_OS. unfold arm_TIME. dk_arm. Qed.
  Lemma dk_arm_FLAGS : dkeep arm_FLAGS.                  Proof. pose proof dk_arm_TIME. unfold arm_FLAGS. dk_arm. Qed.
  Lemma dk_arm_BAD : dkeep arm_BAD.                      Proof. unfold arm_BAD. dk_arm. Qed.
  Lemma dk_arm_MEM : dkeep arm_MEM.                      Proof. unfold arm_MEM. dk_arm. Qed.
  Lemma dk_arm_SYNC : dkeep arm_SYNC.                    Proof. unfold arm_SYNC. dk_arm. Qed.
  Lemma dk_arm_LENGTH : dkeep arm_LENGTH.                Proof. pose proof dk_arm_DONE. unfold arm_LENGTH. dk_arm. Qed.
  Lemma dk_arm_CHECK : dkeep arm_CHECK.                  Proof. pose proof dk_arm_LENGTH. unfold arm_CHECK. dk_arm. Qed.
  Lemma dk_arm_COPY : dkeep arm_COPY.                    Proof. unfold arm_COPY. dk_arm. Qed.
  Lemma dk_arm_COPY_ : dkeep arm_COPY_.                  Proof. pose proof dk_arm_COPY. unfold arm_COPY_. dk_arm. Qed.
  Lemma dk_arm_STORED : dkeep (arm_STORED iv flush).     Proof. pose proof dk_arm_COPY_. unfold arm_STORED. dk_arm. Qed.
  Lemma dk_arm_TYPEDO : dkeep (arm_TYPEDO iv flush).     Proof. unfold arm_TYPEDO. dk_arm. Qed.
  Lemma dk_arm_TYPE : dkeep (arm_TYPE iv flush).         Proof. pose proof dk_arm_TYPEDO. unfold arm_TYPE. dk_arm. Qed.
  Lemma dk_arm_DICT : dkeep (arm_DICT iv flush).         Proof. pose proof dk_arm_TYPE. unfold arm_DICT. dk_arm. Qed.
  Lemma dk_arm_DICTID : dkeep (arm_DICTID iv flush).     Proof. pose proof dk_arm_DICT. unfold arm_DICTID. dk_arm. Qed.
  Lemma dk_arm_HEAD : dkeep (arm_HEAD iv).               Proof. unfold arm_HEAD. dk_arm. Qed.
  Lemma dk_arm_LIT : dkeep arm_LIT.                      Proof. unfold arm_LIT. dk_arm. Qed.

  Ltac dk_arm3 := dk_t.

  Lemma dk_arm_MATCH : dkeep (arm_MATCH iv).             Proof. unfold arm_MATCH. dk_arm3. Qed.
  Lemma dk_arm_DISTEXT : dkeep (arm_DISTEXT iv).         Proof. pose proof dk_arm_MATCH. unfold arm_DISTEXT. dk_arm3. Qed.
  Lemma dk_arm_DIST : dkeep (arm_DIST iv).               Proof. pose proof dk_arm_DISTEXT. unfold arm_DIST. dk_arm3. Qed.
  Lemma dk_arm_LENEXT : dkeep (arm_LENEXT iv).           Proof. pose proof dk_arm_DIST. unfold arm_LENEXT. dk_arm3. Qed.
  Lemma dk_lenlens_while1 : forall k, dkeep (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; dk_arm3. Qed.
  Lemma dk_lenlens_while2 : forall k, dkeep (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; dk_arm3. Qed.
  Lemma dk_codelens_body : dkeep codelens_body.          Proof. unfold codelens_body. dk_arm3. Qed.
  Lemma dk_codelens_while : forall k, dkeep (codelens_while k).
  Proof. pose proof dk_codelens_body. induction k as [|k IH]; cbn [codelens_while]; dk_arm3. Qed.
  Lemma dk_arm_LEN : dkeep (arm_LEN iv).
  Proof. pose proof dk_arm_LENEXT. pose proof dk_fastmod. unfold arm_LEN. dk_arm3. Qed.
  Lemma dk_arm_LEN_ : dkeep (arm_LEN_ iv).               Proof. pose proof dk_arm_LEN. unfold arm_LEN_. dk_arm3. Qed.
  Lemma dk_arm_CODELENS : dkeep (arm_CODELENS iv flush).
  Proof. pose proof dk_arm_LEN_. pose proof (dk_codelens_while 321). unfold arm_CODELENS. dk_arm3. Qed.
  Lemma dk_arm_LENLENS : dkeep (arm_LENLENS iv flush).
  Proof. pose proof dk_arm_CODELENS. pose proof (dk_lenlens_while1 19). pose proof (dk_lenlens_while2 19). unfold arm_LENLENS. dk_arm3. Qed.
  Lemma dk_arm_TABLE : dkeep (arm_TABLE iv flush).       Proof. pose proof dk_arm_LENLENS. unfold arm_TABLE. dk_arm3. Qed.

  Lemma dk_dispatch : dkeep (dispatch iv flush).
  Proof.
    pose proof dk_arm_HEAD. pose proof dk_arm_FLAGS. pose proof dk_arm_TIME. pose proof dk_arm_OS. pose proof dk_arm_EXLEN.
    pose proof dk_arm_EXTRA. pose proof dk_arm_NAME. pose proof dk_arm_COMMENT. pose proof dk_arm_HCRC.
    pose proof dk_arm_DICTID. pose proof dk_arm_DICT. pose proof dk_arm_TYPE. pose proof dk_arm_TYPEDO.
    pose proof dk_arm_STORED. pose proof dk_arm_COPY_. pose proof dk_arm_COPY. pose proof dk_arm_TABLE.
    pose proof dk_arm_LENLENS. pose proof dk_arm_CODELENS. pose proof dk_arm_LEN_. pose proof dk_arm_LEN.
    pose proof dk_arm_LENEXT. pose proof dk_arm_DIST. pose proof dk_arm_DISTEXT. pose proof dk_arm_MATCH.
    pose proof dk_arm_LIT. pose proof dk_arm_CHECK. pose proof dk_arm_LENGTH. pose proof dk_arm_DONE.
    pose proof dk_arm_BAD. pose proof dk_arm_MEM. pose proof dk_arm_SYNC.
    unfold dispatch. dk_t.
  Qed.
End ArmsDk.

Lemma iterK_nat_inv : forall {A B} (P : A -> Prop) (Q : B -> Prop) n (f : A -> A + B) a,
  (forall a, P a -> match f a with inl x => P x | inr b => Q b end) -> P a ->
  match iterK_nat n f a with inl x => P x | inr b => Q b end.
Proof.
  intros A B P Q n. induction n as [|n IH]; intros f a H Pa; cbn [iterK_nat]; [exact Pa|].
  pose proof (H a Pa) as Hs. destruct (f a) as [x|b]; [apply IH; assumption | exact Hs].
Qed.

(** THE FRAME: inflate's loop keeps the call's input array and data_type *)
Theorem inf_loop_cfr : forall (iv : ivariant) (flush : Z) (w : iw), cfr (w_c (snd (inf_loop iv flush w))) = cfr (w_c w).
Proof.
  intros iv flush w. unfold inf_loop. rewrite iterZ_nat.
  set (F0 := cfr (w_c w)).
  match goal with |- context [iterK_nat ?n ?f w] =>
    pose proof (iterK_nat_inv (fun a => cfr (w_c a) = F0) (fun b : istop * iw => cfr (w_c (snd b)) = F0) n f w) as G end.
  destruct (iterK_nat _ _ w) as [x|b]; apply G; try reflexivity; clear G.
  all: intros a Ha; pose proof (dk_dispatch iv flush a) as K;
       destruct (dispatch iv flush a) as [u w'|w'|rc w']; cbn [aw snd] in K |- *; congruence.
Qed.
Corollary inf_loop_input : forall (iv : ivariant) (flush : Z) (w : iw),
  ic_input (w_c (snd (inf_loop iv flush w))) = ic_input (w_c w).
Proof. intros iv flush w. exact (f_equal fst (inf_loop_cfr iv flush w)). Qed.
Corollary inf_loop_dt : forall (iv : ivariant) (flush : Z) (w : iw),
  ic_data_type (w_c (snd (inf_loop iv flush w))) = ic_data_type (w_c w).
Proof. intros iv flush w. exact (f_equal snd (inf_loop_cfr iv flush w)). Qed.
(* LIA_LEAK firewall: InflatePad, loaded above, loads InflateInvKit, which sets zify's division flag to false; every
   loader of this file gets back the default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
