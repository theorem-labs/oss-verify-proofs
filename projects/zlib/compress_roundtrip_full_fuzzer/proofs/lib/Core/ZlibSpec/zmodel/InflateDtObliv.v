(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * spec/zmodel/InflateDtObliv: the inflate loop never reads the call's data_type (       ,           ; HNE-2,
    both builds). gzio's zri (D4 core change 3) leaves the z_stream's data_type word as junk, so a machine walk runs
    the model at memory's word while gzio's gi_inflate runs it at the istate's. [kD m]: the program commutes with
    [sdt] (the call record with data_type := d). It holds for every primitive the arms use, for inflate_fast
    (it reads the call through LOAD-like fields only), for every arm and so for [dispatch] and [inf_loop]. The
    framework is InflatePadObliv's (HL commutation, automation by arm), without its pre / post conditions.
    LIA-NEUTRAL: loads only Prog / ZIface / InflateState / Inftrees / InflateFast / InflateArms. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Section Dt.
Variable d : Z.

Definition cdt (c : icall) : icall := icset_data_type c d.
Definition sdt (w : iw) : iw := mkW (w_s w) (cdt (w_c w)) (w_r w).
Definition fdt {A} (x : ares A) : ares A :=
  match x with ARun a w => ARun a (sdt w) | ALeave w => ALeave (sdt w) | ARet rc w => ARet rc (sdt w) end.

Definition kD {A} (m : AM A) : Prop := forall w, m (sdt w) = fdt (m w).

Lemma kD_bind : forall {A B} (m : AM A) (f : A -> AM B), kD m -> (forall a, kD (f a)) -> kD (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. rewrite Hm. destruct (m w) as [a w'|w'|rc w']; cbn [fdt]; [apply Hf | reflexivity ..].
Qed.
Lemma kD_if : forall {A} (b : bool) (m1 m2 : AM A), kD m1 -> kD m2 -> kD (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma kD_aret : forall {A} (a : A), kD (aret a). Proof. intros A a w. reflexivity. Qed.
Lemma kD_gs : forall {A} (f : inflate_state -> A), kD (gs f). Proof. intros A f w. reflexivity. Qed.
Lemma kD_gr : forall {A} (f : iregs -> A), kD (gr f). Proof. intros A f w. reflexivity. Qed.
Lemma kD_us : forall f, kD (us f). Proof. intros f w. reflexivity. Qed.
Lemma kD_ur : forall f, kD (ur f). Proof. intros f w. reflexivity. Qed.
Lemma kD_gc : forall {A} (f : icall -> A), (forall c, f (cdt c) = f c) -> kD (gc f).
Proof. intros A f Hf w. unfold gc. cbn [sdt w_c]. rewrite Hf. reflexivity. Qed.
Lemma kD_uc : forall f, (forall c, f (cdt c) = cdt (f c)) -> kD (uc f).
Proof. intros f Hf w. unfold uc, wset_c. cbn [sdt w_s w_c w_r]. rewrite Hf. reflexivity. Qed.
Lemma kD_amodify : forall F, (forall w, F (sdt w) = sdt (F w)) -> kD (amodify F).
Proof. intros F HF w. unfold amodify. rewrite HF. reflexivity. Qed.
Lemma kD_areturn : forall {A} rc, kD (@areturn A rc). Proof. intros A rc w. reflexivity. Qed.
Lemma kD_aleave : forall {A}, kD (@aleave A). Proof. intros A w. reflexivity. Qed.

(** a call update or read that leaves data_type alone commutes with sdt *)
Ltac cdt_eq := intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity.

Lemma RESTORE_dt : forall w, RESTORE (sdt w) = sdt (RESTORE w).
Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] r]. reflexivity. Qed.
Lemma LOAD_dt : forall w, LOAD (sdt w) = sdt (LOAD w).
Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] r]. reflexivity. Qed.

(** inflate_fast reads the call's input, positions and buffer only; its loop never sees data_type *)
Lemma fast_dt : forall w, inflate_fast (sdt w) = sdt (inflate_fast w).
Proof.
  intros [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] r]. unfold inflate_fast. cbn [sdt cdt icset_data_type w_s w_c w_r
    ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
  match goal with |- context [iterZ ?n ?g ?h ?f0] => destruct (iterZ n g h f0) as [f mm] end.
  destruct mm as [[mode [msg|]]|]; reflexivity.
Qed.

Lemma kD_PULLBYTE : kD PULLBYTE.
Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] r]. unfold PULLBYTE. cbn. destruct (ir_have r =? 0); reflexivity. Qed.
Lemma kD_NEEDBITS_k : forall k n, kD (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kD_aret|].
  apply kD_bind; [apply kD_gr|]. intros b. apply kD_if; [| apply kD_aret].
  apply kD_bind; [apply kD_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kD_NEEDBITS : forall n, kD (NEEDBITS n). Proof. intros n. apply kD_NEEDBITS_k. Qed.
Lemma kD_BITS : forall n, kD (BITS n). Proof. intros n. apply kD_gr. Qed.
Lemma kD_HOLD : kD HOLD. Proof. apply kD_gr. Qed.
Lemma kD_DROPBITS : forall n, kD (DROPBITS n). Proof. intros n. apply kD_ur. Qed.
Lemma kD_INITBITS : kD INITBITS. Proof. apply kD_ur. Qed.
Lemma kD_BYTEBITS : kD BYTEBITS. Proof. apply kD_ur. Qed.
Lemma kD_set_mode : forall m, kD (set_mode m). Proof. intros m. apply kD_us. Qed.
Lemma kD_set_msg : forall m, kD (set_msg m). Proof. intros m. apply kD_uc. cdt_eq. Qed.
Lemma kD_go_bad : forall m, kD (go_bad m).
Proof. intros m. unfold go_bad. apply kD_bind; [apply kD_set_msg | intros ?; apply kD_set_mode]. Qed.
Lemma kD_set_adler_check : forall v, kD (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply kD_bind; [apply kD_us | intros ?; apply kD_uc; cdt_eq]. Qed.
Lemma kD_DECODE_k : forall k p' index need, kD (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kD_bind; [apply kD_HOLD | intros h; apply kD_gs].
  - apply kD_bind; [apply kD_HOLD | intros h]. apply kD_bind; [apply kD_gr | intros b]. apply kD_bind; [apply kD_gs | intros here].
    apply kD_if; [apply kD_aret|]. apply kD_bind; [apply kD_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kD_DECODE1 : forall p' n, kD (DECODE1 p' n). Proof. intros. apply kD_DECODE_k. Qed.
Lemma kD_DECODE2 : forall p' l, kD (DECODE2 p' l). Proof. intros. apply kD_DECODE_k. Qed.
Lemma kD_crc_input : forall copy, kD (crc_input copy).
Proof. intros copy [s [? ? ? ? ? ? ? ? ? ? ?] r]. reflexivity. Qed.
Lemma kD_CRC2 : forall v, kD (CRC2 v). Proof. intros v. apply kD_us. Qed.
Lemma kD_CRC4 : forall v, kD (CRC4 v). Proof. intros v. apply kD_us. Qed.

Create HintDb ddb discriminated.
Hint Resolve kD_aret kD_gs kD_gr kD_us kD_ur kD_areturn kD_aleave kD_PULLBYTE
  kD_NEEDBITS_k kD_NEEDBITS kD_BITS kD_HOLD kD_DROPBITS kD_INITBITS kD_BYTEBITS kD_set_mode kD_set_msg kD_go_bad
  kD_set_adler_check kD_DECODE_k kD_DECODE1 kD_DECODE2 kD_crc_input kD_CRC2 kD_CRC4 : ddb.

Ltac d1 :=
  lazymatch goal with
  | |- kD (abind _ _) => apply kD_bind; [ | intros ? ]
  | |- kD (if _ then _ else _) => apply kD_if
  | |- kD (match ?x with _ => _ end) => destruct x
  | |- kD (uc _) => apply kD_uc; cdt_eq
  | |- kD (gc _) => apply kD_gc; cdt_eq
  | |- kD (amodify RESTORE) => apply kD_amodify; exact RESTORE_dt
  | |- kD (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) =>
      apply kD_amodify; intros ?; rewrite RESTORE_dt, fast_dt, LOAD_dt; reflexivity
  | |- kD (fun _ => _) =>
      intros [?s [?c0 ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10] ?r]; cbv beta;
      cbn [sdt cdt icset_data_type w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out
           ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
      repeat match goal with
             | |- context [let '(_, _) := ?e in _] => destruct e
             | |- context [if ?b then _ else _] => destruct b
             end;
      reflexivity
  | |- kD _ => solve [auto 2 with ddb nocore]
  end.
Ltac dcrush := repeat d1.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma kD_aux : forall f, kD (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply kD_us | apply kD_aret]. Qed.
  Lemma kD_set_back : forall v, kD (set_back iv v). Proof. intros v. apply kD_aux. Qed.
  Lemma kD_add_back : forall v, kD (add_back iv v). Proof. intros v. apply kD_aux. Qed.
  Hint Resolve kD_aux kD_set_back kD_add_back : ddb.

  (** name_like reads the whole record ([aget]), but only its input *)
  Lemma d_name_like : forall f, kD (name_like f).
  Proof.
    intros f [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] r]. unfold name_like, abind, gs, gr, aget, aret, ur.
    cbv beta iota. cbn [sdt cdt icset_data_type w_s w_c w_r ic_input].
    destruct (negb (Z.land (is_flags s) f =? 0)); [| reflexivity].
    cbn [sdt cdt icset_data_type w_s w_c w_r ic_input].
    destruct (ir_have r =? 0); [reflexivity|].
    cbn [sdt cdt icset_data_type w_s w_c w_r ic_input].
    destruct (scan_zero c0 (ir_next r) (ir_have r)) as [copy len].
    destruct (hcrc_on s); unfold crc_input; cbv beta iota zeta; cbn; destruct (negb (len =? 0)); reflexivity.
  Qed.
  Hint Resolve d_name_like : ddb.
  Lemma d_set_lens : forall i v, kD (set_lens i v). Proof. intros i v. unfold set_lens. dcrush. Qed.
  Hint Resolve d_set_lens : ddb.
  Lemma d_lens_repeat : forall c l, kD (lens_repeat c l). Proof. intros c l. unfold lens_repeat. dcrush. Qed.
  Hint Resolve d_lens_repeat : ddb.
  Lemma d_codelens_body : kD codelens_body. Proof. unfold codelens_body. dcrush. Qed.
  Hint Resolve d_codelens_body : ddb.
  Lemma d_codelens_while : forall k, kD (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; dcrush. Qed.
  Hint Resolve d_codelens_while : ddb.
  Lemma d_lenlens_while1 : forall k, kD (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; dcrush. Qed.
  Hint Resolve d_lenlens_while1 : ddb.
  Lemma d_lenlens_while2 : forall k, kD (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; dcrush. Qed.
  Hint Resolve d_lenlens_while2 : ddb.

  Lemma d_DONE : kD arm_DONE. Proof. unfold arm_DONE. dcrush. Qed.
  Hint Resolve d_DONE : ddb.
  Lemma d_LENGTH : kD arm_LENGTH. Proof. unfold arm_LENGTH. dcrush. Qed.
  Hint Resolve d_LENGTH : ddb.
  Lemma d_CHECK : kD arm_CHECK. Proof. unfold arm_CHECK. dcrush. Qed.
  Hint Resolve d_CHECK : ddb.
  Lemma d_LIT : kD arm_LIT. Proof. unfold arm_LIT. dcrush. Qed.
  Hint Resolve d_LIT : ddb.
  Lemma d_MATCH : kD (arm_MATCH iv). Proof. unfold arm_MATCH. dcrush. Qed.
  Hint Resolve d_MATCH : ddb.
  Lemma d_DISTEXT : kD (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. dcrush. Qed.
  Hint Resolve d_DISTEXT : ddb.
  Lemma d_DIST : kD (arm_DIST iv). Proof. unfold arm_DIST. dcrush. Qed.
  Hint Resolve d_DIST : ddb.
  Lemma d_LENEXT : kD (arm_LENEXT iv). Proof. unfold arm_LENEXT. dcrush. Qed.
  Hint Resolve d_LENEXT : ddb.
  Lemma d_TYPEDO : kD (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. dcrush. Qed.
  Hint Resolve d_TYPEDO : ddb.
  Lemma d_TYPE : kD (arm_TYPE iv flush). Proof. unfold arm_TYPE. dcrush. Qed.
  Hint Resolve d_TYPE : ddb.
  Lemma d_DICT : kD (arm_DICT iv flush). Proof. unfold arm_DICT. dcrush. Qed.
  Hint Resolve d_DICT : ddb.
  Lemma d_DICTID : kD (arm_DICTID iv flush). Proof. unfold arm_DICTID. dcrush. Qed.
  Hint Resolve d_DICTID : ddb.
  Lemma d_HCRC : kD arm_HCRC. Proof. unfold arm_HCRC. dcrush. Qed.
  Hint Resolve d_HCRC : ddb.
  Lemma d_COMMENT : kD arm_COMMENT. Proof. unfold arm_COMMENT. dcrush. Qed.
  Hint Resolve d_COMMENT : ddb.
  Lemma d_NAME : kD arm_NAME. Proof. unfold arm_NAME. dcrush. Qed.
  Hint Resolve d_NAME : ddb.
  Lemma d_HEAD : kD (arm_HEAD iv). Proof. unfold arm_HEAD. dcrush. Qed.
  Hint Resolve d_HEAD : ddb.
  Lemma d_BAD : kD arm_BAD. Proof. unfold arm_BAD. dcrush. Qed.
  Hint Resolve d_BAD : ddb.
  Lemma d_MEM : kD arm_MEM. Proof. unfold arm_MEM. dcrush. Qed.
  Hint Resolve d_MEM : ddb.
  Lemma d_SYNC : kD arm_SYNC. Proof. unfold arm_SYNC. dcrush. Qed.
  Hint Resolve d_SYNC : ddb.
  Lemma d_COPY : kD arm_COPY. Proof. unfold arm_COPY. dcrush. Qed.
  Hint Resolve d_COPY : ddb.
  Lemma d_EXTRA : kD arm_EXTRA. Proof. unfold arm_EXTRA. dcrush. Qed.
  Hint Resolve d_EXTRA : ddb.
  Lemma d_LEN : kD (arm_LEN iv). Proof. unfold arm_LEN. dcrush. Qed.
  Hint Resolve d_LEN : ddb.
  Lemma d_LEN_ : kD (arm_LEN_ iv). Proof. unfold arm_LEN_. dcrush. Qed.
  Hint Resolve d_LEN_ : ddb.
  Lemma d_CODELENS : kD (arm_CODELENS iv flush). Proof. unfold arm_CODELENS. dcrush. Qed.
  Hint Resolve d_CODELENS : ddb.
  Lemma d_LENLENS : kD (arm_LENLENS iv flush). Proof. unfold arm_LENLENS. dcrush. Qed.
  Hint Resolve d_LENLENS : ddb.
  Lemma d_TABLE : kD (arm_TABLE iv flush). Proof. unfold arm_TABLE. dcrush. Qed.
  Hint Resolve d_TABLE : ddb.
  Lemma d_COPY_ : kD arm_COPY_. Proof. unfold arm_COPY_. dcrush. Qed.
  Hint Resolve d_COPY_ : ddb.
  Lemma d_STORED : kD (arm_STORED iv flush). Proof. unfold arm_STORED. dcrush. Qed.
  Hint Resolve d_STORED : ddb.
  Lemma d_EXLEN : kD arm_EXLEN. Proof. unfold arm_EXLEN. dcrush. Qed.
  Hint Resolve d_EXLEN : ddb.
  Lemma d_OS : kD arm_OS. Proof. unfold arm_OS. dcrush. Qed.
  Hint Resolve d_OS : ddb.
  Lemma d_TIME : kD arm_TIME. Proof. unfold arm_TIME. dcrush. Qed.
  Hint Resolve d_TIME : ddb.
  Lemma d_FLAGS : kD arm_FLAGS. Proof. unfold arm_FLAGS. dcrush. Qed.
  Hint Resolve d_FLAGS : ddb.

  (** every arm, so the dispatch *)
  Theorem kD_dispatch : kD (dispatch iv flush).
  Proof. unfold dispatch. dcrush. Qed.
End Arms.
End Dt.
