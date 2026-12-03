(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InfcDispatchMono to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvArms6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb
  InftreesCoverage ItCovIface ItCovRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec InfcKit
  InflateInvCov InfcArms1 InfcArms3 InfcArms4 InfcArms5 InfcArms6 InfcArms7 InflateInvTbl InflateInvW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvC InfcFastMono InflatePadOblivInput InflatePadObliv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 

Definition Mc (n0 n1 : Z) (w : iw) : Prop := n0 <= ir_next (w_r w) /\ n1 <= ic_next_in (w_c w).
Definition Pm (n0 n1 : Z) (w : iw) : Prop :=
  Mc n0 n1 w /\ 0 <= ir_have (w_r w) /\ 0 <= ir_left (w_r w) /\ 0 <= is_length (w_s w).
Definition HM {A} (P : iw -> Prop) (m : AM A) (Q : iw -> Prop) (L : iw -> Prop) : Prop :=
  forall w, P w -> match m w with ARun _ w' => Q w' | ALeave w' => L w' | ARet _ w' => L w' end.
Definition kMm {A} (m : AM A) : Prop := forall n0 n1, n1 <= n0 -> HM (Mc n0 n1) m (Mc n0 n1) (Mc n0 n1).
Definition kPm {A} (m : AM A) : Prop := forall n0 n1, n1 <= n0 -> HM (Pm n0 n1) m (Pm n0 n1) (Mc n0 n1).
Definition kQm {A} (m : AM A) : Prop := forall n0 n1, n1 <= n0 -> HM (Pm n0 n1) m (Mc n0 n1) (Mc n0 n1).

Lemma HM_bind : forall {A B} P (m : AM A) Q (f : A -> AM B) R L,
  HM P m Q L -> (forall a, HM Q (f a) R L) -> HM P (abind m f) R L.
Proof.
  intros A B P m Q f R L Hm Hf w Hw. unfold abind. specialize (Hm w Hw).
  destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm].
Qed.
Lemma HM_conseq : forall {A} P P' (m : AM A) Q Q' L L',
  HM P m Q L -> (forall w, P' w -> P w) -> (forall w, Q w -> Q' w) -> (forall w, L w -> L' w) -> HM P' m Q' L'.
Proof.
  intros A P P' m Q Q' L L' H HP HQ HL w Hw. specialize (H w (HP w Hw)).
  destruct (m w); [exact (HQ _ H) | exact (HL _ H) | exact (HL _ H)].
Qed.
Lemma Pm_Mc : forall n0 n1 w, Pm n0 n1 w -> Mc n0 n1 w. Proof. intros n0 n1 w P. exact (proj1 P). Qed.
Lemma HM_bind_Mc : forall {A B} n0 n1 P (m : AM A) (f : A -> AM B),
  HM P m (Mc n0 n1) (Mc n0 n1) -> (forall a, HM (Mc n0 n1) (f a) (Mc n0 n1) (Mc n0 n1)) -> HM P (abind m f) (Mc n0 n1) (Mc n0 n1).
Proof. intros A B n0 n1 P m f Hm Hf. exact (HM_bind P m (Mc n0 n1) f (Mc n0 n1) (Mc n0 n1) Hm Hf). Qed.
Lemma HM_gs_eq : forall {A B} (f : inflate_state -> A) (k : A -> AM B) P Q L,
  (forall w0, HM (fun w => w = w0 /\ P w) (k (f (w_s w0))) Q L) -> HM P (abind (gs f) k) Q L.
Proof. intros A B f k P Q L H w Hw. exact (H w w (conj eq_refl Hw)). Qed.

Lemma kMm_bind : forall {A B} (m : AM A) (f : A -> AM B), kMm m -> (forall a, kMm (f a)) -> kMm (abind m f).
Proof. intros A B m f Hm Hf n0 n1 N. apply (HM_bind _ _ (Mc n0 n1)); [exact (Hm n0 n1 N) | intros a; exact (Hf a n0 n1 N)]. Qed.
Lemma kPm_bind : forall {A B} (m : AM A) (f : A -> AM B), kPm m -> (forall a, kPm (f a)) -> kPm (abind m f).
Proof. intros A B m f Hm Hf n0 n1 N. apply (HM_bind _ _ (Pm n0 n1)); [exact (Hm n0 n1 N) | intros a; exact (Hf a n0 n1 N)]. Qed.
Lemma kQm_bindP : forall {A B} (m : AM A) (f : A -> AM B), kPm m -> (forall a, kQm (f a)) -> kQm (abind m f).
Proof. intros A B m f Hm Hf n0 n1 N. apply (HM_bind _ _ (Pm n0 n1)); [exact (Hm n0 n1 N) | intros a; exact (Hf a n0 n1 N)]. Qed.
Lemma kQm_bindM : forall {A B} (m : AM A) (f : A -> AM B), kQm m -> (forall a, kMm (f a)) -> kQm (abind m f).
Proof. intros A B m f Hm Hf n0 n1 N. apply (HM_bind _ _ (Mc n0 n1)); [exact (Hm n0 n1 N) | intros a; exact (Hf a n0 n1 N)]. Qed.
Lemma kMm_kQm : forall {A} (m : AM A), kMm m -> kQm m.
Proof. intros A m H n0 n1 N. apply (HM_conseq (Mc n0 n1) _ m (Mc n0 n1) _ (Mc n0 n1)); [exact (H n0 n1 N) | exact (Pm_Mc n0 n1) | auto | auto]. Qed.
Lemma kMm_if : forall {A} (b : bool) (m1 m2 : AM A), kMm m1 -> kMm m2 -> kMm (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.
Lemma kPm_if : forall {A} (b : bool) (m1 m2 : AM A), kPm m1 -> kPm m2 -> kPm (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.
Lemma kQm_if : forall {A} (b : bool) (m1 m2 : AM A), kQm m1 -> kQm m2 -> kQm (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.

 
Lemma kMm_aret : forall {A} (a : A), kMm (aret a). Proof. intros A a n0 n1 N w H. exact H. Qed.
Lemma kMm_gs : forall {A} (f : inflate_state -> A), kMm (gs f). Proof. intros A f n0 n1 N w H. exact H. Qed.
Lemma kMm_gr : forall {A} (f : iregs -> A), kMm (gr f). Proof. intros A f n0 n1 N w H. exact H. Qed.
Lemma kMm_gc : forall {A} (f : icall -> A), kMm (gc f). Proof. intros A f n0 n1 N w H. exact H. Qed.
Lemma kMm_us : forall f, kMm (us f). Proof. intros f n0 n1 N w H. exact H. Qed.
Lemma kMm_uc : forall f, (forall c, ic_next_in c <= ic_next_in (f c)) -> kMm (uc f).
Proof. intros f Hf n0 n1 N w [A B]. split; [exact A|]. cbn [uc wset_c w_c]. exact (Z.le_trans _ _ _ B (Hf _)). Qed.
Lemma kMm_ur : forall f, (forall r, ir_next r <= ir_next (f r)) -> kMm (ur f).
Proof. intros f Hf n0 n1 N w [A B]. split; [| exact B]. cbn [ur wset_r w_r]. exact (Z.le_trans _ _ _ A (Hf _)). Qed.
Lemma kMm_areturn : forall {A} rc, kMm (@areturn A rc). Proof. intros A rc n0 n1 N w H. exact H. Qed.
Lemma kMm_aleave : forall {A}, kMm (@aleave A). Proof. intros A n0 n1 N w H. exact H. Qed.
Lemma kMm_run : forall {A} (m : AM A),
  (forall w, exists a w', m w = ARun a w' /\ ir_next (w_r w) <= ir_next (w_r w') /\ ic_next_in (w_c w) <= ic_next_in (w_c w')) ->
  kMm m.
Proof. intros A m H n0 n1 N w [A1 B1]. destruct (H w) as (a & w' & E & H1 & H2). rewrite E. split; lia. Qed.
Lemma kMm_PULLBYTE : kMm PULLBYTE.
Proof.
  intros n0 n1 N w [A B]. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); [split; assumption|].
  unfold Mc in *. cbn -[wrap32] in *. split; lia.
Qed.
Lemma kMm_NEEDBITS_k : forall k n, kMm (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kMm_aret|].
  apply kMm_bind; [apply kMm_gr|]. intros b. apply kMm_if; [| apply kMm_aret].
  apply kMm_bind; [apply kMm_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kMm_NEEDBITS : forall n, kMm (NEEDBITS n). Proof. intros n. apply kMm_NEEDBITS_k. Qed.
Lemma kMm_BITS : forall n, kMm (BITS n). Proof. intros n. apply kMm_gr. Qed.
Lemma kMm_HOLD : kMm HOLD. Proof. apply kMm_gr. Qed.
Lemma kMm_DROPBITS : forall n, kMm (DROPBITS n). Proof. intros n. apply kMm_ur. intros r. cbn. lia. Qed.
Lemma kMm_INITBITS : kMm INITBITS. Proof. apply kMm_ur. intros r. cbn. lia. Qed.
Lemma kMm_BYTEBITS : kMm BYTEBITS. Proof. apply kMm_ur. intros r. cbn. lia. Qed.
Lemma kMm_set_mode : forall m, kMm (set_mode m). Proof. intros m. apply kMm_us. Qed.
Lemma kMm_set_msg : forall m, kMm (set_msg m). Proof. intros m. apply kMm_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. cbn. lia. Qed.
Lemma kMm_go_bad : forall m, kMm (go_bad m).
Proof. intros m. unfold go_bad. apply kMm_bind; [apply kMm_set_msg | intros ?; apply kMm_set_mode]. Qed.
Lemma kMm_set_adler_check : forall v, kMm (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply kMm_bind; [apply kMm_us | intros ?; apply kMm_uc].
  intros [? ? ? ? ? ? ? ? ? ? ?]. cbn. lia.
Qed.
Lemma kMm_DECODE_k : forall k p' index need, kMm (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kMm_bind; [apply kMm_HOLD | intros h; apply kMm_gs].
  - apply kMm_bind; [apply kMm_HOLD | intros h]. apply kMm_bind; [apply kMm_gr | intros b]. apply kMm_bind; [apply kMm_gs | intros here].
    apply kMm_if; [apply kMm_aret|]. apply kMm_bind; [apply kMm_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kMm_DECODE1 : forall p' n, kMm (DECODE1 p' n). Proof. intros. apply kMm_DECODE_k. Qed.
Lemma kMm_DECODE2 : forall p' l, kMm (DECODE2 p' l). Proof. intros. apply kMm_DECODE_k. Qed.
Lemma kMm_crc_input : forall copy, kMm (crc_input copy). Proof. intros copy n0 n1 N w H. exact H. Qed.
Lemma kMm_CRC2 : forall v, kMm (CRC2 v). Proof. intros v. apply kMm_us. Qed.
Lemma kMm_CRC4 : forall v, kMm (CRC4 v). Proof. intros v. apply kMm_us. Qed.
 
Lemma kMm_RESTORE : kMm (amodify RESTORE).
Proof.
  intros n0 n1 N [s c r] [A B]. cbn [w_r w_c] in A, B. unfold amodify, RESTORE. cbv beta iota zeta.
  unfold Mc. cbn [w_r w_c w_s icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_in iset_hold iset_bits]. split; lia.
Qed.

 
Lemma kPm_aret : forall {A} (a : A), kPm (aret a). Proof. intros A a n0 n1 N w H. exact H. Qed.
Lemma kPm_gs : forall {A} (f : inflate_state -> A), kPm (gs f). Proof. intros A f n0 n1 N w H. exact H. Qed.
Lemma kPm_gr : forall {A} (f : iregs -> A), kPm (gr f). Proof. intros A f n0 n1 N w H. exact H. Qed.
Lemma kPm_gc : forall {A} (f : icall -> A), kPm (gc f). Proof. intros A f n0 n1 N w H. exact H. Qed.
Lemma kPm_uc : forall f, (forall c, ic_next_in c <= ic_next_in (f c)) -> kPm (uc f).
Proof.
  intros f Hf n0 n1 N w ([A B] & C & D & E). cbn [uc wset_c w_c w_r w_s].
  split; [split; [exact A | exact (Z.le_trans _ _ _ B (Hf _))]|]. split; [exact C|]. split; [exact D | exact E].
Qed.
Lemma kPm_us : forall f, (forall s, 0 <= is_length s -> 0 <= is_length (f s)) -> kPm (us f).
Proof.
  intros f Hf n0 n1 N w (M & C & D & E). cbn [us wset_s w_c w_r w_s].
  split; [exact M|]. split; [exact C|]. split; [exact D | exact (Hf _ E)].
Qed.
Lemma kPm_ur : forall f, (forall r, ir_next (f r) = ir_next r /\ ir_have (f r) = ir_have r /\ ir_left (f r) = ir_left r) ->
  kPm (ur f).
Proof.
  intros f Hf n0 n1 N w ([A B] & C & D & E). destruct (Hf (w_r w)) as (E1 & E2 & E3).
  change (Pm n0 n1 (wset_r w (f (w_r w)))). unfold Pm, Mc. cbn [w_r w_s w_c wset_r]. rewrite E1, E2, E3.
  split; [split; [exact A | exact B]|]. split; [exact C|]. split; [exact D | exact E].
Qed.
Lemma kPm_areturn : forall {A} rc, kPm (@areturn A rc). Proof. intros A rc n0 n1 N w H. exact (proj1 H). Qed.
Lemma kPm_aleave : forall {A}, kPm (@aleave A). Proof. intros A n0 n1 N w H. exact (proj1 H). Qed.
Lemma kPm_PULLBYTE : kPm PULLBYTE.
Proof.
  intros n0 n1 N w ([A B] & C & D & E). unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); [split; assumption|].
  pose proof (wrap32_range (ir_have (w_r w) - 1)). unfold Pm, Mc. cbn -[wrap32] in *. lia.
Qed.
Lemma kPm_NEEDBITS_k : forall k n, kPm (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kPm_aret|].
  apply kPm_bind; [apply kPm_gr|]. intros b. apply kPm_if; [| apply kPm_aret].
  apply kPm_bind; [apply kPm_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kPm_NEEDBITS : forall n, kPm (NEEDBITS n). Proof. intros n. apply kPm_NEEDBITS_k. Qed.
Lemma kPm_BITS : forall n, kPm (BITS n). Proof. intros n. apply kPm_gr. Qed.
Lemma kPm_HOLD : kPm HOLD. Proof. apply kPm_gr. Qed.
Lemma kPm_DROPBITS : forall n, kPm (DROPBITS n). Proof. intros n. apply kPm_ur. intros r. cbn. repeat split. Qed.
Lemma kPm_INITBITS : kPm INITBITS. Proof. apply kPm_ur. intros r. cbn. repeat split. Qed.
Lemma kPm_BYTEBITS : kPm BYTEBITS. Proof. apply kPm_ur. intros r. cbn. repeat split. Qed.
Lemma kPm_set_mode : forall m, kPm (set_mode m). Proof. intros m. apply kPm_us. intros s H. exact H. Qed.
Lemma kPm_set_msg : forall m, kPm (set_msg m). Proof. intros m. apply kPm_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. cbn. lia. Qed.
Lemma kPm_go_bad : forall m, kPm (go_bad m).
Proof. intros m. unfold go_bad. apply kPm_bind; [apply kPm_set_msg | intros ?; apply kPm_set_mode]. Qed.
Lemma kPm_set_adler_check : forall v, kPm (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply kPm_bind; [| intros ?; apply kPm_uc; intros [? ? ? ? ? ? ? ? ? ? ?]; cbn; lia].
  apply kPm_us. intros s H. exact H.
Qed.
Lemma kPm_DECODE_k : forall k p' index need, kPm (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kPm_bind; [apply kPm_HOLD | intros h; apply kPm_gs].
  - apply kPm_bind; [apply kPm_HOLD | intros h]. apply kPm_bind; [apply kPm_gr | intros b]. apply kPm_bind; [apply kPm_gs | intros here].
    apply kPm_if; [apply kPm_aret|]. apply kPm_bind; [apply kPm_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kPm_DECODE1 : forall p' n, kPm (DECODE1 p' n). Proof. intros. apply kPm_DECODE_k. Qed.
Lemma kPm_DECODE2 : forall p' l, kPm (DECODE2 p' l). Proof. intros. apply kPm_DECODE_k. Qed.
Lemma kPm_crc_input : forall copy, kPm (crc_input copy). Proof. intros copy n0 n1 N w H. exact H. Qed.
Lemma kPm_CRC2 : forall v, kPm (CRC2 v). Proof. intros v. apply kPm_us. intros s H. exact H. Qed.
Lemma kPm_CRC4 : forall v, kPm (CRC4 v). Proof. intros v. apply kPm_us. intros s H. exact H. Qed.

 
Create HintDb idm_mdb discriminated.
Create HintDb idm_pdb discriminated.
Create HintDb idm_qdb discriminated.
#[local] Hint Resolve kMm_aret kMm_gs kMm_gr kMm_gc kMm_us kMm_areturn kMm_aleave kMm_PULLBYTE
  kMm_NEEDBITS_k kMm_NEEDBITS kMm_BITS kMm_HOLD kMm_DROPBITS kMm_INITBITS kMm_BYTEBITS kMm_set_mode kMm_set_msg kMm_go_bad
  kMm_set_adler_check kMm_DECODE_k kMm_DECODE1 kMm_DECODE2 kMm_crc_input kMm_CRC2 kMm_CRC4 kMm_RESTORE : idm_mdb.
#[local] Hint Resolve kPm_aret kPm_gs kPm_gr kPm_gc kPm_areturn kPm_aleave kPm_PULLBYTE
  kPm_NEEDBITS_k kPm_NEEDBITS kPm_BITS kPm_HOLD kPm_DROPBITS kPm_INITBITS kPm_BYTEBITS kPm_set_mode kPm_set_msg kPm_go_bad
  kPm_set_adler_check kPm_DECODE_k kPm_DECODE1 kPm_DECODE2 kPm_crc_input kPm_CRC2 kPm_CRC4 : idm_pdb.

Local Ltac m1 :=
  lazymatch goal with
  | |- kMm (abind _ _) => apply kMm_bind; [ | intros ? ]
  | |- kMm (if _ then _ else _) => apply kMm_if
  | |- kMm (match ?x with _ => _ end) => destruct x
  | |- kMm (ur _) => apply kMm_ur; intros ?; cbn; lia
  | |- kMm (uc _) => apply kMm_uc; intros [? ? ? ? ? ? ? ? ? ? ?]; cbn; lia
  | |- kMm (fun _ => _) => apply kMm_run; intros [?s [?c0 ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10] ?r]; cbv beta;
                            cbn [w_s w_c w_r ic_next_in];
                            repeat match goal with |- context [let '(_, _) := ?e in _] => destruct e end;
                            eexists; eexists; split; [reflexivity | cbn; lia]
  | |- kMm _ => solve [auto 2 with idm_mdb nocore]
  end.
Local Ltac mcrush := repeat m1.
Local Ltac p1 :=
  lazymatch goal with
  | |- kPm (abind _ _) => apply kPm_bind; [ | intros ? ]
  | |- kPm (if _ then _ else _) => apply kPm_if
  | |- kPm (match ?x with _ => _ end) => destruct x
  | |- kPm (us _) => apply kPm_us; intros ? ?; cbn;
                      first [ assumption | apply (proj2 (Z.land_nonneg _ _)); right; lia
                            | apply (proj1 (wrap32_range _)) | lia ]
  | |- kPm (ur _) => apply kPm_ur; intros ?; cbn; repeat split
  | |- kPm (uc _) => apply kPm_uc; intros [? ? ? ? ? ? ? ? ? ? ?]; cbn; lia
  | |- kPm _ => solve [auto 2 with idm_pdb nocore]
  end.
Local Ltac pcrush := repeat p1.
Local Ltac q1 :=
  lazymatch goal with
  | |- kQm (abind _ _) => first [ apply kQm_bindP; [ solve [pcrush] | intros ? ]
                                | apply kQm_bindM; [ | intros ?; solve [mcrush] ] ]
  | |- kQm (if _ then _ else _) => apply kQm_if
  | |- kQm (match ?x with _ => _ end) => destruct x
  | |- kQm _ => first [ solve [auto 2 with idm_qdb nocore] | apply kMm_kQm; solve [mcrush] ]
  end.
Local Ltac qcrush := repeat q1.

 
Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma kMm_aux : forall f, kMm (aux iv f). Proof. intros f. unfold aux. destruct (iv_aux iv); [apply kMm_us | apply kMm_aret]. Qed.
  Lemma kMm_set_back : forall v, kMm (set_back iv v). Proof. intros v. apply kMm_aux. Qed.
  Lemma kMm_add_back : forall v, kMm (add_back iv v). Proof. intros v. apply kMm_aux. Qed.
  Lemma kPm_aux : forall f, (forall s, is_length (f s) = is_length s) -> kPm (aux iv f).
  Proof.
    intros f Hf. unfold aux. destruct (iv_aux iv); [| apply kPm_aret]. apply kPm_us. intros s H. rewrite Hf. exact H.
  Qed.
  Lemma kPm_set_back : forall v, kPm (set_back iv v). Proof. intros v. apply kPm_aux. intros s. reflexivity. Qed.
  Lemma kPm_add_back : forall v, kPm (add_back iv v). Proof. intros v. apply kPm_aux. intros s. reflexivity. Qed.
  #[local] Hint Resolve kMm_aux kMm_set_back kMm_add_back : idm_mdb.
  #[local] Hint Resolve kPm_set_back kPm_add_back : idm_pdb.

  Lemma mm_DONE : kMm arm_DONE. Proof. unfold arm_DONE. mcrush. Qed.
  #[local] Hint Resolve mm_DONE : idm_mdb.
  Lemma mm_LENGTH : kMm arm_LENGTH. Proof. unfold arm_LENGTH. mcrush. Qed.
  #[local] Hint Resolve mm_LENGTH : idm_mdb.
  Lemma mm_CHECK : kMm arm_CHECK. Proof. unfold arm_CHECK. mcrush. Qed.
  #[local] Hint Resolve mm_CHECK : idm_mdb.
  Lemma mm_LIT : kMm arm_LIT. Proof. unfold arm_LIT. mcrush. Qed.
  #[local] Hint Resolve mm_LIT : idm_mdb.
  Lemma mm_MATCH : kMm (arm_MATCH iv). Proof. unfold arm_MATCH. mcrush. Qed.
  #[local] Hint Resolve mm_MATCH : idm_mdb.
  Lemma mm_DISTEXT : kMm (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. mcrush. Qed.
  #[local] Hint Resolve mm_DISTEXT : idm_mdb.
  Lemma mm_DIST : kMm (arm_DIST iv). Proof. unfold arm_DIST. mcrush. Qed.
  #[local] Hint Resolve mm_DIST : idm_mdb.
  Lemma mm_LENEXT : kMm (arm_LENEXT iv). Proof. unfold arm_LENEXT. mcrush. Qed.
  #[local] Hint Resolve mm_LENEXT : idm_mdb.
  Lemma mm_TYPEDO : kMm (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. mcrush. Qed.
  #[local] Hint Resolve mm_TYPEDO : idm_mdb.
  Lemma mm_TYPE : kMm (arm_TYPE iv flush). Proof. unfold arm_TYPE. mcrush. Qed.
  #[local] Hint Resolve mm_TYPE : idm_mdb.
  Lemma mm_DICT : kMm (arm_DICT iv flush). Proof. unfold arm_DICT. mcrush. Qed.
  #[local] Hint Resolve mm_DICT : idm_mdb.
  Lemma mm_DICTID : kMm (arm_DICTID iv flush). Proof. unfold arm_DICTID. mcrush. Qed.
  #[local] Hint Resolve mm_DICTID : idm_mdb.
  Lemma mm_HCRC : kMm arm_HCRC. Proof. unfold arm_HCRC. mcrush. Qed.
  #[local] Hint Resolve mm_HCRC : idm_mdb.
   
  Lemma mm_name_like : forall f, kMm (name_like f).
  Proof.
    intros f n0 n1 N [s c r] [A B]. cbn [w_r w_c] in A, B. unfold Mc.
    unfold name_like, abind, gs, gr, aget, aret, ur. cbv beta iota. cbn [w_s w_c w_r].
    destruct (negb (Z.land (is_flags s) f =? 0)); cbv beta iota; [| cbn -[wrap32]; split; assumption].
    cbn [w_s w_c w_r]. destruct (ir_have r =? 0); cbv beta iota; [cbn -[wrap32]; split; assumption|].
    unfold crc_input. cbv beta iota zeta. cbn [w_s w_c w_r wset_r wset_s].
    pose proof (scan_zero_nonneg (ic_input c) (ir_next r) (ir_have r)) as SN.
    destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len]. cbn [fst] in SN.
    cbv beta iota zeta. cbn [w_s w_c w_r wset_r wset_s].
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn -[wrap32]; split; lia.
  Qed.
  #[local] Hint Resolve mm_name_like : idm_mdb.
  Lemma mm_COMMENT : kMm arm_COMMENT. Proof. unfold arm_COMMENT. mcrush. Qed.
  #[local] Hint Resolve mm_COMMENT : idm_mdb.
  Lemma mm_NAME : kMm arm_NAME. Proof. unfold arm_NAME. mcrush. Qed.
  #[local] Hint Resolve mm_NAME : idm_mdb.
  Lemma mm_HEAD : kMm (arm_HEAD iv). Proof. unfold arm_HEAD. mcrush. Qed.
  #[local] Hint Resolve mm_HEAD : idm_mdb.
  Lemma mm_BAD : kMm arm_BAD. Proof. unfold arm_BAD. mcrush. Qed.
  #[local] Hint Resolve mm_BAD : idm_mdb.
  Lemma mm_MEM : kMm arm_MEM. Proof. unfold arm_MEM. mcrush. Qed.
  #[local] Hint Resolve mm_MEM : idm_mdb.
  Lemma mm_SYNC : kMm arm_SYNC. Proof. unfold arm_SYNC. mcrush. Qed.
  #[local] Hint Resolve mm_SYNC : idm_mdb.

   
   
  Local Ltac ifs :=
    repeat match goal with
    | |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b)
    | |- context [if negb (?a =? ?b) then _ else _] => destruct (Z.eqb_spec a b); cbn [negb]
    | |- context [if (?a =? ?b) then _ else _] => destruct (Z.eqb_spec a b)
    | |- context [if ?b then _ else _] => destruct b
    end.
  Lemma qm_COPY : kQm arm_COPY.
  Proof.
    intros n0 n1 N [s c r] ([A B] & P2 & P3 & P5). cbn [w_s w_r w_c] in *. unfold Mc.
    unfold arm_COPY, abind, gs, gr, uc, ur, us, aleave. cbv beta iota zeta. cbn [w_s w_c w_r wset_r wset_c wset_s].
    ifs; cbn -[wrap32]; split; lia.
  Qed.
  #[local] Hint Resolve qm_COPY : idm_qdb.
  Lemma qm_EXTRA : kQm arm_EXTRA.
  Proof.
    intros n0 n1 N. unfold arm_EXTRA. apply HM_gs_eq. intros w0. cbv beta. apply (HM_bind_Mc n0 n1).
    2:{ intros ok. cbv beta. lazymatch goal with |- HM _ ?m _ _ => assert (K : kMm m) by mcrush; exact (K n0 n1 N) end. }
    intros [s c r] [<- ([A B] & P2 & P3 & P5)]. cbn [w_s w_r w_c] in *. unfold Mc.
    unfold abind, gr, gs, aret, ur, us, crc_input. cbv beta iota zeta. cbn [w_s w_c w_r wset_r wset_c wset_s].
    ifs; cbn -[wrap32]; split; lia.
  Qed.
  #[local] Hint Resolve qm_EXTRA : idm_qdb.
  Lemma qm_COPY_ : kQm arm_COPY_. Proof. unfold arm_COPY_. qcrush. Qed.
  #[local] Hint Resolve qm_COPY_ : idm_qdb.
  Lemma qm_STORED : kQm (arm_STORED iv flush). Proof. unfold arm_STORED. qcrush. Qed.
  Lemma qm_EXLEN : kQm arm_EXLEN. Proof. unfold arm_EXLEN. qcrush. Qed.
  #[local] Hint Resolve qm_EXLEN : idm_qdb.
  Lemma qm_OS : kQm arm_OS. Proof. unfold arm_OS. qcrush. Qed.
  #[local] Hint Resolve qm_OS : idm_qdb.
  Lemma qm_TIME : kQm arm_TIME. Proof. unfold arm_TIME. qcrush. Qed.
  #[local] Hint Resolve qm_TIME : idm_qdb.
  Lemma qm_FLAGS : kQm arm_FLAGS. Proof. unfold arm_FLAGS. qcrush. Qed.

   
  Lemma pm_set_lens : forall i v, kPm (set_lens i v). Proof. intros. unfold set_lens. pcrush. Qed.
  #[local] Hint Resolve pm_set_lens : idm_pdb.
  Lemma pm_lens_repeat : forall c l, kPm (lens_repeat c l).
  Proof. intros c l. unfold lens_repeat. apply kPm_us. intros s H. destruct (loopZ _ _ _) as [[? ?] ?]. exact H. Qed.
  #[local] Hint Resolve pm_lens_repeat : idm_pdb.
  Lemma pm_codelens_body : kPm codelens_body. Proof. unfold codelens_body. pcrush. Qed.
  #[local] Hint Resolve pm_codelens_body : idm_pdb.
  Lemma pm_codelens_while : forall k, kPm (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; pcrush. Qed.
  Lemma pm_lenlens_while1 : forall k, kPm (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; pcrush. Qed.
  Lemma pm_lenlens_while2 : forall k, kPm (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; pcrush. Qed.
End Arms.

 
Lemma kMm_ares : forall {A} (m : AM A), kMm m -> forall n0 n1 w, n1 <= n0 -> Mc n0 n1 w -> Mc n0 n1 (ares_w (m w)).
Proof. intros A m K n0 n1 w N H. specialize (K n0 n1 N w H). destruct (m w); exact K. Qed.
Lemma kPm_ares : forall {A} (m : AM A), kPm m -> forall n0 n1 w, n1 <= n0 -> Pm n0 n1 w -> Mc n0 n1 (ares_w (m w)).
Proof. intros A m K n0 n1 w N H. specialize (K n0 n1 N w H). destruct (m w); [exact (proj1 K) | exact K | exact K]. Qed.
Lemma kQm_ares : forall {A} (m : AM A), kQm m -> forall n0 n1 w, n1 <= n0 -> Pm n0 n1 w -> Mc n0 n1 (ares_w (m w)).
Proof. intros A m K n0 n1 w N H. specialize (K n0 n1 N w H). destruct (m w); exact K. Qed.
 
Lemma srngq_len_m : forall s, SRNGq s -> 0 <= is_length s.
Proof. intros s H. unfold SRNGq in H. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. Qed.
Lemma Pm_of_pinvc : forall NI NO WN TOT0 n0 n1 w, pinvc NI NO WN TOT0 w -> Mc n0 n1 w -> Pm n0 n1 w.
Proof.
  intros NI NO WN TOT0 n0 n1 w PI M. destruct PI as (_ & LR & _). unfold LRNGq in LR.
  destruct LR as (SR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N0 & H0 & NH & P0 & L0 & PL & _).
  pose proof (srngq_len_m _ SR) as LEN.
  split; [exact M|]. split; [exact H0|]. split; [exact L0 | exact LEN].
Qed.
 
Lemma LOAD_next_eq : forall w, ir_next (w_r (LOAD w)) = ic_next_in (w_c (LOAD w)).
Proof. intros [s c r]. reflexivity. Qed.

 
Section Chain.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  Local Ltac msimp := cbn [Z.eqb Pos.eqb Z.compare Pos.compare Pos.compare_cont CODELENS BAD LEN_ LENLENS TABLE].
  #[local] Hint Resolve kMm_aux kMm_set_back kMm_add_back mm_LENEXT : idm_mdb.
   
  Local Ltac mc_close :=
    unfold Mc; cbn [ares_w w_r w_c w_s ir_next ic_next_in];
    repeat match goal with Hx : Mc _ _ _ |- _ =>
      unfold Mc in Hx; cbn [w_r w_c w_s ir_next ic_next_in] in Hx; destruct Hx as [?Hx1 ?Hx2] end;
    split; LiaFastL.lia_fast.
   
  Local Ltac next_close :=
    lazymatch goal with |- ?a <= ?b =>
      match goal with
      | Hq : b + ?h = ?NI', Hr : ?rn + ?rh = ?NI', Hle : ?h <= ?rh, Hx : a <= ?rn |- _ => clear - Hq Hr Hle Hx; lia
      end
    end.

   
  Lemma mm_LEN : forall n0 n1, n1 <= n0 -> forall w, pinvc w -> is_mode (w_s w) = LEN -> Mc n0 n1 w ->
    Mc n0 n1 (ares_w (arm_LEN iv w)).
  Proof.
    intros n0 n1 N w PI Hm H.
    destruct (fastcond iv (w_r w)) eqn:FC.
    - assert (HD : DEBT w).
      { dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
        destruct (len_tab _ SIr eq_refl) as (extL & TL & HextL). cbn [is_codes is_lencode is_lenbits] in TL, HextL.
        destruct (tab_ok_root _ _ _ _ TL) as (Rl1 & Rl2 & Rl3).
        unfold DEBT. cbn [w_s w_r ir_bits ir_hold ir_next]. intros h' Hh' M.
        enough (G : 0 <= lcons (mkIS LEN f_last f_wrap f_havedict f_flags f_dmax f_check f_total f_head f_wbits f_wsize f_whave f_wnext
                  f_window f_window_blk f_hold f_bits f_length f_offset f_extra f_lencode f_distcode f_lenbits f_distbits
                  f_ncode f_nlen f_ndist f_have f_next f_lens f_work f_codes f_sane f_back f_was f_self_blk f_reqwrap f_reqbits) h') by lia.
        unfold lcons. cbv zeta. destruct (is_linkop _);
          [match goal with |- 0 <= code_bits ?a + code_bits ?b => pose proof (code_bits_bound a); pose proof (code_bits_bound b) end
          |match goal with |- 0 <= code_bits ?a => pose proof (code_bits_bound a) end]; lia. }
      pose proof (fast_next_mono iv NI NO WN TOT0 NO32 w PI Hm FC HD) as FM.
      assert (M1 : Mc n0 n1 (LOAD (inflate_fast (RESTORE w)))).
      { destruct H as [A B]. split; [lia | rewrite <- LOAD_next_eq; lia]. }
      unfold arm_LEN. unfold fastcond in FC. unfold abind at 1. unfold gr. rewrite FC. unfold amodify, abind. cbn iota.
      set (w1 := LOAD (inflate_fast (RESTORE w))) in *. clearbody w1.
      unfold gs. cbn iota beta. destruct (is_mode (w_s w1) =? TYPE); [| exact M1].
      exact (kMm_ares _ (kMm_set_back iv (-1)) n0 n1 w1 N M1).
    - unfold arm_LEN. unfold fastcond in FC. unfold abind at 1. unfold gr. rewrite FC. cbn iota.
      lazymatch goal with |- Mc _ _ (ares_w (?m w)) => assert (K : kMm m) by mcrush; exact (kMm_ares m K n0 n1 w N H) end.
  Qed.

  Lemma mm_LEN_ : forall n0 n1, n1 <= n0 -> forall w, pinvc w -> is_mode (w_s w) = LEN_ -> Mc n0 n1 w ->
    Mc n0 n1 (ares_w (arm_LEN_ iv w)).
  Proof.
    intros n0 n1 N w PI Hm H.
    assert (PI1 : pinvc (wset_s w (iset_mode (w_s w) LEN))).
    { dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage. wred. pinv_auto. }
    unfold arm_LEN_, after, abind at 1, set_mode, us. cbv beta iota.
    apply (mm_LEN n0 n1 N _ PI1 ltac:(destruct w as [[] c r]; reflexivity)). destruct w as [s c r]. exact H.
  Qed.

   
  Lemma mm_CODELENS : forall n0 n1, n1 <= n0 -> forall w, pinvc w -> is_mode (w_s w) = CODELENS -> Mc n0 n1 w ->
    Mc n0 n1 (ares_w (arm_CODELENS iv flush w)).
  Proof.
    intros n0 n1 N w PI Hm H. pose proof (LLc NI NO WN TOT0 NI32 NO32 321 w PI Hm) as WL.
    pose proof (kPm_ares _ (pm_codelens_while 321) n0 n1 w N (Pm_of_pinvc NI NO WN TOT0 n0 n1 w PI H)) as HW.
    unfold arm_CODELENS. unfold abind at 1.
    destruct (codelens_while 321 w) as [u w1|w1|rc w1]; cbn [ares_w] in HW |- *; [| exact HW | destruct WL].
    destruct WL as (PI1 & CASES & WLE).
    assert (HW0 : 0 <= is_have (w_s w)).
    { clear - PI. destruct w as [s c r]. destruct PI as (_ & LR & _). apply LRNGq_S in LR. unfold SRNGq in LR. cbn [w_s]. lia. }
    destruct CASES as [MB | (MC & EN & ED & HV)].
    { unfold after. cbv beta iota delta [gs abind]. rewrite MB, Z.eqb_refl. cbv beta iota delta [ctrue aret]. exact HW. }
    clear PI Hm WLE.
    dworld w1. cbn [w_s is_mode is_nlen is_ndist is_have] in MC, EN, ED, HV. pinv_open PI1.
    subst f_mode. sinv_triage. destruct Qcodelens as (QN & QD & QH & QCT & QL15).
    rewrite <- EN, <- ED in HV. cbn [w_r ir_bits] in HV.
    assert (HVE : f_have = f_nlen + f_ndist) by (cbn in HV; lia). clear HV EN ED.
    unfold after. wred. msimp. wred.
    destruct (Z.eqb_spec (arr_get f_lens 256) 0) as [E256|E256]; wred.
    { mc_close. }
    pose proof (inflate_table_lengths LENS f_lens 0 f_nlen f_codes 0 9 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (inflate_table_fail_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work) as FL1. cbv zeta in FL1.
    pose proof (tab_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(clear - QN; lia)
                  ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; clear - Hs HVE QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; clear; lia) ltac:(rewrite Awork; clear - QN; lia)) as TS1.
    pose proof (ARRB_table LENS f_lens 0 f_nlen f_codes 0 9 f_work Sarrb Acodes Awork) as AR1.
    destruct (inflate_table LENS f_lens 0 f_nlen f_codes 0 9 f_work) as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbn [fst snd] in LEN1, FL1, TS1. destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _). wred.
    destruct (Z.eqb_spec ret1 0) as [R1|R1]; wred.
    2:{ mc_close. }
    destruct (TS1 R1) as (TL1 & BL1 & NX1 & _ & OUT1). cbn [it_room] in NX1. unfold ENOUGH_LENS in NX1.
    pose proof (inflate_table_lengths DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as LEN2. cbv zeta in LEN2.
    pose proof (inflate_table_fail_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as FL2. cbv zeta in FL2.
    pose proof (tab_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(clear - QD; lia)
                  ltac:(intros s Hs; apply QL15; clear - Hs HVE QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros _; clear - QD; lia) ltac:(clear; lia) ltac:(clear - NX1 BL1; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; clear - NX1 BL1; lia) ltac:(rewrite LW1, Awork; clear - QD; lia)) as TS2.
    pose proof (ARRB_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 AR1 ltac:(rewrite LT1; exact Acodes) ltac:(rewrite LW1; exact Awork)) as AR2.
    destruct (inflate_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as [[[[ret2 tbl2] next2] db2] work2] eqn:IT2.
    cbn [fst snd] in LEN2, FL2, TS2. destruct LEN2 as [LT2 LW2]. destruct AR2 as (AR2 & _ & _ & _). wred.
    destruct (Z.eqb_spec ret2 0) as [R2|R2]; wred.
    2:{ mc_close. }
    destruct (TS2 R2) as (TD2 & BD2 & NX2 & _ & OUT2). cbn [it_room] in NX2. unfold ENOUGH_DISTS in NX2.
    assert (TL2 : tab_ok LENS (cat tbl2 (CDyn 0)) lb1 next1 = true).
    { apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace next1 with (next1 - 0) by lia. exact TL1. }
      intros i Hi. cbn [cat]. Transparent cat. unfold cat. apply OUT2. lia. }
    assert (TOK : tables_okf (CDyn 0) (CDyn next1) lb1 db2 next2 tbl2 = true).
    { apply tables_okf_dyn_intro; [clear - NX1 NX2 BL1 BD2; lia | clear - NX1 NX2 BL1 BD2; lia | exact TL2 | exact TD2]. }
    pose proof (rep_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(clear - QN; lia)
                  ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; clear - Hs HVE QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; clear; lia) ltac:(rewrite Awork; clear - QN; lia)) as RS1.
    rewrite IT1 in RS1. cbn [fst snd] in RS1. specialize (RS1 R1).
    pose proof (rep_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(clear - QD; lia)
                  ltac:(intros s Hs; apply QL15; clear - Hs HVE QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros _; clear - QD; lia) ltac:(clear; lia) ltac:(clear - NX1 BL1; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; clear - NX1 BL1; lia) ltac:(rewrite LW1, Awork; clear - QD; lia)) as RS2.
    rewrite IT2 in RS2. cbn [fst snd] in RS2. specialize (RS2 R2).
    assert (RL2 : rep_ok (cat tbl2 (CDyn 0)) lb1).
    { apply (rep_ok_ext LENS (cat tbl1 (CDyn 0)) _ lb1 (next1 - 0) TL1); [| exact RS1].
      intros i Hi. Transparent cat. unfold cat. apply OUT2. lia. }
    assert (TREP : rep_ok (cat tbl2 (CDyn 0)) lb1 /\ rep_ok (cat tbl2 (CDyn next1)) db2) by (split; [exact RL2 | exact RS2]).
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - mc_close.
    - lazymatch goal with |- context [arm_LEN_ iv ?wm] =>
        assert (PIm : pinvc wm) by (pinv_auto; intros; first [exact TOK | exact TREP]);
        apply (mm_LEN_ n0 n1 N wm PIm ltac:(reflexivity)) end.
      mc_close.
  Qed.

   
  Lemma mm_LENLENS : forall n0 n1, n1 <= n0 -> forall w, pinvc w -> is_mode (w_s w) = LENLENS -> Mc n0 n1 w ->
    Mc n0 n1 (ares_w (arm_LENLENS iv flush w)).
  Proof.
    intros n0 n1 N w PI Hm H. pose proof (LL1 NI NO WN TOT0 NI32 NO32 19 w PI Hm) as W1.
    pose proof (kPm_ares _ (pm_lenlens_while1 19) n0 n1 w N (Pm_of_pinvc NI NO WN TOT0 n0 n1 w PI H)) as HW1.
    unfold arm_LENLENS. unfold abind at 1.
    destruct (lenlens_while1 19 w) as [u w1|w1|rc w1]; cbn [ares_w] in HW1 |- *; [| exact HW1 | destruct W1].
    destruct W1 as (PI1 & M1 & WLE).
    clear PI Hm WLE.
    unfold abind at 1.
    assert (HV0 : 19 - is_have (w_s w1) <= Z.of_nat 19).
    { clear - PI1 M1. destruct w1 as [s c r]. cbn [w_s] in *. destruct PI1 as (_ & _ & SI & _).
      destruct SI as (_ & _ & _ & _ & QL & _). destruct (QL M1) as (_ & _ & _ & QH & _). cbn [w_s] in QH. lia. }
    pose proof (kPm_ares _ (pm_lenlens_while2 19) n0 n1 w1 N (Pm_of_pinvc NI NO WN TOT0 n0 n1 w1 PI1 HW1)) as HW2.
    destruct (LL2 NI NO WN TOT0 NI32 NO32 19 w1 PI1 M1 HV0) as (w2 & E2 & PI2 & M2 & H19 & ER & _).
    rewrite E2 in HW2 |- *. cbn [ares_w] in HW2. clear E2 PI1 HV0 M1 ER HW1.
    dworld w2. cbn [w_s is_mode is_have] in M2, H19. pinv_open PI2. subst f_mode. subst f_have. sinv_triage.
    destruct Qlenlens as (QN & QD & QC & QH & QL).
    unfold after. wred.
    pose proof (inflate_table_lengths CODES f_lens 0 19 f_codes 0 7 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (inflate_table_fail_shape CODES f_lens 0 19 f_codes 0 7 f_work) as FL1. cbv zeta in FL1.
    assert (L7 : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 7).
    { intros s Hs. rewrite Z.add_0_l. destruct (order_cover s Hs) as (i & Hi & <-). apply QL. lia. }
    pose proof (tab_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work ltac:(lia)
                  ltac:(intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as TS1.
    pose proof (rep_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work ltac:(lia)
                  ltac:(intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as RS1.
    pose proof (ARRB_table CODES f_lens 0 19 f_codes 0 7 f_work Sarrb Acodes Awork) as AR1.
    destruct (inflate_table CODES f_lens 0 19 f_codes 0 7 f_work) as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbn [fst snd] in LEN1, FL1, TS1, RS1. destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _). wred.
    destruct (Z.eqb_spec ret1 0) as [R1|R1]; wred.
    2:{ mc_close. }
    destruct (TS1 R1) as (TC1 & BC1 & NX1 & TL1 & OUT1). cbn [it_room] in NX1. rewrite Z.sub_0_r in TC1. specialize (RS1 R1).
    lazymatch goal with |- context [arm_CODELENS iv flush ?wm] => assert (PIm : pinvc wm) end.
    {  
      pinv_split.
      10: first [assumption | wcl_auto].
      9: first [assumption | kinv_auto].
      8: try binv_auto.
      7: try xinv_auto.
      6: try sinv_easy.
      5: first [assumption | idtac].
      4: first [assumption | (winv_close; conj_solve)].
      3: conj_solve.
      2: conj_solve.
      1: conj_solve.
      all: intros _.
       
      all: split; [exact QN|].
      all: split; [exact QD|].
      all: split; [clear - QN QD; lia|].
      all: split; [| intros; LiaFastL.lia_fast].
      all: unfold ctab_ok; cbn [is_lencode is_lenbits is_next is_codes]; apply ctab_okf_intro; [LiaFastL.lia_fast | exact TC1]. }
    lazymatch goal with |- context [arm_CODELENS iv flush ?wm] => apply (mm_CODELENS n0 n1 N wm PIm ltac:(reflexivity)) end.
    mc_close.
  Qed.

   
  Lemma mm_TABLE : forall n0 n1, n1 <= n0 -> forall w, pinvc w -> is_mode (w_s w) = TABLE -> Mc n0 n1 w ->
    Mc n0 n1 (ares_w (arm_TABLE iv flush w)).
  Proof.
    intros n0 n1 N w PI Hm H. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_TABLE. unfold after. wred.
    needbits_run 14 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. rinv_open RI1. mc_close. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    pose proof (BITSv_bound ho1 5 ltac:(lia)) as B5. change (2 ^ 5) with 32 in B5.
    dropbits 5%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    pose proof (BITSv_bound (Z.shiftr ho1 5) 5 ltac:(lia)) as B5'. change (2 ^ 5) with 32 in B5'.
    dropbits 5%Z RI2 RI3 NI32 NO32. rinv_open RI3.
    pose proof (BITSv_bound (Z.shiftr (Z.shiftr ho1 5) 5) 4 ltac:(lia)) as B4. change (2 ^ 4) with 16 in B4.
    dropbits 4%Z RI3 RI4 NI32 NO32. rinv_open RI4.
    destruct ((286 <? BITSv ho1 5 + 257) || (30 <? BITSv (Z.shiftr ho1 5) 5 + 1)) eqn:OR; wred.
    { unfold Mc; cbn [ares_w w_r w_c w_s ir_next ic_next_in].
      unfold Mc in H; cbn [w_r w_c w_s ir_next ic_next_in] in H. destruct H as [Hx1 Hx2]. rinv_open RIr.
      split.
      - next_close.
      - exact Hx2. }
    apply Bool.orb_false_elim in OR. destruct OR as [O1 O2]. apply Z.ltb_ge in O1. apply Z.ltb_ge in O2.
    lazymatch goal with |- context [arm_LENLENS iv flush ?wm] => assert (PIm : pinvc wm) end.
    { pinv_split.
      10: first [assumption | wcl_auto].
      9: first [assumption | kinv_auto].
      8: try binv_auto.
      7: try xinv_auto.
      6: try sinv_easy.
      5: first [assumption | idtac].
      4: first [assumption | (winv_close; conj_solve)].
      3: conj_solve.
      2: conj_solve.
      1: conj_solve. }
    lazymatch goal with |- context [arm_LENLENS iv flush ?wm] => apply (mm_LENLENS n0 n1 N wm PIm ltac:(reflexivity)) end.
    unfold Mc; cbn [ares_w w_r w_c w_s ir_next ic_next_in].
    unfold Mc in H; cbn [w_r w_c w_s ir_next ic_next_in] in H. destruct H as [Hx1 Hx2]. rinv_open RIr.
    split.
    - next_close.
    - exact Hx2.
  Qed.
End Chain.

 
Section Disp.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  #[local] Hint Resolve mm_DONE mm_LENGTH mm_CHECK mm_LIT mm_MATCH mm_DISTEXT mm_DIST mm_LENEXT mm_TYPEDO mm_TYPE mm_DICT
    mm_DICTID mm_HCRC mm_COMMENT mm_NAME mm_HEAD mm_BAD mm_MEM mm_SYNC : idm_mdb.
  #[local] Hint Resolve qm_COPY qm_EXTRA qm_COPY_ qm_STORED qm_EXLEN qm_OS qm_TIME qm_FLAGS : idm_qdb.

  Theorem dispatch_mono : forall n0 n1, n1 <= n0 -> forall w, pinvc w -> Mc n0 n1 w ->
    Mc n0 n1 (ares_w (dispatch iv flush w)).
  Proof.
    intros n0 n1 N w PI H. pose proof (Pm_of_pinvc NI NO WN TOT0 n0 n1 w PI H) as HP.
    unfold dispatch. unfold abind, gs. cbv beta iota.
    set (m := is_mode (w_s w)) in *. assert (Em : is_mode (w_s w) = m) by reflexivity. clearbody m.
    repeat match goal with
    | |- context [Z.eqb m ?X] => destruct (Z.eqb_spec m X) as [?E|?NE]; [subst m|]
    end.
    all: cbv iota.
     
    all: lazymatch goal with
         | |- Mc _ _ (ares_w (arm_LEN _ _)) => eapply mm_LEN with (NI := NI) (NO := NO) (WN := WN) (TOT0 := TOT0); eassumption
         | |- Mc _ _ (ares_w (arm_LEN_ _ _)) => eapply mm_LEN_ with (NI := NI) (NO := NO) (WN := WN) (TOT0 := TOT0); eassumption
         | |- Mc _ _ (ares_w (arm_CODELENS _ _ _)) =>
             eapply mm_CODELENS with (NI := NI) (NO := NO) (WN := WN) (TOT0 := TOT0); eassumption
         | |- Mc _ _ (ares_w (arm_LENLENS _ _ _)) =>
             eapply mm_LENLENS with (NI := NI) (NO := NO) (WN := WN) (TOT0 := TOT0); eassumption
         | |- Mc _ _ (ares_w (arm_TABLE _ _ _)) => eapply mm_TABLE with (NI := NI) (NO := NO) (WN := WN) (TOT0 := TOT0); eassumption
         | |- Mc _ _ (ares_w (?a _)) =>
             first [ exact (kMm_ares a ltac:(solve [auto 2 with idm_mdb nocore]) n0 n1 w N H)
                   | exact (kQm_ares a ltac:(solve [auto 2 with idm_qdb nocore]) n0 n1 w N HP)
                   | fail 1 "UNCLOSED ARM" a ]
         end.
  Qed.
End Disp.

 
Theorem dispatch_next_mono : forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
  0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w ->
  ir_next (w_r w) <= ir_next (w_r (InflatePadOblivInput.ares_w (dispatch iv flush w))).
Proof.
  intros iv flush NI NO WN TOT0 w NI32 NO32 PI.
  assert (H : Mc (ir_next (w_r w)) (Z.min (ic_next_in (w_c w)) (ir_next (w_r w))) w)
    by (unfold Mc; split; [apply Z.le_refl | apply Z.le_min_l]).
  exact (proj1 (dispatch_mono iv flush NI NO WN TOT0 NI32 NO32 _ _ (Z.le_min_r _ _) w PI H)).
Qed.
 
Theorem dispatch_cnext_mono : forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
  0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w -> ic_next_in (w_c w) <= ir_next (w_r w) ->
  ic_next_in (w_c w) <= ic_next_in (w_c (InflatePadOblivInput.ares_w (dispatch iv flush w)))
  /\ ic_next_in (w_c w) <= ir_next (w_r (InflatePadOblivInput.ares_w (dispatch iv flush w))).
Proof.
  intros iv flush NI NO WN TOT0 w NI32 NO32 PI C.
  assert (H : Mc (ic_next_in (w_c w)) (ic_next_in (w_c w)) w) by (unfold Mc; split; [exact C | apply Z.le_refl]).
  destruct (dispatch_mono iv flush NI NO WN TOT0 NI32 NO32 _ _ (Z.le_refl _) w PI H) as [A B]. split; assumption.
Qed.
