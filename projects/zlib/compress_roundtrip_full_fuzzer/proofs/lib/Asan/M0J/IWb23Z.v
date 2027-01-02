(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            (           the Z-level W23 for O3 ICOST_OK; the frame g-residue named at       ).  NEW.
   The Z model's twin of             's           (       ,         ; spec model): at ivar_ref, an inflate call of the
   Z model keeps windowBits 0 or 8..23.  Only HEAD writes wbits (Z/InflateArms arm_HEAD): 15 on the gzip path and
   len = BITS 4 + 8 (8..23) on the zlib path, each only when the wbits it read is 0; Z's HEAD has no iv_16 branch.
   The frame is spec/zmodel/InflateWbFrame's kp (Section Kp, iterZ_inv, fast_keeps) and IWb15 / IWb23's arm tactic,
   copied over the Z model's own AM (Z/InflateState) and iterZ (Z/ZIface); the call is Z/Inflate's inflate_m, whose
   leave (inf_leave) runs updatewindow through the zalloc hook, so the leave is shown at the SM level for ANY hooks:
   an MRet result keeps is_wbits.  W23z narrows nothing: it is the model's own bound (            's                ).
   - [inflate_m_W23z]: for any hooks and hook state, an MRet result of inflate_m from a W23z state is W23z;
   - [inflate_p_W23z]: the ruled form, at Z.HarnessSmall.inflate_p (inflate_m at ivar_ref and dhooks). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateArms
  ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.HarnessSmall.
Import ListNotations.
Local Open Scope Z_scope.

Definition W23z (s : inflate_state) : Prop := is_wbits s = 0 \/ 8 <= is_wbits s <= 23.

(** ** the kp frame over the Z model's AM (InflateWbFrame's Section Kp, word for word) *)
Definition rkp {A} (P : inflate_state -> Prop) (r : ares A) : Prop :=
  match r with ARun _ w => P (w_s w) | ALeave w => P (w_s w) | ARet _ w => P (w_s w) end.
Definition kp {A} (P : inflate_state -> Prop) (m : AM A) : Prop := forall w, P (w_s w) -> rkp P (m w).

Section Kp.
  Variable P : inflate_state -> Prop.

  Lemma kp_ret : forall {A} (a : A), kp P (aret a). Proof. intros A a w H. exact H. Qed.
  Lemma kp_leave : forall {A}, kp P (@aleave A). Proof. intros A w H. exact H. Qed.
  Lemma kp_return : forall {A} rc, kp P (@areturn A rc). Proof. intros A rc w H. exact H. Qed.
  Lemma kp_bind : forall {A B} (m : AM A) (k : A -> AM B), kp P m -> (forall a, kp P (k a)) -> kp P (abind m k).
  Proof.
    intros A B m k Hm Hk w H. unfold abind. pose proof (Hm w H) as X.
    destruct (m w) as [a w'|w'|rc w']; cbn [rkp] in X |- *; [apply Hk; exact X| exact X| exact X].
  Qed.
  Lemma kp_ifd : forall {A} (b : bool) (m1 m2 : AM A), (b = true -> kp P m1) -> (b = false -> kp P m2) ->
    kp P (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; [apply H1| apply H2]; reflexivity. Qed.
  Lemma kp_gs : forall {A} (f : inflate_state -> A), kp P (gs f). Proof. intros A f w H. exact H. Qed.
  Lemma kp_gs_id : forall {B} (k : inflate_state -> AM B), (forall s, kp P (k s)) -> kp P (abind (gs (fun s => s)) k).
  Proof. intros B k Hk w H. unfold abind, gs. apply Hk. exact H. Qed.
  Lemma kp_gr : forall {A} (f : iregs -> A), kp P (gr f). Proof. intros A f w H. exact H. Qed.
  Lemma kp_ur : forall f, kp P (ur f). Proof. intros f [s c r] H. exact H. Qed.
  Lemma kp_uc : forall f, kp P (uc f). Proof. intros f [s c r] H. exact H. Qed.
  Lemma kp_us : forall f, (forall s, P s -> P (f s)) -> kp P (us f).
  Proof. intros f Hf [s c r] H. exact (Hf s H). Qed.
  Lemma kp_aget : forall {B} (k : iw -> AM B), (forall w, kp P (k w)) -> kp P (abind aget k).
  Proof. intros B k Hk w H. unfold abind, aget. apply Hk. exact H. Qed.
  Lemma kp_amodify : forall f, (forall w, P (w_s w) -> P (w_s (f w))) -> kp P (amodify f).
  Proof. intros f Hf w H. exact (Hf w H). Qed.
  Lemma kp_PULLBYTE : kp P PULLBYTE.
  Proof. intros [s c r] H. unfold PULLBYTE. cbn [w_r w_c]. destruct (ir_have r =? 0); exact H. Qed.
  Lemma kp_NEEDBITS_k : forall k n, kp P (NEEDBITS_k k n).
  Proof.
    induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kp_ret|].
    apply kp_bind; [apply kp_gr| intros b; apply kp_ifd; intros _; [apply kp_bind; [apply kp_PULLBYTE| intros _; apply IH]| apply kp_ret]].
  Qed.
  Lemma kp_DECODE_k : forall k p idx need, kp P (DECODE_k k p idx need).
  Proof.
    induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
    - apply kp_bind; [apply kp_gr| intros hd; apply kp_gs].
    - apply kp_bind; [apply kp_gr| intros hd]. apply kp_bind; [apply kp_gr| intros b].
      apply kp_bind; [apply kp_gs| intros here].
      apply kp_ifd; intros _; [apply kp_ret| apply kp_bind; [apply kp_PULLBYTE| intros _; apply IH]].
  Qed.
End Kp.

Lemma iterK_nat_inv : forall {A B} (P : A -> Prop) (Q : B -> Prop) n (f : A -> A + B) a,
  (forall a, P a -> match f a with inl x => P x | inr b => Q b end) -> P a ->
  match iterK_nat n f a with inl x => P x | inr b => Q b end.
Proof.
  intros A B P Q n. induction n as [|n IH]; intros f a H Ha; cbn [iterK_nat]; [exact Ha|].
  pose proof (H a Ha) as X. destruct (f a); [apply IH; assumption| exact X].
Qed.
Lemma iterZ_inv : forall {A B} (P : A -> Prop) (Q : B -> Prop) n (f : A -> A + B) (d : A -> B) a,
  (forall a, P a -> match f a with inl x => P x | inr b => Q b end) -> (forall a, P a -> Q (d a)) -> P a ->
  Q (iterZ n f d a).
Proof.
  intros A B P Q n f d a H Hd Ha. rewrite iterZ_nat.
  pose proof (iterK_nat_inv P Q (Z.to_nat n) f a H Ha) as X.
  destruct (iterK_nat _ f a); [apply Hd; exact X| exact X].
Qed.

Lemma fast_keeps_z : forall w, is_wbits (w_s (inflate_fast w)) = is_wbits (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

Ltac cb23 := cbn [is_wbits iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total
  iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length
  iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
  iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk].

(** ** the arms keep W23z (IWb23's tactic over the Z model) *)
Lemma bits4_range_z : forall h, 0 <= BITSv h 4 <= 15.
Proof.
  intros h. unfold BITSv, zmask, wrap32. change (Z.land (Z.shiftl 1 4 - 1) 4294967295) with (Z.ones 4).
  rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Z.land h 4294967295) (2 ^ 4) ltac:(lia)) as B.
  change (2 ^ 4) with 16 in B. lia.
Qed.

Lemma kp_bits4_z : forall (P : inflate_state -> Prop) {B} (k : Z -> AM B),
  (forall b, 0 <= b <= 15 -> kp P (k b)) -> kp P (abind (BITS 4) k).
Proof. intros P B k Hk w H. unfold abind, BITS, gr. exact (Hk _ (bits4_range_z _) w H). Qed.

Ltac q23_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold W23z in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  try unfold fixedtables; cb23; first [exact Hs | lia].
Ltac q23_goal Hw := unfold W23z in Hw |- *; try unfold fixedtables; cb23; exact Hw.

Lemma kp23_fast : kp W23z (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w Hw. unfold W23z in *.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  rewrite fast_keeps_z. destruct w as [s c r]. cbn [RESTORE w_s w_c w_r]. cb23. exact Hw.
Qed.

Ltac kp23 := first [assumption | try (progress cbv beta zeta); kp230]
with kp230 :=
  lazymatch goal with
  | |- kp _ (abind (BITS 4) _) => apply kp_bits4_z; intros ? ?; kp23
  | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp23
  | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp23
  | |- kp _ (abind _ _) => apply kp_bind; [kp23 | intros ?; kp23]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kp23
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp23
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp23
  | |- kp _ (aret _) => apply kp_ret
  | |- kp _ aleave => apply kp_leave
  | |- kp _ (areturn _) => apply kp_return
  | |- kp _ (gr _) => apply kp_gr
  | |- kp _ (ur _) => apply kp_ur
  | |- kp _ (uc _) => apply kp_uc
  | |- kp _ (gs _) => apply kp_gs
  | |- kp _ (us _) => apply kp_us; q23_us
  | |- kp _ PULLBYTE => apply kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
  | |- kp _ (crc_input _) => let w := fresh "w" in let Hw := fresh "Hw" in
                             intros w Hw; destruct w; unfold crc_input; cbn [rkp w_s wset_s] in Hw |- *; q23_goal Hw
  | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
  | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact kp23_fast
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | q23_goal Hw]
  | |- kp _ _ => first [ progress unfold NEEDBITS, HOLD, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                           set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp23
                       | progress unfold BITS; kp23 ]
  end.

(** HEAD: the two stores write 15 or len = BITS 4 + 8 *)
Lemma kp23_HEAD : kp W23z (arm_HEAD ivar_ref).
Proof. unfold arm_HEAD. kp23. Qed.

Section Arms.
  Variable fl : Z.

  Lemma kp23_lenlens_while1 : forall k, kp W23z (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp23. Qed.
  Lemma kp23_lenlens_while2 : forall k, kp W23z (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp23. Qed.
  Lemma kp23_codelens_body : kp W23z codelens_body.
  Proof. unfold codelens_body. kp23. Qed.
  Lemma kp23_codelens_while : forall k, kp W23z (codelens_while k).
  Proof. pose proof kp23_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kp23. Qed.

  Lemma kp23_dispatch : kp W23z (dispatch ivar_ref fl).
  Proof.
    pose proof (kp23_lenlens_while1 19) as W1. pose proof (kp23_lenlens_while2 19) as W2.
    pose proof (kp23_codelens_while 321) as W3. pose proof kp23_HEAD as WH.
    unfold dispatch. apply kp_gs_id; intros s.
    repeat (apply kp_ifd; intros _).
    all: first [exact WH | idtac].
    all: unfold arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp23.
  Qed.
End Arms.

Lemma inf_loop_23z : forall fl w, W23z (w_s w) -> W23z (w_s (snd (inf_loop ivar_ref fl w))).
Proof.
  intros fl w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => W23z (w_s w)) (fun p => W23z (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp23_dispatch fl a Ha) as X.
  destruct (dispatch ivar_ref fl a) as [u a'|a'|rc a']; exact X.
Qed.

(** ** the leave, at the SM level: an MRet result keeps is_wbits, whatever the hooks do *)
Lemma mbind_MRet_inv : forall {A B} (m : M A) (f : A -> M B) b, mbind m f = MRet b ->
  exists a, m = MRet a /\ f a = MRet b.
Proof.
  intros A B [a|bs k|c|k] f b H; cbn [mbind] in H; [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H
  | discriminate H].
Qed.

Lemma sbind_MRet_inv : forall {St A B} (m : SM St A) (f : A -> SM St B) st b st', sbind m f st = MRet (b, st') ->
  exists a st1, m st = MRet (a, st1) /\ f a st1 = MRet (b, st').
Proof.
  intros St A B m f st b st' H. unfold sbind in H. apply mbind_MRet_inv in H as [[a st1] [H1 H2]].
  exists a, st1. split; [exact H1| exact H2].
Qed.

Lemma updatewindow_wb : forall {St} (hooks : zhooks St) s src e copy st so st',
  updatewindow hooks s src e copy st = MRet (so, st') -> forall s', so = Some s' -> is_wbits s' = is_wbits s.
Proof.
  intros St hooks s src e copy st so st' H s' Hs'. unfold updatewindow in H.
  apply sbind_MRet_inv in H as [so0 [st1 [H1 H2]]].
  assert (E0 : forall s0, so0 = Some s0 -> is_wbits s0 = is_wbits s).
  { intros s0 Hs0. subst so0. destruct (is_window_blk s) as [b|]; cbv beta iota in H1.
    - unfold sret in H1. injection H1 as <- _. reflexivity.
    - apply sbind_MRet_inv in H1 as [r [st2 [_ H3]]]. unfold sret in H3. injection H3 as H3 _.
      destruct r as [[b g]|]; cbv beta iota in H3; [| discriminate H3]. injection H3 as <-. cb23. reflexivity. }
  destruct so0 as [s0|].
  2: { unfold sret in H2. cbv beta iota in H2. injection H2 as <- _. discriminate Hs'. }
  pose proof (E0 s0 eq_refl) as E. clear E0 H1. unfold sret in H2. cbv beta iota zeta in H2.
  repeat match type of H2 with context [if ?b then _ else _] => destruct b end;
  cbv beta iota in H2; injection H2 as <- _; injection Hs' as <-; cb23; exact E.
Qed.

Lemma inf_leave_wb : forall {St} (hooks : zhooks St) fl w st s' zr st',
  inf_leave hooks fl w st = MRet ((s', zr), st') -> is_wbits s' = is_wbits (w_s w).
Proof.
  intros St hooks fl [ws wc wr] st s' zr st' H. unfold inf_leave in H.
  cbn [RESTORE w_s w_c w_r] in H |- *. cbv zeta in H.
  match type of H with context [if ?b then (_, _) else (_, _)] => destruct b end; cbv beta iota in H.
  all: apply sbind_MRet_inv in H as [so [st1 [H1 H2]]].
  all: destruct so as [s3|]; unfold sret in H2; cbv beta iota in H2; injection H2 as <- _ _; [| cb23; reflexivity].
  all: match type of H1 with (if ?b then _ else _) _ = _ => destruct b end;
       [ rewrite (updatewindow_wb hooks _ _ _ _ _ _ _ H1 s3 eq_refl); cb23; reflexivity
       | unfold sret in H1; injection H1 as <- _; cb23; reflexivity ].
Qed.

(** ** the call *)
Theorem inflate_m_W23z : forall {St} (hooks : zhooks St) s zc fl st s' zr st',
  W23z s -> inflate_m ivar_ref hooks s zc fl st = MRet ((s', zr), st') -> W23z s'.
Proof.
  intros St hooks s zc fl st s' zr st' Hs H. unfold inflate_m in H.
  destruct (inflateStateCheck s); cbv beta iota zeta in H.
  - unfold sret in H. injection H as <- _ _. exact Hs.
  - match type of H with context [inf_loop ivar_ref fl ?w0] =>
      assert (E0 : W23z (w_s w0)) by (unfold W23z, LOAD; cbn [w_s wset_r]; destruct (is_mode s =? TYPE); cb23; exact Hs);
      pose proof (inf_loop_23z fl w0 E0) as X;
      destruct (inf_loop ivar_ref fl w0) as [[|rc] w'] eqn:EL
    end; cbn [snd] in X; cbv beta iota in H.
    + unfold W23z. rewrite (inf_leave_wb hooks fl w' st s' zr st' H). exact X.
    + unfold sret in H. injection H as <- _ _. exact X.
Qed.

(** the ruled form (         ), at the harness's inflate_p (inflate_m at ivar_ref and dhooks) *)
Theorem inflate_p_W23z : forall ans s zc fl,
  W23z s -> W23z (fst (fst
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.inflate_p ans s zc fl))).
Proof.
  intros ans s zc fl Hs. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.inflate_p.
  destruct (inflate_m ivar_ref
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.dhooks s zc fl [ans])
    as [[[s' zr] chs']| bs k| c| k] eqn:E; cbn [fst].
  - exact (inflate_m_W23z _ s zc fl _ s' zr chs' Hs E).
  - exact Hs.
  - exact Hs.
  - exact Hs.
Qed.

(* LIA_LEAK firewall, as InflateWbFrame / IWb15 / IWb23 *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
