(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bFin — a call at Z_FINISH against the same call at Z_NO_FLUSH (pc-inflate,           ;        I4b)

    Part A (this file): the trips, loops and exits.
    - [inf_loop_finish]: the loop at Z_FINISH is the loop at Z_NO_FLUSH (no arm reads Z_FINISH);
    - post-CHECK modes (CHECK, LENGTH, DONE, BAD) stay post-CHECK: a trip that runs lands in BAD, one that leaves
      leaves post-CHECK, none returns;
    - [loop_post]: two loops from EQW post-CHECK states, at any two flushes, stop alike at EQW post-CHECK states;
    - [leave_cmp]: two exits from EQW states, at one flush or at Z_FINISH against Z_NO_FLUSH, neither in MEM, give
      the same consumed count, output and stream, codes equal or Z_BUF_ERROR against Z_OK, and states equal outside
      the window fields (the exit only adds window fields). NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2c.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFlush.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinW.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** The loop at Z_FINISH *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inf_loop_finish : forall iv w, inf_loop iv Z_FINISH w = inf_loop iv Z_NO_FLUSH w.
Proof. intros iv w. unfold inf_loop. apply iterZ_ext. intros x. rewrite dispatch_finish. reflexivity. Qed.

(** ** Post-CHECK modes stay post-CHECK *)

Lemma post_slow : forall iv fl w, PostM (is_mode (w_s w)) -> dispatch iv fl w = dispatch ivar_slow fl w.
Proof.
  intros iv fl w [M | [M | [M | M]]].
  - rewrite (dispatch_CHECK iv fl w M), (dispatch_CHECK ivar_slow fl w M). reflexivity.
  - rewrite (dispatch_LENGTH iv fl w M), (dispatch_LENGTH ivar_slow fl w M). reflexivity.
  - rewrite (dispatch_DONE iv fl w M), (dispatch_DONE ivar_slow fl w M). reflexivity.
  - rewrite (dispatch_BAD iv fl w M), (dispatch_BAD ivar_slow fl w M). reflexivity.
Qed.

Lemma post_run : forall iv fl w w1, PostM (is_mode (w_s w)) -> dispatch iv fl w = ARun tt w1 ->
  is_mode (w_s w1) = BAD.
Proof.
  intros iv fl w w1 HM E. rewrite (post_slow iv fl w HM) in E. apply (run_post_bad fl w w1); [| exact E].
  destruct HM as [M | [M | [M | M]]]; [left | right; left | right; right; left | right; right; right; left]; exact M.
Qed.

Definition NoRet {A} (m : AM A) : Prop := forall w rc w', m w <> ARet rc w'.

Lemma NR_bind : forall {A B} (m : AM A) (f : A -> AM B), NoRet m -> (forall a, NoRet (f a)) -> NoRet (abind m f).
Proof.
  intros A B m f Hm Hf w rc w' E. unfold abind in E. destruct (m w) as [a w1 | w1 | rc1 w1] eqn:Em.
  - exact (Hf a w1 rc w' E).
  - discriminate E.
  - exact (Hm w rc1 w1 Em).
Qed.
Lemma NR_if : forall {A} (b : bool) (m1 m2 : AM A), NoRet m1 -> NoRet m2 -> NoRet (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma NR_ret : forall {A} (a : A), NoRet (aret a). Proof. intros A a w rc w' E. discriminate E. Qed.
Lemma NR_leave : forall {A}, NoRet (@aleave A). Proof. intros A w rc w' E. discriminate E. Qed.
Lemma NR_gs : forall {A} (f : inflate_state -> A), NoRet (gs f). Proof. intros A f w rc w' E. discriminate E. Qed.
Lemma NR_gr : forall {A} (f : iregs -> A), NoRet (gr f). Proof. intros A f w rc w' E. discriminate E. Qed.
Lemma NR_us : forall f, NoRet (us f). Proof. intros f w rc w' E. discriminate E. Qed.
Lemma NR_ur : forall f, NoRet (ur f). Proof. intros f w rc w' E. discriminate E. Qed.
Lemma NR_uc : forall f, NoRet (uc f). Proof. intros f w rc w' E. discriminate E. Qed.
Lemma NR_raw : forall {A} (g : iw -> A), NoRet (fun w => ARun (g w) w). Proof. intros A g w rc w' E. discriminate E. Qed.
Lemma NR_PULLBYTE : NoRet PULLBYTE.
Proof. intros w rc w' E. unfold PULLBYTE in E. destruct (_ =? 0); discriminate E. Qed.
Lemma NR_NEEDBITS_k : forall k n, NoRet (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply NR_ret|].
  apply NR_bind; [apply NR_gr | intros b]. apply NR_if; [| apply NR_ret].
  apply NR_bind; [apply NR_PULLBYTE | intros _; apply IH].
Qed.

End RtBudS.
Ltac nr_step :=
  lazymatch goal with
  | |- NoRet (abind _ _) => apply NR_bind; [| intros ?]
  | |- NoRet (if _ then _ else _) => apply NR_if
  | |- NoRet (aret _) => apply NR_ret
  | |- NoRet aleave => apply NR_leave
  | |- NoRet (gs _) => apply NR_gs
  | |- NoRet (gr _) => apply NR_gr
  | |- NoRet (us _) => apply NR_us
  | |- NoRet (ur _) => apply NR_ur
  | |- NoRet (uc _) => apply NR_uc
  | |- NoRet (fun w => ARun _ w) => apply NR_raw
  | |- NoRet (NEEDBITS_k _ _) => apply NR_NEEDBITS_k
  | |- NoRet (NEEDBITS _) => unfold NEEDBITS; apply NR_NEEDBITS_k
  | |- NoRet HOLD => unfold HOLD; apply NR_gr
  | |- NoRet INITBITS => unfold INITBITS; apply NR_ur
  | |- NoRet (set_mode _) => unfold set_mode
  | |- NoRet (set_msg _) => unfold set_msg
  | |- NoRet (go_bad _) => unfold go_bad
  | |- NoRet (set_adler_check _) => unfold set_adler_check
  | |- NoRet arm_DONE => unfold arm_DONE
  | |- NoRet arm_LENGTH => unfold arm_LENGTH
  | |- NoRet (let _ := _ in _) => cbv zeta
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac nret := repeat nr_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma post_noret : forall iv fl w rc w1, PostM (is_mode (w_s w)) -> dispatch iv fl w <> ARet rc w1.
Proof.
  intros iv fl w rc w1 [M | [M | [M | M]]].
  - rewrite (dispatch_CHECK iv fl w M). assert (H : NoRet arm_CHECK) by (unfold arm_CHECK; nret). exact (H w rc w1).
  - rewrite (dispatch_LENGTH iv fl w M). assert (H : NoRet arm_LENGTH) by nret. exact (H w rc w1).
  - rewrite (dispatch_DONE iv fl w M). assert (H : NoRet arm_DONE) by nret. exact (H w rc w1).
  - rewrite (dispatch_BAD iv fl w M). assert (H : NoRet arm_BAD) by (unfold arm_BAD; nret). exact (H w rc w1).
Qed.

Lemma leave_CHECK : forall w w1, is_mode (w_s w) = CHECK -> arm_CHECK w = ALeave w1 -> PostM (is_mode (w_s w1)).
Proof.
  intros w w1 M E. unfold arm_CHECK in E. rewrite gs_bind in E. cbv beta in E.
  destruct (bind_leave _ _ _ _ E) as [E1 | (ok & w2 & E1 & E2)].
  - destruct (negb (is_wrap (w_s w) =? 0)); [| discriminate E1].
    destruct (bind_leave _ _ _ _ E1) as [E3 | ([] & w3 & E3 & E4)].
    + left. unfold NEEDBITS in E3. rewrite (nb_leave_s 8 32 w w1 E3). exact M.
    + exfalso. revert E4. cbv [abind HOLD gs gr go_bad set_msg set_mode uc us INITBITS ur aret set_adler_check].
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; intros E4; discriminate E4.
  - destruct ok.
    + revert E2. cbv [abind set_mode us]. intros E2.
      set (w3 := wset_s w2 (iset_mode (w_s w2) LENGTH)) in E2.
      assert (M3 : is_mode (w_s w3) = LENGTH) by reflexivity.
      rewrite <- (dispatch_LENGTH ivar_slow Z_NO_FLUSH w3 M3) in E2.
      destruct (post_leave_mode Z_NO_FLUSH w3 w1 (or_introl M3) E2) as [X | X];
        [right; left; exact X | right; right; left; exact X].
    + cbv [aret] in E2. discriminate E2.
Qed.

Lemma post_leave : forall iv fl w w1, PostM (is_mode (w_s w)) -> dispatch iv fl w = ALeave w1 ->
  PostM (is_mode (w_s w1)).
Proof.
  intros iv fl w w1 HM E. pose proof HM as HM'. destruct HM' as [M | [M | [M | M]]].
  - rewrite (dispatch_CHECK iv fl w M) in E. exact (leave_CHECK w w1 M E).
  - rewrite (post_slow iv fl w HM) in E.
    destruct (post_leave_mode fl w w1 (or_introl M) E) as [X | X]; [right; left; exact X | right; right; left; exact X].
  - rewrite (post_slow iv fl w HM) in E.
    destruct (post_leave_mode fl w w1 (or_intror M) E) as [X | X]; [right; left; exact X | right; right; left; exact X].
  - rewrite (dispatch_BAD iv fl w M) in E. cbv [arm_BAD abind ur aleave] in E. injection E as <-.
    right; right; right. exact M.
Qed.

(** ** The loops from EQW post-CHECK states *)

Definition stepf (iv : ivariant) (fl : Z) (w : iw) : iw + (istop * iw) :=
  match dispatch iv fl w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

Lemma stepf_eq : forall iv fl w, stepf iv fl w =
  match dispatch iv fl w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.
Proof. reflexivity. Qed.

Lemma iterK_post : forall n iv fl1 fl2 w1 w2, EQW w1 w2 -> PostM (is_mode (w_s w1)) ->
  match iterK_nat n (stepf iv fl1) w1, iterK_nat n (stepf iv fl2) w2 with
  | inl a1, inl a2 => EQW a1 a2 /\ PostM (is_mode (w_s a1))
  | inr (st1, v1), inr (st2, v2) => st1 = st2 /\ EQW v1 v2 /\ PostM (is_mode (w_s v1))
  | _, _ => False
  end.
Proof.
  induction n as [|n IH]; intros iv fl1 fl2 w1 w2 E HM; cbn [iterK_nat]; [split; assumption|].
  pose proof (dispatch_post iv fl1 w1 w2 E HM) as R.
  assert (HM2 : PostM (is_mode (w_s w2))) by (pose proof E as (_ & _ & Hw); rewrite (WD_mode _ _ Hw); exact HM).
  rewrite (dispatch_post_fl iv fl1 fl2 w2 HM2) in R.
  rewrite (stepf_eq iv fl1 w1), (stepf_eq iv fl2 w2).
  destruct (dispatch iv fl1 w1) as [[] a1 | a1 | rc1 a1] eqn:E1;
    destruct (dispatch iv fl2 w2) as [[] a2 | a2 | rc2 a2] eqn:E2; cbn [RR] in R; try contradiction.
  - destruct R as (_ & R). apply IH; [exact R|]. right; right; right. exact (post_run iv fl1 w1 a1 HM E1).
  - split; [reflexivity|]. split; [exact R | exact (post_leave iv fl1 w1 a1 HM E1)].
  - exfalso. exact (post_noret iv fl1 w1 rc1 a1 HM E1).
Qed.

Theorem loop_post : forall iv fl1 fl2 w1 w2, EQW w1 w2 -> PostM (is_mode (w_s w1)) ->
  fst (inf_loop iv fl1 w1) = fst (inf_loop iv fl2 w2) /\ EQW (snd (inf_loop iv fl1 w1)) (snd (inf_loop iv fl2 w2))
  /\ PostM (is_mode (w_s (snd (inf_loop iv fl1 w1)))).
Proof.
  intros iv fl1 fl2 w1 w2 E HM. unfold inf_loop. rewrite !iterZ_nat.
  pose proof E as (Hc & _ & _).
  replace (ic_avail_in (w_c w2) + ic_avail_out (w_c w2)) with (ic_avail_in (w_c w1) + ic_avail_out (w_c w1))
    by (rewrite Hc; reflexivity).
  pose proof (iterK_post (Z.to_nat (64 * (ic_avail_in (w_c w1) + ic_avail_out (w_c w1) + 64))) iv fl1 fl2 w1 w2 E HM)
    as I. unfold stepf in I.
  destruct (iterK_nat _ _ w1) as [a1 | [st1 v1]]; destruct (iterK_nat _ _ w2) as [a2 | [st2 v2]]; try contradiction.
  - destruct I as (I1 & I2). cbn [fst snd]. split; [reflexivity|]. split; assumption.
  - destruct I as (I1 & I2 & I3). cbn [fst snd]. split; [exact I1|]. split; assumption.
Qed.

(** ** The window fields are an equivalence's only difference *)

Lemma WD_sym : forall s t, WD s t -> WD t s.
Proof. intros s t H. unfold WD in *. rewrite <- H. destruct s. reflexivity. Qed.

Lemma WD_trans : forall s t u, WD s t -> WD t u -> WD s u.
Proof. intros s t u H1 H2. unfold WD in *. rewrite <- H2. rewrite <- H1. reflexivity. Qed.

Lemma WD_set_window : forall s v, WD s (iset_window s v). Proof. intros s v. reflexivity. Qed.
Lemma WD_set_whave : forall s v, WD s (iset_whave s v). Proof. intros s v. reflexivity. Qed.
Lemma WD_set_wnext : forall s v, WD s (iset_wnext s v). Proof. intros s v. reflexivity. Qed.
Lemma WD_set_wsize : forall s v, WD s (iset_wsize s v). Proof. intros s v. reflexivity. Qed.
Lemma WD_set_window_blk : forall s v, WD s (iset_window_blk s v). Proof. intros s v. reflexivity. Qed.

(** peel the window setters off the target, one at a time (a whole-record conversion would unfold arr_blit) *)
End RtBudS.
Ltac wd_chain :=
  repeat lazymatch goal with
  | |- WD ?s ?s => apply WD_refl
  | |- WD ?s (iset_window ?t _) => apply (WD_trans s t); [| apply WD_set_window]
  | |- WD ?s (iset_whave ?t _) => apply (WD_trans s t); [| apply WD_set_whave]
  | |- WD ?s (iset_wnext ?t _) => apply (WD_trans s t); [| apply WD_set_wnext]
  | |- WD ?s (iset_wsize ?t _) => apply (WD_trans s t); [| apply WD_set_wsize]
  | |- WD ?s (iset_window_blk ?t _) => apply (WD_trans s t); [| apply WD_set_window_blk]
  | |- WD ?s (if ?b then _ else _) => destruct b
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma WD_uw_core : forall s src e c, WD s (uw_core s src e c).
Proof. intros s src e c. unfold uw_core. cbv zeta. wd_chain. Qed.

Lemma WD_uw_fresh : forall s b g, WD s (uw_fresh s b g).
Proof. intros s b g. unfold uw_fresh. wd_chain. Qed.

(* Whole-record conversions through nested setters blow up in the unifier (each setter rebuilds 36 fields without
   sharing): destruct the records into their fields first, then reduce. *)
Lemma EQW_RESTORE : forall w1 w2, EQW w1 w2 -> EQW (RESTORE w1) (RESTORE w2).
Proof.
  intros w1 w2 E. rewrite (EQW_to_wwin w1 w2 E). generalize (winof (w_s w2)) as W. intros [a b c0 d e].
  destruct w1 as [[] c r]. split; [reflexivity|]. split; [reflexivity|]. unfold WD. cbn. reflexivity.
Qed.

(** leave_tail: the state part ignores the flush and the window; the answer differs only in its code *)
Lemma leave_tail_cmp : forall fl1 fl2 s t c r, WD s t -> (fl1 = fl2 \/ (fl1 = Z_FINISH /\ fl2 = Z_NO_FLUSH)) ->
  WD (fst (leave_tail fl1 s c r)) (fst (leave_tail fl2 t c r))
  /\ zr_strm (snd (leave_tail fl1 s c r)) = zr_strm (snd (leave_tail fl2 t c r))
  /\ zr_consumed (snd (leave_tail fl1 s c r)) = zr_consumed (snd (leave_tail fl2 t c r))
  /\ zr_output (snd (leave_tail fl1 s c r)) = zr_output (snd (leave_tail fl2 t c r))
  /\ (zr_rc (snd (leave_tail fl1 s c r)) = zr_rc (snd (leave_tail fl2 t c r))
      \/ (zr_rc (snd (leave_tail fl1 s c r)) = Z_BUF_ERROR /\ zr_rc (snd (leave_tail fl2 t c r)) = Z_OK))
  /\ is_mode (fst (leave_tail fl1 s c r)) = is_mode s.
Proof.
  intros fl1 fl2 s t c r H Hf. rewrite <- H. set (W := winof t). clearbody W. clear H.
  destruct W as [a b c0 d e].
  destruct s as [m0 l0 wr0 hd0 fg0 dm0 ck0 tt0 he0 wb0 ws0 wh0 wn0 wi0 wbl0 ho0 bi0 le0 of0 ex0 lc0 dc0 lb0 db0 nc0 nl0
                 nd0 hv0 nx0 ln0 wk0 cd0 sa0 ba0 wa0 sb0].
  unfold leave_tail. cbv zeta.
  cbn [is_wrap is_check is_flags is_total is_bits is_last is_mode iset_total iset_check swin iset_window_blk
       iset_window iset_wnext iset_whave iset_wsize wv_size wv_have wv_next wv_win wv_blk].
  match goal with |- context [if negb (Z.land ?x 4 =? 0) && ?y then _ else _] => destruct (negb (Z.land x 4 =? 0) && y) end;
    cbn [fst snd zr_strm zr_consumed zr_output zr_rc zret_of_icall].
  - split; [unfold WD; cbn; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [| reflexivity].
    destruct Hf as [<- | (-> & ->)]; [left; reflexivity|].
    change (Z_FINISH =? Z_FINISH) with true. change (Z_NO_FLUSH =? Z_FINISH) with false.
    rewrite !orb_true_r, !orb_false_r.
    destruct (ir_ret r =? Z_OK) eqn:Er; rewrite ?andb_true_r, ?andb_false_r.
    + destruct (((ir_in r - ic_avail_in c) =? 0) && ((ir_out r - ic_avail_out c) =? 0));
        [left; reflexivity | right; split; [reflexivity | apply Z.eqb_eq; exact Er]].
    + left. reflexivity.
  - split; [unfold WD; cbn; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [| reflexivity].
    destruct Hf as [<- | (-> & ->)]; [left; reflexivity|].
    change (Z_FINISH =? Z_FINISH) with true. change (Z_NO_FLUSH =? Z_FINISH) with false.
    rewrite !orb_true_r, !orb_false_r.
    destruct (ir_ret r =? Z_OK) eqn:Er; rewrite ?andb_true_r, ?andb_false_r.
    + destruct (((ir_in r - ic_avail_in c) =? 0) && ((ir_out r - ic_avail_out c) =? 0));
        [left; reflexivity | right; split; [reflexivity | apply Z.eqb_eq; exact Er]].
    + left. reflexivity.
Qed.

End RtBudS.
