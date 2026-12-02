(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestart2 — layer 3 per arm: restarting a trip at the state it left in (pc-inflate,           ; Z1's S2)

    [RX X m]: if arm [m] (the arm of mode [X]) leaves from [Ws] at [V'], the next dispatch from [V'] with the big
    run's extra input and room ([partner dI dO W V']) answers what [m] answers on the big run [W]. The flush is
    Z_NO_FLUSH (gzread's), so no arm leaves by a flush exit. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Notation NF := Z_NO_FLUSH.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition RX (X : Z) (m : AM unit) : Prop :=
  forall dI dO Ws W V', More dI dO Ws W -> 0 <= ir_bits (w_r Ws) -> is_mode (w_s Ws) = X -> m Ws = ALeave V' ->
    dispatch ivar_slow NF (partner dI dO W V') = m W.

Lemma disp_at : forall w X, is_mode (w_s w) = X -> dispatch ivar_slow NF w = sel NF X w.
Proof. intros w X H. rewrite dispatch_sel, H. reflexivity. Qed.

(** ** Programs that never leave *)

Definition NoLeave {A} (m : AM A) : Prop := forall w w', m w <> ALeave w'.

Lemma NL_bind : forall {A B} (m : AM A) (f : A -> AM B), NoLeave m -> (forall x, NoLeave (f x)) -> NoLeave (abind m f).
Proof.
  intros A B m f Hm Hf w w' E. unfold abind in E. destruct (m w) as [x w1 | w1 | rc w1] eqn:Em.
  - exact (Hf x w1 w' E).
  - exact (Hm w w1 Em).
  - discriminate E.
Qed.

Lemma NL_ret : forall {A} (x : A), NoLeave (aret x). Proof. intros A x w w' E. discriminate E. Qed.
Lemma NL_return : forall {A} rc, NoLeave (@areturn A rc). Proof. intros A rc w w' E. discriminate E. Qed.
Lemma NL_gs : forall {A} (f : inflate_state -> A), NoLeave (gs f). Proof. intros A f w w' E. discriminate E. Qed.
Lemma NL_gr : forall {A} (f : iregs -> A), NoLeave (gr f). Proof. intros A f w w' E. discriminate E. Qed.
Lemma NL_us : forall f, NoLeave (us f). Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_ur : forall f, NoLeave (ur f). Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_uc : forall f, NoLeave (uc f). Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_if : forall {A} (b : bool) (m1 m2 : AM A), NoLeave m1 -> NoLeave m2 -> NoLeave (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

End RtBudS.
Ltac noleave_step :=
  match goal with
  | |- NoLeave (aret _) => apply NL_ret
  | |- NoLeave (areturn _) => apply NL_return
  | |- NoLeave (gs _) => apply NL_gs
  | |- NoLeave (gr _) => apply NL_gr
  | |- NoLeave (us _) => apply NL_us
  | |- NoLeave (ur _) => apply NL_ur
  | |- NoLeave (uc _) => apply NL_uc
  | |- NoLeave (abind _ _) => apply NL_bind; [| intros ?]
  | |- NoLeave (if _ then _ else _) => apply NL_if
  | |- NoLeave (match ?x with pair _ _ => _ end) => destruct x
  | |- NoLeave (match ?x with Some _ => _ | None => _ end) => destruct x
  | |- NoLeave (let _ := _ in _) => cbv zeta
  | |- NoLeave (set_mode _) => unfold set_mode
  | |- NoLeave (go_bad _) => unfold go_bad, set_msg, set_mode
  | |- NoLeave (set_adler_check _) => unfold set_adler_check
  | |- NoLeave (aux _ _) => unfold aux
  | |- NoLeave (set_back _ _) => unfold set_back
  | |- NoLeave (add_back _ _) => unfold add_back
  | |- NoLeave (DROPBITS _) => unfold DROPBITS
  | |- NoLeave INITBITS => unfold INITBITS
  | |- NoLeave BYTEBITS => unfold BYTEBITS
  | |- NoLeave (BITS _) => unfold BITS
  | |- NoLeave HOLD => unfold HOLD
  | |- NoLeave (CRC2 _) => unfold CRC2
  | |- NoLeave (CRC4 _) => unfold CRC4
  | |- NoLeave (fun w => _) =>
      let w := fresh "w" in let w' := fresh "w'" in let E := fresh "E" in
      intros w w' E; repeat (match type of E with context [match ?x with pair _ _ => _ end] => destruct x end);
      discriminate E
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac noleave := repeat noleave_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** If an arm leaves only where it starts, with nothing changed, the restart is the big run's own dispatch. *)
Lemma RX_start : forall X (m : AM unit) dI dO Ws W V', More dI dO Ws W -> is_mode (w_s Ws) = X ->
  V' = Ws -> sel NF X = m -> dispatch ivar_slow NF (partner dI dO W V') = m W.
Proof.
  intros X m dI dO Ws W V' M Hm -> Hs. rewrite (partner_more_eq dI dO Ws W M).
  rewrite (disp_at W X) by (rewrite (mo_s _ _ _ _ M); exact Hm). rewrite Hs. reflexivity.
Qed.

Lemma NL_use : forall {A} (m : AM A) w w', NoLeave m -> m w = ALeave w' -> False.
Proof. intros A m w w' H E. exact (H w w' E). Qed.

Lemma gr_bind : forall {A B} (f : iregs -> A) (k : A -> AM B) w, abind (gr f) k w = k (f (w_r w)) w.
Proof. reflexivity. Qed.
Lemma gs_bind : forall {A B} (f : inflate_state -> A) (k : A -> AM B) w, abind (gs f) k w = k (f (w_s w)) w.
Proof. reflexivity. Qed.
Lemma if_app : forall {A} (c : bool) (m1 m2 : AM A) w, (if c then m1 else m2) w = if c then m1 w else m2 w.
Proof. intros A c m1 m2 w. destruct c; reflexivity. Qed.

(** ** The arms that leave only where they start *)

Lemma RX_LIT : RX LIT arm_LIT.
Proof.
  intros dI dO Ws W V' M Hb Hm E. apply (RX_start LIT arm_LIT dI dO Ws W V' M Hm); [| reflexivity].
  unfold arm_LIT in E. rewrite gr_bind, if_app in E. destruct (ir_left (w_r Ws) =? 0).
  - unfold aleave in E. injection E as <-. reflexivity.
  - exfalso. eapply NL_use; [| exact E]. noleave.
Qed.

Lemma RX_MATCH : RX MATCH (arm_MATCH ivar_slow).
Proof.
  intros dI dO Ws W V' M Hb Hm E. apply (RX_start MATCH (arm_MATCH ivar_slow) dI dO Ws W V' M Hm); [| reflexivity].
  unfold arm_MATCH in E. rewrite gr_bind, if_app in E. destruct (ir_left (w_r Ws) =? 0).
  - unfold aleave in E. injection E as <-. reflexivity.
  - exfalso. eapply NL_use; [| exact E]. noleave.
Qed.

Lemma RX_COPY : RX COPY arm_COPY.
Proof.
  intros dI dO Ws W V' M Hb Hm E. apply (RX_start COPY arm_COPY dI dO Ws W V' M Hm); [| reflexivity].
  unfold arm_COPY in E. rewrite gs_bind, if_app in E.
  destruct (negb (is_length (w_s Ws) =? 0)).
  - rewrite gr_bind in E. cbv zeta in E. rewrite if_app in E.
    match type of E with (if ?c then _ else _) = _ => destruct c end.
    + unfold aleave in E. injection E as <-. reflexivity.
    + exfalso. eapply NL_use; [| exact E]. noleave.
  - exfalso. eapply NL_use; [| exact E]. noleave.
Qed.

Lemma partner_ret : forall dI dO Ws W c, More dI dO Ws W ->
  partner dI dO W (wset_r Ws (irset_ret (w_r Ws) c)) = wset_r W (irset_ret (w_r W) c).
Proof.
  intros dI dO Ws W c M.
  transitivity (wset_r (partner dI dO W Ws) (irset_ret (w_r (partner dI dO W Ws)) c)); [reflexivity|].
  rewrite (partner_more_eq dI dO Ws W M). reflexivity.
Qed.

(** DONE and BAD set the return code and leave; a restart sets it again. *)
Lemma RX_ret_leave : forall X c, sel NF X = (ur (fun r => irset_ret r c) ;; aleave) ->
  RX X (ur (fun r => irset_ret r c) ;; aleave).
Proof.
  intros X c Hs dI dO Ws W V' M Hb Hm E. cbv [abind ur aleave] in E. injection E as <-.
  rewrite (disp_at _ X) by exact Hm. rewrite Hs. rewrite (partner_ret dI dO Ws W c M).
  cbv [abind ur aleave]. reflexivity.
Qed.

Lemma RX_DONE : RX DONE arm_DONE.
Proof. exact (RX_ret_leave DONE Z_STREAM_END eq_refl). Qed.

Lemma RX_BAD : RX BAD arm_BAD.
Proof. exact (RX_ret_leave BAD Z_DATA_ERROR eq_refl). Qed.

Lemma RX_MEM : RX MEM arm_MEM.
Proof. intros dI dO Ws W V' M Hb Hm E. discriminate E. Qed.

Lemma RX_SYNC : RX SYNC arm_SYNC.
Proof. intros dI dO Ws W V' M Hb Hm E. discriminate E. Qed.

(** ** Where a leave comes from *)

Lemma bind_leave : forall {A B} (m : AM A) (f : A -> AM B) w w', abind m f w = ALeave w' ->
  m w = ALeave w' \/ exists x w1, m w = ARun x w1 /\ f x w1 = ALeave w'.
Proof.
  intros A B m f w w' E. unfold abind in E. destruct (m w) as [x w1 | w1 | rc w1]; [right | left | discriminate E].
  - exists x, w1. split; [reflexivity | exact E].
  - injection E as ->. reflexivity.
Qed.

Lemma nb8 : forall n w, NEEDBITS n w = NEEDBITS_k 8 n w. Proof. reflexivity. Qed.

(** The restart of a NEEDBITS that left. *)
Lemma nb_restart : forall n dI dO Ws W V', More dI dO Ws W -> NEEDBITS n Ws = ALeave V' ->
  0 <= ir_bits (w_r Ws) -> n <= 32 -> NEEDBITS n (partner dI dO W V') = NEEDBITS n W.
Proof.
  intros n dI dO Ws W V' M E Hb Hn. rewrite !nb8 in *. apply (needbits_restart 8 n dI dO Ws W V' M E Hb Hn).
  cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
Qed.

Lemma nb_leave8 : forall n w w', NEEDBITS n w = ALeave w' -> 0 <= ir_bits (w_r w) -> n <= 32 ->
  w_s w' = w_s w /\ w_c w' = w_c w.
Proof. intros n w w' E Hb Hn. destruct (nb_leave 8 n w w' E Hb Hn) as (A & B & _). split; assumption. Qed.

(** ** HCRC *)

Lemma RX_HCRC : RX HCRC arm_HCRC.
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_HCRC in E. rewrite gs_bind in E. cbv beta in E.
  destruct (negb (Z.land (is_flags (w_s Ws)) 512 =? 0)) eqn:F.
  2: { exfalso. eapply NL_use; [| exact E]. noleave. }
  apply bind_leave in E. destruct E as [E | (x & w1 & _ & E2)].
  2: { exfalso. eapply NL_use; [| exact E2]. noleave. }
  apply bind_leave in E. destruct E as [NB | (x & w1 & _ & E3)].
  2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
  destruct (nb_leave8 16 Ws V' NB Hb ltac:(lia)) as (Sv & _).
  rewrite (disp_at _ HCRC) by (cbn [w_s partner]; rewrite Sv; exact Hm). change (sel NF HCRC) with arm_HCRC.
  unfold arm_HCRC. rewrite !gs_bind.
  change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, F.
  unfold abind. rewrite (nb_restart 16 dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
Qed.

(** ** A precondition per mode, and the chain into the next arm *)

Definition RXP (X : Z) (P : iw -> Prop) (m : AM unit) : Prop :=
  forall dI dO Ws W V', More dI dO Ws W -> P Ws -> is_mode (w_s Ws) = X -> m Ws = ALeave V' ->
    dispatch ivar_slow NF (partner dI dO W V') = m W.

Definition BitsOK (w : iw) : Prop := 0 <= ir_bits (w_r w).

Lemma RXP_of_RX : forall X m, RX X m -> RXP X BitsOK m.
Proof. intros X m H. exact H. Qed.

Lemma RXP_of_RX_True : forall X m, RX X m -> (forall dI dO Ws W V', More dI dO Ws W -> m Ws = ALeave V' ->
  0 <= ir_bits (w_r Ws) \/ True) -> RXP X (fun _ => True) m -> RXP X (fun _ => True) m.
Proof. intros X m _ _ H. exact H. Qed.

Definition WCk {A} (m : AM A) : Prop := forall w x w1, m w = ARun x w1 -> w_c w1 = w_c w.

Lemma set_mode_run : forall Y w, set_mode Y w = ARun tt (wset_s w (iset_mode (w_s w) Y)).
Proof. reflexivity. Qed.

Lemma RXP_chain : forall (B : AM unit) Y PY (mY : AM unit) dI dO Ws W V' Ws1,
  MonoA B -> WCk B -> RXP Y PY mY -> More dI dO Ws W -> B Ws = ARun tt Ws1 ->
  PY (wset_s Ws1 (iset_mode (w_s Ws1) Y)) -> abind (set_mode Y) (fun _ => mY) Ws1 = ALeave V' ->
  dispatch ivar_slow NF (partner dI dO W V') = abind B (fun _ => abind (set_mode Y) (fun _ => mY)) W.
Proof.
  intros B Y PY mY dI dO Ws W V' Ws1 HM HW HR M EB HP E.
  destruct (HM dI dO Ws W M) as (R1 & _ & _). destruct (R1 tt Ws1 EB) as (W1 & EW & M1).
  rewrite abind_run, set_mode_run in E.
  destruct (MonoA_set_mode Y dI dO Ws1 W1 M1) as (S1 & _ & _).
  destruct (S1 tt _ (set_mode_run Y Ws1)) as (W2 & EW2 & M2). rewrite set_mode_run in EW2. injection EW2 as <-.
  rewrite (partner_icall dI dO W (wset_s W1 (iset_mode (w_s W1) Y)) V'
             ltac:(cbn [w_c wset_s]; symmetry; exact (HW W tt W1 EW))).
  rewrite (HR dI dO _ _ V' M2 HP eq_refl E).
  rewrite abind_run, EW, abind_run, set_mode_run. reflexivity.
Qed.

Lemma WC_bind : forall {A B} (m : AM A) (f : A -> AM B), WCk m -> (forall x, WCk (f x)) -> WCk (abind m f).
Proof.
  intros A B m f Hm Hf w x w1 E. unfold abind in E. destruct (m w) as [x0 w0 | w0 | rc w0] eqn:Em; try discriminate E.
  rewrite (Hf x0 w0 x w1 E). exact (Hm w x0 w0 Em).
Qed.
Lemma WC_ret : forall {A} (a : A), WCk (aret a). Proof. intros A a w x w1 E. injection E as _ <-. reflexivity. Qed.
Lemma WC_leave : forall {A}, WCk (@aleave A). Proof. intros A w x w1 E. discriminate E. Qed.
Lemma WC_return : forall {A} rc, WCk (@areturn A rc). Proof. intros A rc w x w1 E. discriminate E. Qed.
Lemma WC_gs : forall {A} (f : inflate_state -> A), WCk (gs f). Proof. intros A f w x w1 E. injection E as _ <-. reflexivity. Qed.
Lemma WC_gr : forall {A} (f : iregs -> A), WCk (gr f). Proof. intros A f w x w1 E. injection E as _ <-. reflexivity. Qed.
Lemma WC_us : forall f, WCk (us f). Proof. intros f w x w1 E. injection E as _ <-. reflexivity. Qed.
Lemma WC_ur : forall f, WCk (ur f). Proof. intros f w x w1 E. injection E as _ <-. reflexivity. Qed.
Lemma WC_if : forall {A} (b : bool) (m1 m2 : AM A), WCk m1 -> WCk m2 -> WCk (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma WC_PULLBYTE : WCk PULLBYTE.
Proof. intros w x w1 E. unfold PULLBYTE in E. destruct (_ =? 0); [discriminate E|]. injection E as _ <-. reflexivity. Qed.
Lemma WC_NEEDBITS_k : forall k n, WCk (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply WC_ret|].
  apply WC_bind; [apply WC_gr | intros b]. apply WC_if; [| apply WC_ret].
  apply WC_bind; [apply WC_PULLBYTE | intros _; apply IH].
Qed.
Lemma WC_DECODE_k : forall k p index need, WCk (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply WC_bind; [apply WC_gr | intros h; apply WC_gs].
  - apply WC_bind; [apply WC_gr | intros h]. apply WC_bind; [apply WC_gr | intros b].
    apply WC_bind; [apply WC_gs | intros e]. apply WC_if; [apply WC_ret|].
    apply WC_bind; [apply WC_PULLBYTE | intros _; apply IH].
Qed.

End RtBudS.
Ltac wck_step :=
  match goal with
  | |- WCk (aret _) => apply WC_ret
  | |- WCk aleave => apply WC_leave
  | |- WCk (areturn _) => apply WC_return
  | |- WCk (gs _) => apply WC_gs
  | |- WCk (gr _) => apply WC_gr
  | |- WCk (us _) => apply WC_us
  | |- WCk (ur _) => apply WC_ur
  | |- WCk (abind _ _) => apply WC_bind; [| intros ?]
  | |- WCk (if _ then _ else _) => apply WC_if
  | |- WCk (match ?x with pair _ _ => _ end) => destruct x
  | |- WCk (let _ := _ in _) => cbv zeta
  | |- WCk (NEEDBITS _) => apply WC_NEEDBITS_k
  | |- WCk (DECODE1 _ _) => apply WC_DECODE_k
  | |- WCk (DECODE2 _ _) => apply WC_DECODE_k
  | |- WCk (set_mode _) => unfold set_mode
  | |- WCk (aux _ _) => unfold aux
  | |- WCk (set_back _ _) => unfold set_back
  | |- WCk (add_back _ _) => unfold add_back
  | |- WCk (DROPBITS _) => unfold DROPBITS
  | |- WCk INITBITS => unfold INITBITS
  | |- WCk BYTEBITS => unfold BYTEBITS
  | |- WCk (BITS _) => unfold BITS
  | |- WCk HOLD => unfold HOLD
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac wck := repeat wck_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** The arms that leave only where they start, at no precondition. *)
Lemma RXT_MATCH : RXP MATCH (fun _ => True) (arm_MATCH ivar_slow).
Proof.
  intros dI dO Ws W V' M _ Hm E. apply (RX_start MATCH (arm_MATCH ivar_slow) dI dO Ws W V' M Hm); [| reflexivity].
  unfold arm_MATCH in E. rewrite gr_bind, if_app in E. destruct (ir_left (w_r Ws) =? 0).
  - unfold aleave in E. injection E as <-. reflexivity.
  - exfalso. eapply NL_use; [| exact E]. noleave.
Qed.

Lemma RXT_LIT : RXP LIT (fun _ => True) arm_LIT.
Proof.
  intros dI dO Ws W V' M _ Hm E. apply (RX_start LIT arm_LIT dI dO Ws W V' M Hm); [| reflexivity].
  unfold arm_LIT in E. rewrite gr_bind, if_app in E. destruct (ir_left (w_r Ws) =? 0).
  - unfold aleave in E. injection E as <-. reflexivity.
  - exfalso. eapply NL_use; [| exact E]. noleave.
Qed.

Lemma RXT_COPY : RXP COPY (fun _ => True) arm_COPY.
Proof.
  intros dI dO Ws W V' M _ Hm E. apply (RX_start COPY arm_COPY dI dO Ws W V' M Hm); [| reflexivity].
  unfold arm_COPY in E. rewrite gs_bind, if_app in E.
  destruct (negb (is_length (w_s Ws) =? 0)).
  - rewrite gr_bind in E. cbv zeta in E. rewrite if_app in E.
    match type of E with (if ?c then _ else _) = _ => destruct c end.
    + unfold aleave in E. injection E as <-. reflexivity.
    + exfalso. eapply NL_use; [| exact E]. noleave.
  - exfalso. eapply NL_use; [| exact E]. noleave.
Qed.

(** ** DISTEXT, then MATCH *)

Lemma RX_DISTEXT : RXP DISTEXT (fun w => BitsOK w /\ 0 <= is_extra (w_s w) <= 15) (arm_DISTEXT ivar_slow).
Proof.
  intros dI dO Ws W V' M (Hb & He) Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_DISTEXT in E. rewrite gs_bind in E. cbv beta in E.
  apply bind_leave in E. destruct E as [E1 | ([] & Ws1 & EB & E2)].
  - destruct (negb (is_extra (w_s Ws) =? 0)) eqn:C; [| discriminate E1].
    apply bind_leave in E1. destruct E1 as [NB | (x & w1 & _ & E3)].
    2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
    destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ DISTEXT) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF DISTEXT) with (arm_DISTEXT ivar_slow). unfold arm_DISTEXT. rewrite !gs_bind.
    change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, C.
    unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - unfold arm_DISTEXT. rewrite gs_bind, Hs.
    apply (RXP_chain _ MATCH (fun _ => True) (arm_MATCH ivar_slow) dI dO Ws W V' Ws1); try assumption; [| | | exact I].
    + monoa.
    + wck.
    + exact RXT_MATCH.
Qed.

(** ** The chain, when the arm's head also writes the counters or the message (CHECK, go_bad) *)

Definition IC6 (c c' : icall) : Prop :=
  ic_input c' = ic_input c /\ ic_next_in c' = ic_next_in c /\ ic_avail_in c' = ic_avail_in c
  /\ ic_outbuf c' = ic_outbuf c /\ ic_next_out c' = ic_next_out c /\ ic_avail_out c' = ic_avail_out c.

Definition WC6k {A} (m : AM A) : Prop := forall w x w1, m w = ARun x w1 -> IC6 (w_c w) (w_c w1).

Lemma partner_ic6 : forall dI dO W W1 V, IC6 (w_c W) (w_c W1) -> partner dI dO W V = partner dI dO W1 V.
Proof.
  intros dI dO W W1 V (A & B & C & D & E & F). unfold partner. rewrite A, B, C, D, E, F. reflexivity.
Qed.

Lemma WC6_of_WCk : forall {A} (m : AM A), WCk m -> WC6k m.
Proof. intros A m H w x w1 E. rewrite (H w x w1 E). repeat split. Qed.

Lemma WC6_bind : forall {A B} (m : AM A) (f : A -> AM B), WC6k m -> (forall x, WC6k (f x)) -> WC6k (abind m f).
Proof.
  intros A B m f Hm Hf w x w1 E. unfold abind in E. destruct (m w) as [x0 w0 | w0 | rc w0] eqn:Em; try discriminate E.
  destruct (Hm w x0 w0 Em) as (A1 & B1 & C1 & D1 & E1 & F1). destruct (Hf x0 w0 x w1 E) as (A2 & B2 & C2 & D2 & E2 & F2).
  unfold IC6. rewrite A2, B2, C2, D2, E2, F2. repeat split; assumption.
Qed.

Lemma WC6_if : forall {A} (b : bool) (m1 m2 : AM A), WC6k m1 -> WC6k m2 -> WC6k (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma WC6_uc : forall f, (forall c, IC6 c (f c)) -> WC6k (uc f).
Proof. intros f H w x w1 E. injection E as _ <-. exact (H (w_c w)). Qed.

Lemma WC6_fun_ret : forall {A} (g : iw -> A), WC6k (fun w => ARun (g w) w).
Proof. intros A g w x w1 E. injection E as _ <-. repeat split. Qed.

End RtBudS.
Ltac wc6_step :=
  match goal with
  | |- WC6k (abind _ _) => apply WC6_bind; [| intros ?]
  | |- WC6k (if _ then _ else _) => apply WC6_if
  | |- WC6k (match ?x with pair _ _ => _ end) => destruct x
  | |- WC6k (let _ := _ in _) => cbv zeta
  | |- WC6k (uc _) => apply WC6_uc; intros ?; repeat split
  | |- WC6k (fun w => ARun _ w) => apply WC6_fun_ret
  | |- WC6k (go_bad _) => unfold go_bad, set_msg
  | |- WC6k (set_msg _) => unfold set_msg
  | |- WC6k (set_adler_check _) => unfold set_adler_check
  | |- WC6k _ => apply WC6_of_WCk; wck
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac wc6 := repeat wc6_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma RXP_chainK : forall {A} (B : AM A) (K : A -> AM unit) x Y PY (mY : AM unit) dI dO Ws W V' Ws1,
  MonoA B -> WC6k B -> RXP Y PY mY -> More dI dO Ws W -> B Ws = ARun x Ws1 ->
  K x = abind (set_mode Y) (fun _ => mY) ->
  PY (wset_s Ws1 (iset_mode (w_s Ws1) Y)) -> abind (set_mode Y) (fun _ => mY) Ws1 = ALeave V' ->
  dispatch ivar_slow NF (partner dI dO W V') = abind B K W.
Proof.
  intros A B K x Y PY mY dI dO Ws W V' Ws1 HM HW HR M EB HK HP E.
  destruct (HM dI dO Ws W M) as (R1 & _ & _). destruct (R1 x Ws1 EB) as (W1 & EW & M1).
  rewrite abind_run, set_mode_run in E.
  destruct (MonoA_set_mode Y dI dO Ws1 W1 M1) as (S1 & _ & _).
  destruct (S1 tt _ (set_mode_run Y Ws1)) as (W2 & EW2 & M2). rewrite set_mode_run in EW2. injection EW2 as <-.
  rewrite (partner_ic6 dI dO W (wset_s W1 (iset_mode (w_s W1) Y)) V' ltac:(cbn [w_c wset_s]; exact (HW W x W1 EW))).
  rewrite (HR dI dO _ _ V' M2 HP eq_refl E).
  rewrite abind_run, EW, HK, abind_run, set_mode_run. reflexivity.
Qed.

(** ** CHECK, then LENGTH, then DONE *)

Lemma RXT_DONE : RXP DONE (fun _ => True) arm_DONE.
Proof.
  intros dI dO Ws W V' M _ Hm E. cbv [arm_DONE abind ur aleave] in E. injection E as <-.
  rewrite (disp_at _ DONE) by exact Hm. change (sel NF DONE) with arm_DONE.
  rewrite (partner_ret dI dO Ws W Z_STREAM_END M). cbv [arm_DONE abind ur aleave]. reflexivity.
Qed.

Lemma RX_LENGTH : RXP LENGTH BitsOK arm_LENGTH.
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_LENGTH in E. rewrite gs_bind in E. cbv beta in E.
  apply bind_leave in E. destruct E as [E1 | (st & Ws1 & EB & E2)].
  - destruct (negb (is_wrap (w_s Ws) =? 0) && negb (is_flags (w_s Ws) =? 0)) eqn:C; [| discriminate E1].
    apply bind_leave in E1. destruct E1 as [NB | (x & w1 & _ & E3)].
    2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
    destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ LENGTH) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF LENGTH) with arm_LENGTH. unfold arm_LENGTH. rewrite !gs_bind.
    change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, C.
    unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - destruct st; [| discriminate E2].
    unfold arm_LENGTH. rewrite gs_bind, Hs.
    apply (RXP_chainK _ _ true DONE (fun _ => True) arm_DONE dI dO Ws W V' Ws1); try assumption;
      [ monoa | wc6 | exact RXT_DONE | reflexivity | exact I ].
Qed.

Lemma WC6_check_mid : WC6k check_mid.
Proof.
  intros w x w1 E. rewrite check_mid_split, acct_run in E.
  destruct (acct_fields w) as (_ & _ & A1 & A2 & _ & _).
  assert (C6 : IC6 (w_c w) (w_c (acct_st w))).
  { unfold acct_st, acct_k. cbv [abind gr ur uc us gs aret set_adler_check].
    destruct (negb _ && negb _); cbn; repeat split. }
  assert (R6 : WC6k ck_rest) by (unfold ck_rest; wc6).
  destruct (R6 _ _ _ E) as (B1 & B2 & B3 & B4 & B5 & B6). destruct C6 as (D1 & D2 & D3 & D4 & D5 & D6).
  unfold IC6. rewrite B1, B2, B3, B4, B5, B6. repeat split; assumption.
Qed.

Lemma check_mid_bits : forall w w1, check_mid w = ARun true w1 -> ir_bits (w_r w1) = 0.
Proof.
  intros w w1 E. rewrite check_mid_split, acct_run in E. unfold ck_rest in E.
  cbv [abind HOLD gr gs] in E. cbv zeta in E.
  match type of E with (if ?c then _ else _) _ = _ => destruct c end.
  - cbv [go_bad set_msg set_mode uc us abind aret] in E. discriminate E.
  - cbv [INITBITS ur abind aret] in E. injection E as <-. reflexivity.
Qed.

Lemma RX_CHECK : RXP CHECK (fun w => BitsOK w /\ is_wrap (w_s w) <> 0) arm_CHECK.
Proof.
  intros dI dO Ws W V' M (Hb & Hw) Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  rewrite arm_CHECK_eq in E. destruct (negb (is_wrap (w_s Ws) =? 0)) eqn:C.
  2: { exfalso. apply negb_false_iff, Z.eqb_eq in C. exact (Hw C). }
  apply bind_leave in E. destruct E as [E1 | (ok & Ws1 & EB & E2)].
  - apply bind_leave in E1. destruct E1 as [NB | (x & w1 & _ & E3)].
    2: { exfalso. eapply NL_use; [| exact E3]. unfold check_mid. noleave. }
    destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ CHECK) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF CHECK) with arm_CHECK. rewrite !arm_CHECK_eq.
    change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, C.
    unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - destruct ok; [| discriminate E2].
    rewrite arm_CHECK_eq, Hs, C.
    assert (Bits : ir_bits (w_r Ws1) = 0).
    { apply bind_arun0 in EB. destruct EB as (x1 & w1 & _ & EB). exact (check_mid_bits w1 Ws1 EB). }
    apply (RXP_chainK _ Kck true LENGTH BitsOK arm_LENGTH dI dO Ws W V' Ws1); try assumption.
    + apply MonoA_bind; [apply MonoA_NEEDBITS | intros _; exact MonoA_check_mid].
    + apply WC6_bind; [apply WC6_of_WCk, WC_NEEDBITS_k | intros _; exact WC6_check_mid].
    + exact RX_LENGTH.
    + reflexivity.
    + unfold BitsOK. cbn [w_r wset_s]. lia.
Qed.

(** ** TYPEDO and TYPE: only the NEEDBITS 3 leaves *)

Lemma OWN_TYPEDO : forall dI dO Ws W V', More dI dO Ws W -> BitsOK Ws -> arm_TYPEDO ivar_slow NF Ws = ALeave V' ->
  w_s V' = w_s Ws /\ arm_TYPEDO ivar_slow NF (partner dI dO W V') = arm_TYPEDO ivar_slow NF W.
Proof.
  intros dI dO Ws W V' M Hb E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_TYPEDO in E. change (iv_flush_exits ivar_slow && (NF =? Z_TREES)) with false in E.
  rewrite gs_bind in E. cbv beta in E.
  destruct (negb (is_last (w_s Ws) =? 0)) eqn:C.
  { exfalso. eapply NL_use; [| exact E]. noleave. }
  apply bind_leave in E. destruct E as [NB | (x & w1 & _ & E3)].
  2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
  destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _). split; [exact Sv|].
  unfold arm_TYPEDO. rewrite !gs_bind.
  change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, C.
  unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
Qed.

Lemma RX_TYPEDO : RXP TYPEDO BitsOK (arm_TYPEDO ivar_slow NF).
Proof.
  intros dI dO Ws W V' M Hb Hm E. destruct (OWN_TYPEDO dI dO Ws W V' M Hb E) as (Sv & Eq).
  rewrite (disp_at _ TYPEDO) by (cbn [w_s partner]; rewrite Sv; exact Hm).
  change (sel NF TYPEDO) with (arm_TYPEDO ivar_slow NF). exact Eq.
Qed.

Lemma RX_TYPE : RXP TYPE BitsOK (arm_TYPE ivar_slow NF).
Proof.
  intros dI dO Ws W V' M Hb Hm E. unfold arm_TYPE in E |- *.
  change (iv_flush_exits ivar_slow && ((NF =? Z_BLOCK) || (NF =? Z_TREES))) with false in E |- *.
  destruct (OWN_TYPEDO dI dO Ws W V' M Hb E) as (Sv & Eq).
  rewrite (disp_at _ TYPE) by (cbn [w_s partner]; rewrite Sv; exact Hm).
  change (sel NF TYPE) with (arm_TYPE ivar_slow NF). unfold arm_TYPE.
  change (iv_flush_exits ivar_slow && ((NF =? Z_BLOCK) || (NF =? Z_TREES))) with false. exact Eq.
Qed.

(** ** HEAD: only the NEEDBITS 16 leaves *)

Lemma RX_HEAD : RXP HEAD BitsOK (arm_HEAD ivar_slow).
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_HEAD in E. rewrite gs_bind in E. cbv beta in E.
  destruct (is_wrap (w_s Ws) =? 0) eqn:C.
  { exfalso. eapply NL_use; [| exact E]. noleave. }
  apply bind_leave in E. destruct E as [NB | (x & w1 & _ & E3)].
  2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
  destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
  rewrite (disp_at _ HEAD) by (cbn [w_s partner]; rewrite Sv; exact Hm).
  change (sel NF HEAD) with (arm_HEAD ivar_slow). unfold arm_HEAD. rewrite !gs_bind.
  change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, C.
  unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
Qed.

(** ** COPY_ and STORED *)

Lemma RXT_COPY_ : RXP COPY_ (fun _ => True) arm_COPY_.
Proof.
  intros dI dO Ws W V' M _ Hm E.
  change (arm_COPY_ W) with (abind (aret tt) (fun _ => abind (set_mode COPY) (fun _ => arm_COPY)) W).
  apply (RXP_chainK (aret tt) _ tt COPY (fun _ => True) arm_COPY dI dO Ws W V' Ws); try assumption;
    [apply MonoA_ret | apply WC6_of_WCk, WC_ret | exact RXT_COPY | reflexivity | reflexivity | exact I].
Qed.

Lemma nb_leave_bits : forall k n w w', NEEDBITS_k k n w = ALeave w' -> 0 <= ir_bits (w_r w) -> n <= 32 ->
  exists h, 0 <= h /\ ir_bits (w_r w') = ir_bits (w_r w) + 8 * h /\ ir_bits (w_r w') < n.
Proof.
  induction k as [|k IH]; intros n w w' E Hb Hn.
  - cbn [NEEDBITS_k] in E. discriminate E.
  - rewrite nb_unfold in E. destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [Lt|Ge]; [| discriminate E].
    destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:P; [| | discriminate E].
    + destruct (pull_bits w w1 P) as (_ & _ & B1 & _). rewrite ?wrap32_id in B1 by lia.
      destruct (IH n w1 w' E ltac:(lia) Hn) as (h & Hh & B2 & B3). exists (h + 1). split; [lia | split; lia].
    + injection E as <-. unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [| discriminate P].
      injection P as <-. exists 0. split; [lia | split; lia].
Qed.

(** Walking a chain: peel one head the small run completed; finish at [set_mode Y ;; mY]. *)
Lemma RXP_peel : forall {A} (m1 : AM A) (REST : A -> AM unit) dI dO Ws W V' x Ws1,
  MonoA m1 -> WC6k m1 -> More dI dO Ws W -> m1 Ws = ARun x Ws1 ->
  (forall W1, More dI dO Ws1 W1 -> dispatch ivar_slow NF (partner dI dO W1 V') = REST x W1) ->
  dispatch ivar_slow NF (partner dI dO W V') = abind m1 REST W.
Proof.
  intros A m1 REST dI dO Ws W V' x Ws1 HM HW M E1 H.
  destruct (HM dI dO Ws W M) as (R1 & _ & _). destruct (R1 x Ws1 E1) as (W1 & EW & M1).
  rewrite (partner_ic6 dI dO W W1 V' (HW W x W1 EW)), (H W1 M1). rewrite abind_run, EW. reflexivity.
Qed.

Lemma RXP_last : forall Y PY (mY : AM unit) dI dO Ws W V', RXP Y PY mY -> More dI dO Ws W ->
  PY (wset_s Ws (iset_mode (w_s Ws) Y)) -> abind (set_mode Y) (fun _ => mY) Ws = ALeave V' ->
  dispatch ivar_slow NF (partner dI dO W V') = abind (set_mode Y) (fun _ => mY) W.
Proof.
  intros Y PY mY dI dO Ws W V' HR M HP E.
  change (abind (set_mode Y) (fun _ => mY) W) with (abind (aret tt) (fun _ => abind (set_mode Y) (fun _ => mY)) W).
  apply (RXP_chainK (aret tt) _ tt Y PY mY dI dO Ws W V' Ws); try assumption;
    [apply MonoA_ret | apply WC6_of_WCk, WC_ret | reflexivity | reflexivity].
Qed.

Lemma leave_noleave : forall {A B} (m : AM A) (f : A -> AM B) w w', abind m f w = ALeave w' -> NoLeave m ->
  exists x w1, m w = ARun x w1 /\ f x w1 = ALeave w'.
Proof.
  intros A B m f w w' E H. apply bind_leave in E. destruct E as [E | E]; [exfalso; exact (H w w' E) | exact E].
Qed.

Lemma land7_mul8 : forall x h, Z.land x 7 = 0 -> 0 <= x -> 0 <= h -> Z.land (x + 8 * h) 7 = 0.
Proof.
  intros x h H Hx Hh. change 7 with (Z.ones 3) in *. rewrite Z.land_ones in * by lia.
  replace (x + 8 * h) with (x + h * 2 ^ 3) by (cbn; lia). rewrite Z.mod_add by lia. exact H.
Qed.

Lemma land7_bytebits : forall x, 0 <= x -> Z.land (x - Z.land x 7) 7 = 0.
Proof.
  intros x Hx. change 7 with (Z.ones 3). rewrite !Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 3) ltac:(lia)) as B.
  replace (x - x mod 2 ^ 3) with ((x / 2 ^ 3) * 2 ^ 3) by (pose proof (Z.div_mod x (2 ^ 3)); lia).
  apply Z.mod_mul. lia.
Qed.

Lemma bytebits_noop : forall w, Z.land (ir_bits (w_r w)) 7 = 0 -> 0 <= ir_bits (w_r w) < 2 ^ 32 ->
  BYTEBITS w = ARun tt w.
Proof.
  intros [s c r] H Hb. cbn [w_r] in H, Hb. unfold BYTEBITS, ur. cbn [w_r wset_r]. cbv zeta. rewrite H.
  rewrite Z.shiftr_0_r, Z.sub_0_r, ?wrap32_id by exact Hb. destruct r. reflexivity.
Qed.

Lemma bytebits_run : forall w x w1, BYTEBITS w = ARun x w1 -> 0 <= ir_bits (w_r w) < 2 ^ 32 ->
  w_s w1 = w_s w /\ w_c w1 = w_c w /\ Z.land (ir_bits (w_r w1)) 7 = 0 /\ 0 <= ir_bits (w_r w1) < 2 ^ 32.
Proof.
  intros w x w1 E Hb. unfold BYTEBITS, ur in E. injection E as _ <-. cbn [w_s w_c w_r wset_r ir_bits irset_bits].
  cbv zeta. split; [reflexivity|]. split; [reflexivity|].
  pose proof (Z.land_nonneg (ir_bits (w_r w)) 7) as L1.
  assert (L2 : Z.land (ir_bits (w_r w)) 7 <= ir_bits (w_r w)).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. apply Z.mod_le; lia. }
  rewrite ?wrap32_id by lia. split; [apply land7_bytebits; lia | lia].
Qed.

Definition BitsOK2 (w : iw) : Prop := 0 <= ir_bits (w_r w) < 2 ^ 32.

Lemma RXP_STORED : RXP STORED BitsOK2 (arm_STORED ivar_slow NF).
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_STORED in E. change (iv_flush_exits ivar_slow && (NF =? Z_TREES)) with false in E.
  destruct (leave_noleave _ _ _ _ E ltac:(noleave)) as ([] & Ws1 & EBs & E1).
  destruct (bytebits_run Ws tt Ws1 EBs Hb) as (S1 & C1 & Hb1m & Hb1).
  apply bind_leave in E1. destruct E1 as [NB | ([] & Ws2 & ENB & E2)].
  - (* the NEEDBITS 32 left: restart it *)
    destruct (MonoA_BYTEBITS dI dO Ws W M) as (B1 & _ & _). destruct (B1 tt Ws1 EBs) as (W1 & EBW & M1).
    destruct (nb_leave8 _ Ws1 V' NB ltac:(lia) ltac:(lia)) as (Sv & _).
    destruct (nb_leave_bits 8 32 Ws1 V' NB ltac:(lia) ltac:(lia)) as (h & Hh & Bv & Bv').
    rewrite (disp_at _ STORED) by (cbn [w_s partner]; rewrite Sv, S1; exact Hm).
    change (sel NF STORED) with (arm_STORED ivar_slow NF). unfold arm_STORED.
    change (iv_flush_exits ivar_slow && (NF =? Z_TREES)) with false.
    rewrite (abind_run BYTEBITS _ (partner dI dO W V')), (abind_run BYTEBITS _ W), EBW.
    rewrite (bytebits_noop (partner dI dO W V')).
    2: { cbn [w_r partner ir_bits]. rewrite Bv. apply land7_mul8; [exact Hb1m | lia | exact Hh]. }
    2: { cbn [w_r partner ir_bits]. lia. }
    rewrite (partner_icall dI dO W W1 V' ltac:(symmetry; exact (WC_ur _ _ _ _ EBW))).
    unfold abind. rewrite (nb_restart _ dI dO Ws1 W1 V' M1 NB ltac:(lia) ltac:(lia)). reflexivity.
  - (* it ran: the leave is in COPY_ *)
    rewrite abind_run in E2. unfold HOLD, gr in E2. cbv beta iota in E2.
    destruct (negb (Z.land (ir_hold (w_r Ws2)) 65535 =? Z.lxor (Z.shiftr (ir_hold (w_r Ws2)) 16) 65535)) eqn:C.
    { exfalso. eapply NL_use; [| exact E2]. noleave. }
    destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as ([] & Ws3 & E3 & E4).
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws4 & E5 & E6).
    unfold arm_STORED. change (iv_flush_exits ivar_slow && (NF =? Z_TREES)) with false.
    apply (RXP_peel BYTEBITS _ dI dO Ws W V' tt Ws1); [apply MonoA_BYTEBITS | wc6 | exact M | exact EBs |].
    intros W1 M1. apply (RXP_peel (NEEDBITS 32) _ dI dO Ws1 W1 V' tt Ws2); [apply MonoA_NEEDBITS | wc6 | exact M1 | exact ENB |].
    intros W2 M2. pose proof M2 as M2'. more_open M2'.
    apply (RXP_peel HOLD _ dI dO Ws2 W2 V' (ir_hold (w_r Ws2)) Ws2); [apply MonoA_HOLD | wc6 | exact M2 | reflexivity |].
    intros W3 M3. cbv beta. rewrite C.
    apply (RXP_peel _ _ dI dO Ws2 W3 V' tt Ws3); [apply MonoA_us | wc6 | exact M3 | exact E3 |].
    intros W4 M4. apply (RXP_peel INITBITS _ dI dO Ws3 W4 V' tt Ws4); [apply MonoA_INITBITS | wc6 | exact M4 | exact E5 |].
    intros W5 M5. exact (RXP_last COPY_ (fun _ => True) arm_COPY_ dI dO Ws4 W5 V' RXT_COPY_ M5 I E6).
Qed.

End RtBudS.
