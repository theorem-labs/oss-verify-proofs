(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bLoopW — the fast path's slow counterpart keeps every offset at most W (pc-inflate,           ;       
      I3b link 3). NEW.

    [LocW W fl u]: at a slow state [u], a MATCH offset is at most [W], and a trip that runs on from anywhere but LIT
    to LEN or MATCH ends with an offset at most [W]. [PathW W fl n v]: the first [n] states of the slow path from
    [v] (the end excluded) have [LocW].
    - [PathW_S1]: one fast trip's slow path (ZL2/I3bS1P's [SP]: its inner states are at LIT or MATCH) has [PathW],
      when the fast trip's distance is at most [W]: the start by ZL2/UB.ZL2.I3bS1W.S1W, a MATCH inside by the same offset
      carried through MATCH (R2W/UB.R2W.ZWinD.match_trip_offset), a LIT inside trivially;
    - [loop_simW]: R2/UB.R2.Z5Fast.loop_sim with the path's length and [PathW], under [LoopDist] (every fast trip of the
      loop uses a distance at most [W]);
    - [fast_relW]: R2/UB.R2.Z5Fast2.fast_rel likewise, under [FastZW] ([LoopDist] at every fuel from inflate_fast's own
      start). Section Entry is Z5Fast2's text, with loop_simW in fast_rel's place. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Pre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Main.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Fast2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bS1P.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bS1W.
Local Open Scope Z_scope.

(** ** The local facts and the paths that have them *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition LocW (W fl : Z) (u : iw) : Prop :=
  (is_mode (w_s u) = MATCH -> is_offset (w_s u) <= W)
  /\ (is_mode (w_s u) <> LIT -> forall u', dispatch ivar_slow fl u = ARun tt u' ->
        (is_mode (w_s u') = LEN \/ is_mode (w_s u') = MATCH) -> is_offset (w_s u') <= W).

Definition PathW (W fl : Z) (n : nat) (v : iw) : Prop :=
  forall j u, (j < n)%nat -> StepsN ivar_slow fl j v u -> LocW W fl u.

Lemma StepsN_S_first : forall fl n v u, StepsN ivar_slow fl (S n) v u ->
  exists a, dispatch ivar_slow fl v = ARun tt a /\ StepsN ivar_slow fl n a u.
Proof. intros fl n v u H. inversion H; subst. eexists. split; eassumption. Qed.

Lemma StepsN_last : forall fl n v u, StepsN ivar_slow fl (S n) v u ->
  exists p, StepsN ivar_slow fl n v p /\ dispatch ivar_slow fl p = ARun tt u.
Proof.
  intros fl n. induction n as [|n IH]; intros v u H.
  - destruct (StepsN_S_first _ _ _ _ H) as (a & E & S0). rewrite (StepsN_0_inv _ _ _ S0).
    exists v. split; [apply SN0 | exact E].
  - destruct (StepsN_S_first _ _ _ _ H) as (a & E & S1). destruct (IH a u S1) as (p & Sp & Ep).
    exists p. split; [exact (SNS _ _ _ _ _ _ E Sp) | exact Ep].
Qed.

Lemma StepsN_app : forall fl n m v v' v'', StepsN ivar_slow fl n v v' -> StepsN ivar_slow fl m v' v'' ->
  StepsN ivar_slow fl (n + m) v v''.
Proof.
  intros fl n m v v' v'' H. induction H as [w | n w u v1 E _ IH]; intros H2; [exact H2|].
  exact (SNS _ _ _ _ _ _ E (IH H2)).
Qed.

Lemma StepsN_split : forall fl n k v v' u, StepsN ivar_slow fl n v v' -> StepsN ivar_slow fl (n + k) v u ->
  StepsN ivar_slow fl k v' u.
Proof.
  intros fl n k v v' u H. induction H as [w | n w a v1 E _ IH]; intros H2; [exact H2|].
  apply IH. exact (StepsN_S_inv _ _ _ _ _ E H2).
Qed.

Lemma PathW_app : forall W fl n m v v', StepsN ivar_slow fl n v v' -> PathW W fl n v -> PathW W fl m v' ->
  PathW W fl (n + m) v.
Proof.
  intros W fl n m v v' Sn Pn Pm j u Hj Sj. destruct (Nat.lt_ge_cases j n) as [Lt|Ge]; [exact (Pn j u Lt Sj)|].
  replace j with (n + (j - n))%nat in Sj by lia.
  exact (Pm (j - n)%nat u ltac:(lia) (StepsN_split _ _ _ _ _ _ Sn Sj)).
Qed.

(** A LIT trip that runs ends at LEN. *)
Lemma lit_run_mode : forall fl w u, is_mode (w_s w) = LIT -> dispatch ivar_slow fl w = ARun tt u ->
  is_mode (w_s u) = LEN.
Proof.
  intros fl w u M E. rewrite (dispatch_LIT fl w M) in E. unfold arm_LIT in E. cbv [abind gr gs] in E.
  destruct (ir_left (w_r w) =? 0); [discriminate E|].
  unfold uc, ur, set_mode, us in E. cbv beta iota in E. injection E as <-. reflexivity.
Qed.

(** ** One fast trip's slow path *)

Lemma PathW_S1 : forall W fl x s f v n v',
  TabOK s (is_lencode s) (is_lenbits s) true -> TabOK s (is_distcode s) (is_distbits s) false ->
  XOK x s -> is_sane s <> 0 -> FR x s f v ->
  f_in f < x_last x -> f_out f < x_end x ->
  (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) ->
  (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
  f_dist (fres1 (fast_trip x s f)) <= W ->
  StepsN ivar_slow fl n v v' -> InterLM fl n v -> PathW W fl n v.
Proof.
  intros W fl x s f v n v' Tl Td Hx Hsane Hfr Hin Hout Hby Hpb Ht Sn IL.
  pose proof (S1W fl x s f v Tl Td Hx Hsane Hfr Hin Hout Hby Hpb) as Q.
  (* a MATCH inside the path holds the fast trip's distance *)
  assert (MO : forall k w, (0 < S k < n)%nat -> StepsN ivar_slow fl (S k) v w -> is_mode (w_s w) = MATCH ->
                 is_offset (w_s w) <= W).
  { induction k as [|k IH]; intros w Hk Sw Mw.
    - destruct (StepsN_S_first _ _ _ _ Sw) as (a & E & S0). pose proof (StepsN_0_inv _ _ _ S0) as Ew.
      rewrite Ew in Mw |- *. rewrite (Q a E (or_intror Mw)). exact Ht.
    - destruct (StepsN_last _ _ _ _ Sw) as (p & Sp & Ep).
      destruct (IL (S k) p ltac:(lia) Sp) as [Lp|Mp].
      + rewrite (lit_run_mode fl p w Lp Ep) in Mw. discriminate Mw.
      + destruct (UB.R2W.ZWinD.match_trip_offset fl p w Mp (or_introl Ep)) as (O & _). rewrite O.
        exact (IH p ltac:(lia) Sp Mp). }
  intros j u Hj Sj. destruct j as [|j].
  - rewrite (StepsN_0_inv _ _ _ Sj). destruct Hfr as [HL _]. split.
    + intros X. rewrite HL in X. discriminate X.
    + intros _ u' Eu Hu'. rewrite (Q u' Eu Hu'). exact Ht.
  - destruct (IL (S j) u ltac:(lia) Sj) as [L|M].
    + split; [intros X; rewrite L in X; discriminate X | intros X; exfalso; exact (X L)].
    + split; [intros _; exact (MO j u ltac:(lia) Sj M)|].
      intros _ u' Eu _. destruct (UB.R2W.ZWinD.match_trip_offset fl u u' M (or_introl Eu)) as (O & _). rewrite O.
      exact (MO j u ltac:(lia) Sj M).
Qed.

(** ** The fast loop *)

(** Every fast trip of the loop (from [f], [n] more after the first) uses a distance at most [W]. *)
Fixpoint LoopDist (W : Z) (x : ffx) (s : inflate_state) (n : nat) (f : ffs) : Prop :=
  f_dist (fres1 (fast_trip x s f)) <= W
  /\ match n with
     | O => True
     | S n' => match fbody x s f with inl f' => LoopDist W x s n' f' | inr _ => True end
     end.

Section Loop.
  Variable W : Z.
  Variable fl : Z.
  Variables (x : ffx) (s : inflate_state).
  Hypothesis HTl : TabOK s (is_lencode s) (is_lenbits s) true.
  Hypothesis HTd : TabOK s (is_distcode s) (is_distbits s) false.
  Hypothesis HX : XOK x s.
  Hypothesis Hsane : is_sane s <> 0.
  Hypothesis Hby : forall i, 0 <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256.

  Definition FENDW (v v' : iw) (r : ffs * option (Z * option Z)) : Prop :=
    (exists m, (0 < m)%nat /\ StepsN ivar_slow fl m v v' /\ PathW W fl m v) /\ SAME v v' /\ ir_bits (w_r v') < 8
    /\ match r with
       | (f', None) => FR x s f' v'
       | (f', Some (mode, msg)) => is_mode (w_s v') = mode /\ FRc x s f' v'
                                   /\ match msg with Some m => ic_msg (w_c v') = m | None => True end
       end.

  Lemma loop_simW : forall n f v, FR x s f v -> f_in f < x_last x -> f_out f < x_end x ->
    (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
    LoopDist W x s n f ->
    exists v', FENDW v v' (fres x s (S n) f).
  Proof.
    induction n as [|n IH]; intros f v Hfr Hi Ho Hb LD.
    - unfold fres. cbn [iterK_nat]. unfold fbody.
      assert (Hby1 : forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256)
        by (intros i Hi'; apply Hby; pose proof (fr_next0 _ _ _ _ (proj2 Hfr)); lia).
      pose proof (S1P fl x s f v HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb) as H1.
      pose proof (PathW_S1 W fl x s f v) as PW.
      destruct LD as (Ht & _).
      destruct (fast_trip x s f) as [f' | f' mode msg] eqn:Ef.
      + destruct H1 as (v' & (m & Hm & Sm & IL) & R' & Sm' & B').
        pose proof (PW m v' HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb Ht Sm IL) as P.
        exists v'. destruct ((f_in f' <? x_last x) && (f_out f' <? x_end x)); cbn;
          (split; [exists m; split; [exact Hm|]; split; [exact Sm | exact P]|];
           split; [exact Sm'|]; split; [exact B' | exact R']).
      + destruct H1 as (v' & (m & Hm & Sm & IL) & M' & R' & Sm' & Mg & B').
        pose proof (PW m v' HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb Ht Sm IL) as P.
        exists v'. split; [exists m; split; [exact Hm|]; split; [exact Sm | exact P]|].
        split; [exact Sm'|]. split; [exact B'|]. split; [exact M'|].
        split; [exact R'|]. destruct msg; [exact Mg | exact I].
    - unfold fres. cbn [iterK_nat].
      assert (Hby1 : forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256)
        by (intros i Hi'; apply Hby; pose proof (fr_next0 _ _ _ _ (proj2 Hfr)); lia).
      pose proof (S1P fl x s f v HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb) as H1.
      pose proof (PathW_S1 W fl x s f v) as PW.
      destruct LD as (Ht & LDn). cbv beta iota in LDn.
      destruct (fbody x s f) as [f1 | b] eqn:Eb; unfold fbody in Eb;
        destruct (fast_trip x s f) as [f' | f' mode msg] eqn:Ef.
      + destruct H1 as (v' & (m & Hm & Sm & IL) & R' & Sm' & B').
        pose proof (PW m v' HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb Ht Sm IL) as P.
        destruct (Z.ltb_spec (f_in f') (x_last x)) as [Li | Li]; [| cbn [andb] in Eb; discriminate Eb].
        destruct (Z.ltb_spec (f_out f') (x_end x)) as [Lo | Lo]; [| cbn [andb] in Eb; discriminate Eb].
        cbn [andb] in Eb. injection Eb as <-.
        destruct (IH f' v' R' Li Lo (or_introl B') LDn) as (v'' & (m2 & Hm2 & Sm2 & P2) & Sm'' & B'' & R'').
        exists v''. split.
        { exists (m + m2)%nat. split; [lia|]. split; [exact (StepsN_app _ _ _ _ _ _ Sm Sm2)|].
          exact (PathW_app _ _ _ _ _ _ Sm P P2). }
        split; [exact (SAME_trans _ _ _ Sm' Sm'')|].
        split; [exact B''|]. unfold fres in R''. exact R''.
      + discriminate Eb.
      + destruct H1 as (v' & (m & Hm & Sm & IL) & R' & Sm' & B').
        pose proof (PW m v' HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb Ht Sm IL) as P.
        assert (Eb' : b = (f', None)).
        { destruct ((f_in f' <? x_last x) && (f_out f' <? x_end x)); [discriminate Eb|]. injection Eb as <-.
          reflexivity. }
        subst b. exists v'. split; [exists m; split; [exact Hm|]; split; [exact Sm | exact P]|].
        split; [exact Sm'|]. split; [exact B' | exact R'].
      + destruct H1 as (v' & (m & Hm & Sm & IL) & M' & R' & Sm' & Mg & B').
        pose proof (PW m v' HTl HTd HX Hsane Hfr Hi Ho Hby1 Hb Ht Sm IL) as P.
        injection Eb as <-.
        exists v'. split; [exists m; split; [exact Hm|]; split; [exact Sm | exact P]|].
        split; [exact Sm'|]. split; [exact B'|]. split; [exact M'|].
        split; [exact R'|]. destruct msg; [exact Mg | exact I].
  Qed.
End Loop.

(** ** inflate_fast's own start (R2/Z5Fast2's Section Entry, with loop_simW) *)

Definition FastZW (W : Z) (w : iw) : Prop :=
  forall n, LoopDist W (fx_of (RESTORE w)) (w_s (RESTORE w)) n (f0_of (RESTORE w)).

Section EntryW.
  Variable W : Z.
  Variable w : iw.
  Hypothesis HL : is_mode (w_s w) = LEN.
  Hypothesis Hh : 6 <= ir_have (w_r w).
  Hypothesis Hl : 258 <= ir_left (w_r w).
  Hypothesis Hn : 0 <= ir_next (w_r w).
  Hypothesis Hp : 0 <= ir_put (w_r w).
  Hypothesis HNI : ir_next (w_r w) + ir_have (w_r w) < rt_bud.
  Hypothesis HNO : ir_put (w_r w) + ir_left (w_r w) < 2 ^ 64.
  Hypothesis Hwr : ir_left (w_r w) <= ir_out (w_r w).
  Hypothesis Hwr2 : ir_out (w_r w) - ir_left (w_r w) <= ir_put (w_r w).
  Hypothesis Hcl : 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w).
  Hypothesis Hb64 : 0 <= ir_bits (w_r w) < 64.
  Hypothesis Hwn : 0 <= is_wnext (w_s w) <= 32768.
  Variable fl : Z.
  Hypothesis HTl : TabOK (w_s w) (is_lencode (w_s w)) (is_lenbits (w_s w)) true.
  Hypothesis HTd : TabOK (w_s w) (is_distcode (w_s w)) (is_distbits (w_s w)) false.
  Hypothesis Hsane : is_sane (w_s w) <> 0.
  Hypothesis Hby : forall i, 0 <= i < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) i < 256.
  Hypothesis Hbb : ir_bits (w_r w) < 8 \/ ir_bits (w_r w) < s1_lcons (w_s w) (ir_hold (w_r w)).
  Hypothesis HFZ : FastZW W w.

  Theorem fast_relW : exists m v', (0 < m)%nat /\ StepsN ivar_slow fl m w v' /\ PathW W fl m w
    /\ derase (LOAD (inflate_fast (RESTORE w))) = derase v'
    /\ is_mode (w_s (LOAD (inflate_fast (RESTORE w)))) = is_mode (w_s v').
  Proof.
    destruct (fx_fields w Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64) as (E1 & E2 & E3 & E4).
    rewrite inflate_fast_gb.
    set (x := fx_of (RESTORE w)) in *. set (s := w_s (RESTORE w)) in *. set (f0 := f0_of (RESTORE w)).
    assert (HTl' : TabOK s (is_lencode s) (is_lenbits s) true) by exact (TabOK_codes (w_s w) s _ _ _ eq_refl HTl).
    assert (HTd' : TabOK s (is_distcode s) (is_distbits s) false) by exact (TabOK_codes (w_s w) s _ _ _ eq_refl HTd).
    assert (Hby' : forall i, 0 <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256).
    { intros i Hi. rewrite E4. apply Hby. rewrite E1 in Hi. lia. }
    pose proof (fast_xok w Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64 Hwn) as HX. fold x s in HX.
    pose proof (fast_entry w HL Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64) as HF0. fold x s f0 in HF0.
    destruct (fast_guard w Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64) as (G1 & G2). fold x f0 in G1, G2.
    remember (Z.to_nat (8 * ic_avail_in (w_c (RESTORE w)) + ic_avail_out (w_c (RESTORE w)) + 80)) as N eqn:EN.
    destruct N as [|n].
    { exfalso. unfold RESTORE in EN. cbn [w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_avail_in
        ic_avail_out] in EN. lia. }
    destruct (loop_simW W fl x s HTl' HTd' HX Hsane Hby' n f0 w HF0 G1 G2 Hbb (HFZ n)) as (v' & FE).
    destruct (fres x s (S n) f0) as [f' mm] eqn:Ef.
    destruct FE as ((m & Hm & Sm & Pm) & Sm' & B' & R').
    exists m, v'. split; [exact Hm|]. split; [exact Sm|]. split; [exact Pm|].
    destruct mm as [[mode msg]|].
    - destruct R' as (M' & R'' & _). exact (gb_rel w f' (Some (mode, msg)) v' R'' Sm' B' HX M' Hby').
    - destruct R' as (M' & R''). apply (gb_rel w f' None v' R'' Sm' B' HX); [| exact Hby'].
      rewrite M'. symmetry. exact HL.
  Qed.
End EntryW.

End RtBudS.
