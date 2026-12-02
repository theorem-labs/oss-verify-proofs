(** * UB.spec.zmodel.InflateUArms -- P3 of every size (pc-inflate,           ): each never-wrap arm agrees with the
    model's arm on every state whose counts are below 2^32.

    The relation [rq P P' Q m1 m2]: from a state with P, if the MODEL's result satisfies Q, the two results are equal
    and (when the model runs on) the next state has P'. Q only serves the fast path, which reads the model's own
    exit counts (InflateUFast.fast_agree); it is threaded through binds by the continuation.
    [PR]: the counts of the call are in range (have, left, out, the buffer lengths below 2^32; next + have and
    put + left the buffer lengths; length nonnegative). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel Require InflateFastU InflateArmsU InflateUFast.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Warnings "-variable-collision".

(* kitfix4 alias stage: Module AU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
(* kitfix4 alias stage: Module FU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateFastU expanded *)

Definition PR (w : iw) : Prop :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = arr_len (ic_input c) /\ arr_len (ic_input c) < 2 ^ 32
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r <= arr_len (ic_outbuf c) /\ arr_len (ic_outbuf c) < 2 ^ 32
  /\ ir_left r <= ir_out r < 2 ^ 32 /\ 0 <= is_length s.
(** PR with out only in range: CHECK stores the call's output count in out before it restores out := left *)
Definition PRc (w : iw) : Prop :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = arr_len (ic_input c) /\ arr_len (ic_input c) < 2 ^ 32
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r <= arr_len (ic_outbuf c) /\ arr_len (ic_outbuf c) < 2 ^ 32
  /\ 0 <= ir_out r < 2 ^ 32 /\ 0 <= is_length s.
(** what a read of the registers / the state keeps of PR *)
Definition PRr (r : iregs) : Prop :=
  0 <= ir_next r /\ 0 <= ir_have r < 2 ^ 32 /\ 0 <= ir_left r /\ ir_left r <= ir_out r < 2 ^ 32.
Definition PRs (s : inflate_state) : Prop := 0 <= is_length s.
(** what the fast path reads of the model's own result (the call invariant LRNGq gives it at every result) *)
Definition CP (w : iw) : Prop :=
  let c := w_c w in let r := w_r w in
  ic_next_in c + ic_avail_in c = arr_len (ic_input c) /\ ic_next_out c + ic_avail_out c = arr_len (ic_outbuf c)
  /\ 0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = arr_len (ic_input c) /\ arr_len (ic_input c) < 2 ^ 32
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r <= arr_len (ic_outbuf c) /\ arr_len (ic_outbuf c) < 2 ^ 32
  /\ ir_left r <= ir_out r < 2 ^ 32.
Definition Qcp (r : ares unit) : Prop := match r with ARun _ w => CP w | ALeave w => CP w | ARet _ w => CP w end.

Definition rkq {A} (P' : A -> iw -> Prop) (r : ares A) : Prop :=
  match r with ARun a w => P' a w | _ => True end.
Definition rq {A} (P : iw -> Prop) (P' : A -> iw -> Prop) (Q : ares A -> Prop) (m1 m2 : AM A) : Prop :=
  forall w, P w -> Q (m2 w) -> m1 w = m2 w /\ rkq P' (m2 w).

Definition kont {A B} (k : A -> AM B) (r : ares A) : ares B :=
  match r with ARun a w' => k a w' | ALeave w' => ALeave w' | ARet rc w' => ARet rc w' end.

Section Rules.
  Lemma rq_bind : forall {A B} (P : iw -> Prop) (R : A -> iw -> Prop) (P' : B -> iw -> Prop) (Q : ares B -> Prop)
      (m1 m2 : AM A) (k1 k2 : A -> AM B),
    rq P R (fun r => Q (kont k2 r)) m1 m2 -> (forall a, rq (R a) P' Q (k1 a) (k2 a)) ->
    rq P P' Q (abind m1 k1) (abind m2 k2).
  Proof.
    intros A B P R P' Q m1 m2 k1 k2 Hm Hk w HP HQ. unfold abind in *.
    destruct (Hm w HP HQ) as [E K]. rewrite E. unfold kont in HQ.
    destruct (m2 w) as [a w'|w'|rc w']; cbn [rkq] in K |- *; [exact (Hk a w' K HQ) | split; [reflexivity | exact I]
                                                              | split; [reflexivity | exact I]].
  Qed.

  (** bind with a state predicate in the middle that does not depend on the value *)
  Lemma rq_seq : forall {A B} (P P0 : iw -> Prop) (P' : B -> iw -> Prop) (Q : ares B -> Prop)
      (m1 m2 : AM A) (k1 k2 : A -> AM B),
    rq P (fun _ => P0) (fun r => Q (kont k2 r)) m1 m2 -> (forall a, rq P0 P' Q (k1 a) (k2 a)) ->
    rq P P' Q (abind m1 k1) (abind m2 k2).
  Proof. intros A B P P0 P' Q m1 m2 k1 k2 Hm Hk. exact (rq_bind P (fun _ => P0) P' Q m1 m2 k1 k2 Hm Hk). Qed.

  Lemma rq_pre : forall {A} (P P0 : iw -> Prop) (P' : A -> iw -> Prop) Q m1 m2,
    rq P0 P' Q m1 m2 -> (forall w, P w -> P0 w) -> rq P P' Q m1 m2.
  Proof. intros A P P0 P' Q m1 m2 H Hi w HP HQ. exact (H w (Hi w HP) HQ). Qed.

  Lemma rq_post : forall {A} (P : iw -> Prop) (P0 P' : A -> iw -> Prop) Q m1 m2,
    rq P P0 Q m1 m2 -> (forall a w, P0 a w -> P' a w) -> rq P P' Q m1 m2.
  Proof.
    intros A P P0 P' Q m1 m2 H Hi w HP HQ. destruct (H w HP HQ) as [E K]. split; [exact E|].
    destruct (m2 w); cbn [rkq] in *; [apply Hi; exact K | exact I | exact I].
  Qed.

  Lemma rq_ret : forall {A} P (P' : A -> iw -> Prop) Q (a : A), (forall w, P w -> P' a w) -> rq P P' Q (aret a) (aret a).
  Proof. intros A P P' Q a H w HP _. split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_leave : forall {A} P (P' : A -> iw -> Prop) Q, rq P P' Q aleave aleave.
  Proof. intros A P P' Q w _ _. split; [reflexivity | exact I]. Qed.
  Lemma rq_return : forall {A} P (P' : A -> iw -> Prop) Q rc, rq P P' Q (areturn rc) (areturn rc).
  Proof. intros A P P' Q rc w _ _. split; [reflexivity | exact I]. Qed.
  Lemma rq_gs : forall {A} P (P' : A -> iw -> Prop) Q (f : inflate_state -> A),
    (forall w, P w -> P' (f (w_s w)) w) -> rq P P' Q (gs f) (gs f).
  Proof. intros A P P' Q f H w HP _. split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_gr : forall {A} P (P' : A -> iw -> Prop) Q (f : iregs -> A),
    (forall w, P w -> P' (f (w_r w)) w) -> rq P P' Q (gr f) (gr f).
  Proof. intros A P P' Q f H w HP _. split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_gc : forall {A} P (P' : A -> iw -> Prop) Q (f : icall -> A),
    (forall w, P w -> P' (f (w_c w)) w) -> rq P P' Q (gc f) (gc f).
  Proof. intros A P P' Q f H w HP _. split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_us : forall P (P' : unit -> iw -> Prop) Q f g, (forall w, P w -> f (w_s w) = g (w_s w)) ->
    (forall w, P w -> P' tt (wset_s w (g (w_s w)))) -> rq P P' Q (us f) (us g).
  Proof. intros P P' Q f g E H w HP _. unfold us. rewrite (E w HP). split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_uc : forall P (P' : unit -> iw -> Prop) Q f g, (forall w, P w -> f (w_c w) = g (w_c w)) ->
    (forall w, P w -> P' tt (wset_c w (g (w_c w)))) -> rq P P' Q (uc f) (uc g).
  Proof. intros P P' Q f g E H w HP _. unfold uc. rewrite (E w HP). split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_ur : forall P (P' : unit -> iw -> Prop) Q f g, (forall w, P w -> f (w_r w) = g (w_r w)) ->
    (forall w, P w -> P' tt (wset_r w (g (w_r w)))) -> rq P P' Q (ur f) (ur g).
  Proof. intros P P' Q f g E H w HP _. unfold ur. rewrite (E w HP). split; [reflexivity | exact (H w HP)]. Qed.
  Lemma rq_amodify : forall P (P' : unit -> iw -> Prop) Q f g, (forall w, P w -> Q (ARun tt (g w)) -> f w = g w) ->
    (forall w, P w -> Q (ARun tt (g w)) -> P' tt (g w)) -> rq P P' Q (amodify f) (amodify g).
  Proof. intros P P' Q f g E H w HP HQ. unfold amodify in *. rewrite (E w HP HQ). split; [reflexivity | exact (H w HP HQ)]. Qed.
  Lemma rq_raw : forall {A} P (P' : A -> iw -> Prop) Q (m1 m2 : AM A),
    (forall w, P w -> m1 w = m2 w) -> (forall w, P w -> rkq P' (m2 w)) -> rq P P' Q m1 m2.
  Proof. intros A P P' Q m1 m2 E H w HP _. split; [exact (E w HP) | exact (H w HP)]. Qed.
  Lemma rq_ifd : forall {A} P (P' : A -> iw -> Prop) Q (b : bool) m1 m2 m1' m2',
    (b = true -> rq P P' Q m1 m2) -> (b = false -> rq P P' Q m1' m2') ->
    rq P P' Q (if b then m1 else m1') (if b then m2 else m2').
  Proof. intros A P P' Q [|] m1 m2 m1' m2' H1 H2; [apply H1 | apply H2]; reflexivity. Qed.
  (** the reads that the arms keep a name for *)
  Lemma rq_gr_id : forall {B} P (P' : B -> iw -> Prop) Q (k1 k2 : iregs -> AM B),
    (forall w, P w -> PRr (w_r w)) ->
    (forall r, PRr r -> rq (fun w => P w /\ w_r w = r) P' Q (k1 r) (k2 r)) ->
    rq P P' Q (abind (gr (fun r => r)) k1) (abind (gr (fun r => r)) k2).
  Proof.
    intros B P P' Q k1 k2 Hr H w HP HQ. unfold abind, gr in *. exact (H (w_r w) (Hr w HP) w (conj HP eq_refl) HQ).
  Qed.
  Lemma rq_gs_id : forall {B} P (P' : B -> iw -> Prop) Q (k1 k2 : inflate_state -> AM B),
    (forall w, P w -> PRs (w_s w)) ->
    (forall s, PRs s -> rq P P' Q (k1 s) (k2 s)) ->
    rq P P' Q (abind (gs (fun s => s)) k1) (abind (gs (fun s => s)) k2).
  Proof. intros B P P' Q k1 k2 Hs H w HP HQ. unfold abind, gs in *. exact (H (w_s w) (Hs w HP) w HP HQ). Qed.
  (** the monad laws, so that the first action of every bind is a primitive *)
  Lemma rq_bind_ret : forall {A B} P (P' : B -> iw -> Prop) Q (a : A) (k1 k2 : A -> AM B),
    rq P P' Q (k1 a) (k2 a) -> rq P P' Q (abind (aret a) k1) (abind (aret a) k2).
  Proof. intros A B P P' Q a k1 k2 H. exact H. Qed.
  Lemma abind_assoc_w : forall {A B C} (m : AM A) (k : A -> AM B) (k' : B -> AM C) w,
    abind (abind m k) k' w = abind m (fun x => abind (k x) k') w.
  Proof. intros A B C m k k' w. unfold abind. destruct (m w); reflexivity. Qed.
  Lemma rq_bind_assoc : forall {A B C} P (P' : C -> iw -> Prop) Q (m1 m2 : AM A) (k1 k2 : A -> AM B)
      (k1' k2' : B -> AM C),
    rq P P' Q (abind m1 (fun x => abind (k1 x) k1')) (abind m2 (fun x => abind (k2 x) k2')) ->
    rq P P' Q (abind (abind m1 k1) k1') (abind (abind m2 k2) k2').
  Proof.
    intros A B C P P' Q m1 m2 k1 k2 k1' k2' H w HP HQ. rewrite !abind_assoc_w in *. exact (H w HP HQ).
  Qed.
  Lemma rq_bind_if : forall {A B} P (P' : B -> iw -> Prop) Q (b : bool) (m1 m1' m2 m2' : AM A) (k1 k2 : A -> AM B),
    rq P P' Q (if b then abind m1 k1 else abind m1' k1) (if b then abind m2 k2 else abind m2' k2) ->
    rq P P' Q (abind (if b then m1 else m1') k1) (abind (if b then m2 else m2') k2).
  Proof. intros A B P P' Q [|] m1 m1' m2 m2' k1 k2 H; exact H. Qed.

  Lemma rq_bind_pair : forall {X Y A B} P (P' : B -> iw -> Prop) Q (e : X * Y) (m1 m2 : X -> Y -> AM A)
      (k1 k2 : A -> AM B),
    rq P P' Q (match e with (a, b) => abind (m1 a b) k1 end) (match e with (a, b) => abind (m2 a b) k2 end) ->
    rq P P' Q (abind (match e with (a, b) => m1 a b end) k1) (abind (match e with (a, b) => m2 a b end) k2).
  Proof. intros X Y A B P P' Q [a b] m1 m2 k1 k2 H. exact H. Qed.

  Lemma rq_aget : forall {B} P (P' : B -> iw -> Prop) Q (k1 k2 : iw -> AM B),
    (forall w0, rq (fun w => P w /\ w = w0) P' Q (k1 w0) (k2 w0)) ->
    rq P P' Q (abind aget k1) (abind aget k2).
  Proof. intros B P P' Q k1 k2 H w HP HQ. unfold abind, aget in *. exact (H w w (conj HP eq_refl) HQ). Qed.
End Rules.

(** ** PULLBYTE, NEEDBITS, DECODE *)
Ltac pr_open := let w := fresh "w" in let HP := fresh "HP" in
  intros w HP; repeat match type of HP with _ /\ _ => let H := fresh "HP" in destruct HP as [HP H] end.

Lemma rq_PULLBYTE : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.PULLBYTE PULLBYTE.
Proof.
  intros Q. apply rq_raw.
  - intros [s c r] HP. unfold PR in HP. cbn [w_s w_c w_r] in HP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.PULLBYTE, PULLBYTE. cbn [w_r w_c].
    destruct (Z.eqb_spec (ir_have r) 0); [reflexivity|]. rewrite (wrap32_id (ir_have r - 1)) by lia. reflexivity.
  - intros [s c r] HP. unfold PR in HP. cbn [w_s w_c w_r] in HP. unfold PULLBYTE. cbn [w_r w_c].
    destruct (Z.eqb_spec (ir_have r) 0); cbn [rkq]; [exact I|].
    unfold PR. cbn [w_s w_c w_r wset_r ir_have ir_next ir_left ir_put ir_out]. rewrite (wrap32_id (ir_have r - 1)) by lia. lia.
Qed.

Lemma rq_NEEDBITS_k : forall k n Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.NEEDBITS_k k n) (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n Q; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.NEEDBITS_k NEEDBITS_k].
  - apply rq_ret. intros; assumption.
  - apply (rq_seq _ PR); [apply rq_gr; intros w HP; exact HP|]. intros b.
    apply rq_ifd; intros _; [| apply rq_ret; intros; assumption].
    apply (rq_seq _ PR); [apply rq_PULLBYTE | intros _; apply IH].
Qed.

Lemma rq_NEEDBITS : forall n Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.NEEDBITS n) (NEEDBITS n).
Proof. intros n Q. apply rq_NEEDBITS_k. Qed.

Lemma rq_DECODE_k : forall k p idx need Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE_k k p idx need) (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need Q; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE_k DECODE_k]; unfold HOLD.
  - apply (rq_seq _ PR); [apply rq_gr; intros w HP; exact HP|]. intros hd. apply rq_gs. intros w HP; exact HP.
  - apply (rq_seq _ PR); [apply rq_gr; intros w HP; exact HP|]. intros hd.
    apply (rq_seq _ PR); [apply rq_gr; intros w HP; exact HP|]. intros b.
    apply (rq_seq _ PR); [apply rq_gs; intros w HP; exact HP|]. intros here.
    apply rq_ifd; intros _; [apply rq_ret; intros; assumption|].
    apply (rq_seq _ PR); [apply rq_PULLBYTE | intros _; apply IH].
Qed.

Lemma rq_DECODE1 : forall p nb Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1 p nb) (DECODE1 p nb).
Proof. intros. apply rq_DECODE_k. Qed.
Lemma rq_DECODE2 : forall p l Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE2 p l) (DECODE2 p l).
Proof. intros. apply rq_DECODE_k. Qed.

Lemma rq_aget_leaf : forall P Q, rq P (fun _ => P) Q aget aget.
Proof. intros P Q w HP _. split; [reflexivity | exact HP]. Qed.

(** MATCH's copy loop: it writes copy bytes and moves put by copy *)
Lemma match_copy_step : forall win ob put from copy, 1 <= copy < 2 ^ 32 ->
  match_copy win (ob, put, from, copy)
  = let ob' := arr_set ob put (match from with FWin i => arr_get win i | FOut i => arr_get ob i end) in
    if negb (copy - 1 =? 0) then match_copy win (ob', put + 1, from_succ from, copy - 1)
    else (ob', put + 1, from_succ from, copy - 1).
Proof.
  intros win ob put from copy H. unfold match_copy at 1. rewrite loopZ_step by (cbn [snd]; lia).
  cbv beta iota zeta. rewrite (wrap32_id (copy - 1)) by lia. reflexivity.
Qed.

Lemma match_copy_spec : forall n win ob put from copy, copy = Z.of_nat n -> copy < 2 ^ 32 ->
  arr_len (fst (fst (fst (match_copy win (ob, put, from, copy))))) = arr_len ob
  /\ snd (fst (fst (match_copy win (ob, put, from, copy)))) = put + copy.
Proof.
  induction n as [|n IH]; intros win ob put from copy Hc Hb.
  - subst copy. unfold match_copy. rewrite loopZ_le0 by (cbn; lia). cbn. split; [reflexivity | lia].
  - rewrite match_copy_step by lia. cbv zeta.
    destruct (Z.eqb_spec (copy - 1) 0) as [E|E]; cbn [negb].
    + cbn [fst snd]. rewrite arr_len_set. split; [reflexivity | lia].
    + destruct (IH win (arr_set ob put match from with FWin i => arr_get win i | FOut i => arr_get ob i end)
                  (put + 1) (from_succ from) (copy - 1) ltac:(lia) ltac:(lia)) as [A B].
      rewrite arr_len_set in A. split; [exact A | etransitivity; [exact B | lia]].
Qed.

(** ** the gzip name / comment scan: the U copy counts without wrap32, which agrees below 2^32 *)
Lemma loopZ_inv2 : forall {A} (I J : A -> Prop) n (step : A -> bool * A) a,
  (forall a, I a -> match step a with (c, a') => if c then I a' else J a' end) -> (forall a, I a -> J a) ->
  I a -> J (loopZ n step a).
Proof.
  intros A I J n step a Hs Hij Ha. unfold loopZ. rewrite iterZ_nat. generalize (Z.to_nat n) as k. revert a Ha.
  intros a Ha k. revert a Ha. induction k as [|k IH]; intros a Ha; cbn [iterK_nat]; [exact (Hij a Ha)|].
  pose proof (Hs a Ha) as S. destruct (step a) as [[|] a'].
  - specialize (IH a' S). destruct (iterK_nat k _ a'); exact IH.
  - exact S.
Qed.

Lemma loopZ_ext_inv : forall {A} (I : A -> Prop) n (f g : A -> bool * A) a,
  (forall a, I a -> f a = g a) -> (forall a, I a -> fst (g a) = true -> I (snd (g a))) -> I a ->
  loopZ n f a = loopZ n g a.
Proof.
  intros A I n f g a Hfg Hi Ha. unfold loopZ.
  apply (InflateUFast.iterZ_ext_inv I); [| | exact Ha].
  - intros b Hb. rewrite (Hfg b Hb). reflexivity.
  - intros b b' Hb E. specialize (Hi b Hb). destruct (g b) as [[|] b'']; cbn [fst snd] in Hi; [| discriminate E].
    injection E as <-. apply Hi. reflexivity.
Qed.

Lemma scan_zero_agree : forall input next have, have < 2 ^ 32 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.scan_zero input next have = scan_zero input next have.
Proof.
  intros input next have Hh. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.scan_zero, scan_zero.
  destruct (Z_le_gt_dec have 0) as [H0|H0]; [rewrite !loopZ_le0 by lia; reflexivity|].
  apply (loopZ_ext_inv (fun cl : Z * Z => 0 <= fst cl < have)); [| | cbn; lia].
  - intros [copy l] Hc. cbn [fst] in Hc. cbv beta iota zeta. rewrite (wrap32_id (copy + 1)) by lia. reflexivity.
  - intros [copy l] Hc E. cbn [fst] in Hc. cbv beta iota zeta in E |- *. rewrite (wrap32_id (copy + 1)) in E |- * by lia.
    cbn [fst snd] in E |- *. apply andb_true_iff in E as [_ E]. apply Z.ltb_lt in E. lia.
Qed.

Lemma scan_zero_bound : forall input next have copy len, 0 <= have < 2 ^ 32 ->
  scan_zero input next have = (copy, len) -> 0 <= copy <= have.
Proof.
  intros input next have copy len Hh E. unfold scan_zero in E.
  destruct (Z_le_gt_dec have 0) as [H0|H0].
  - rewrite loopZ_le0 in E by lia. injection E as <- <-. lia.
  - assert (J : (fun cl : Z * Z => 0 <= fst cl <= have) (copy, len)).
    { rewrite <- E. apply (loopZ_inv2 (fun cl : Z * Z => 0 <= fst cl < have)); [| cbn; lia | cbn; lia].
      intros [c l] Hc. cbn [fst] in Hc. cbv beta iota zeta. rewrite (wrap32_id (c + 1)) by lia.
      destruct (negb _ && (c + 1 <? have)) eqn:C; cbn [fst].
      - apply andb_true_iff in C as [_ C]. apply Z.ltb_lt in C. lia.
      - lia. }
    cbn [fst] in J. exact J.
Qed.

(** ** the tactic *)
Ltac cbs := cbn [w_s w_c w_r wset_s wset_c wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
  irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret
  ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
  icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
  icset_adler icset_data_type icset_msg is_length
  iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
  iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
  iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
  iset_codes iset_sane iset_back iset_was iset_self_blk fixedtables] in *.

(** case on the Z comparisons left in a goal, with their facts for lia *)
Ltac no_if t := lazymatch t with context [if _ then _ else _] => fail | _ => idtac end.
Ltac if_split :=
  repeat match goal with
  | |- context [if (?a <? ?b) then _ else _] => no_if a; no_if b; destruct (Z.ltb_spec a b)
  | |- context [if (?a <=? ?b) then _ else _] => no_if a; no_if b; destruct (Z.leb_spec a b)
  | |- context [if (?a =? ?b) then _ else _] => no_if a; no_if b; destruct (Z.eqb_spec a b)
  end.

(** the boolean tests in context as facts for lia, and wrap32 dropped in context where it is the identity *)
Ltac bool_lia :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  end.
Lemma wrap32_cases : forall X, (0 <= wrap32 X < 2 ^ 32) /\ (0 <= X < 2 ^ 32 -> wrap32 X = X).
Proof. intros X. split; [apply wrap32_range | apply wrap32_id]. Qed.
Lemma code_val_nonneg : forall X, 0 <= code_val X.
Proof. intros X. unfold code_val. apply Z.land_nonneg. right. lia. Qed.
Lemma land_mask_nonneg : forall X m, 0 <= m -> 0 <= Z.land X m.
Proof. intros X m H. apply Z.land_nonneg. right. exact H. Qed.
(** every wrap32 X in sight gets its two facts, so lia treats it as an atom with a range and a conditional identity *)
Ltac hyp_wrap :=
  repeat match goal with
  | |- context [wrap32 ?X] =>
      lazymatch goal with _ : (0 <= wrap32 X < 2 ^ 32) /\ _ |- _ => fail | _ => pose proof (wrap32_cases X) end
  | H : context [wrap32 ?X] |- _ =>
      lazymatch goal with _ : (0 <= wrap32 X < 2 ^ 32) /\ _ |- _ => fail | _ => pose proof (wrap32_cases X) end
  | |- context [code_val ?X] =>
      lazymatch goal with _ : 0 <= code_val X |- _ => fail | _ => pose proof (code_val_nonneg X) end
  | |- context [Z.land ?X (Zpos ?m)] =>
      lazymatch goal with _ : 0 <= Z.land X (Zpos m) |- _ => fail
                        | _ => pose proof (land_mask_nonneg X (Zpos m) ltac:(lia)) end
  end.

Ltac pr_goal :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  cbs; subst; unfold PR, PRc, PRr, PRs in *; cbs;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
           lazymatch e with pair _ _ => fail | _ => destruct e end end;
  cbs; rewrite ?arr_len_set, ?arr_len_blit in *;
  if_split; bool_lia; hyp_wrap;
  repeat match goal with |- context [wrap32 ?X] =>
           lazymatch goal with _ : 0 <= wrap32 X < 2 ^ 32 |- _ => fail | _ => pose proof (wrap32_range X) end end;
  repeat (match goal with |- context [wrap32 ?X] => rewrite (wrap32_id X) by lia end);
  repeat split; first [reflexivity | lia].

Ltac pr_side :=
  let w := fresh "w" in let HP := fresh "HP" in
  intros w HP; let s0 := fresh "ws" in let c0 := fresh "wc" in let r0 := fresh "wr" in
  destruct w as [s0 c0 r0]; cbv beta in HP |- *; pr_goal.

Ltac post_side := let a := fresh "a" in intros a; pr_side.

Ltac eq_side := first [intros; reflexivity
  | let w := fresh "w" in let HP := fresh "HP" in
    intros w HP; let s0 := fresh "ws" in let c0 := fresh "wc" in let r0 := fresh "wr" in
    destruct w as [s0 c0 r0]; cbv beta in HP |- *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; cbs; subst; unfold PR, PRc, PRr, PRs in *; cbs;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    if_split; bool_lia; hyp_wrap;
    repeat match goal with |- context [wrap32 ?X] =>
             lazymatch goal with _ : 0 <= wrap32 X < 2 ^ 32 |- _ => fail | _ => pose proof (wrap32_range X) end end;
    repeat (match goal with |- context [wrap32 ?X] => rewrite (wrap32_id X) by lia end); reflexivity].

Ltac is_PR P := lazymatch P with PR => idtac | _ => fail end.

Ltac rq_t :=
  lazymatch goal with
  | |- rq _ _ _ (abind (gr (fun r => r)) _) (abind (gr (fun r => r)) _) =>
      apply rq_gr_id; [pr_side | let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; unfold PRr in Hr; rq_t]
  | |- rq _ _ _ (abind (gs (fun s => s)) _) (abind (gs (fun s => s)) _) =>
      apply rq_gs_id; [pr_side | let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold PRs in Hs; rq_t]
  | |- rq ?P _ _ (abind ?m1 _) (abind ?m2 _) =>
      lazymatch m2 with
      | ur ?g =>
          first [ lazymatch P with
                  | (fun w => _ /\ w_r w = ?r0) =>
                      apply (rq_seq _ (fun w => PR w /\ w_r w = g r0
                                                /\ ir_put r0 + ir_left r0 <= arr_len (ic_outbuf (w_c w))));
                      [rq_t | intros ?; rq_t]
                  end
                | apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
                | apply (rq_seq _ PRc); [rq_t | intros ?; rq_t]]
      | PULLBYTE => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | NEEDBITS _ => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | DECODE1 _ _ => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | DECODE2 _ _ => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | DROPBITS _ => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | INITBITS => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | BYTEBITS => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | amodify _ => apply (rq_seq _ PR); [rq_t | intros ?; rq_t]
      | abind _ _ => apply rq_bind_assoc; rq_t
      | aret _ => apply rq_bind_ret; cbv beta; rq_t
      | (match _ with pair _ _ => _ end) => apply rq_bind_pair; rq_t
      | (if ?c then _ else _) =>
          lazymatch m1 with
          | (if c then _ else _) => apply rq_bind_if; rq_t
          | _ => progress (repeat (match goal with |- context [wrap32 ?X] => rewrite (wrap32_id X) by lia end)); rq_t
          end
      | _ => first [apply (rq_seq _ P); [rq_t | intros ?; rq_t]
                   | apply (rq_seq _ PR); [rq_t | intros ?; rq_t]]
      end
  | |- rq _ _ _ (if ?b then _ else _) (if ?b then _ else _) =>
      apply rq_ifd; let E := fresh "E" in intros E; rq_t
  | |- rq _ _ _ (match ?e with pair _ _ => _ end) (match ?e with pair _ _ => _ end) =>
      lazymatch e with
      | (if ?c then _ else _) => let Ec := fresh "Ec" in destruct c eqn:Ec; cbv iota; rq_t
      | scan_zero ?i ?n ?h => let Esz := fresh "Esz" in destruct e as [? ?] eqn:Esz;
                              pose proof (scan_zero_bound i n h _ _ ltac:(lia) Esz); rq_t
      | _ => destruct e; rq_t
      end
  | |- rq _ _ _ (match ?e with Some _ => _ | None => _ end) (match ?e with Some _ => _ | None => _ end) =>
      destruct e; rq_t
  | |- rq _ _ _ (aret _) (aret _) => apply rq_ret; pr_side
  | |- rq _ _ _ aleave aleave => apply rq_leave
  | |- rq _ _ _ (areturn _) (areturn _) => apply rq_return
  | |- rq _ _ _ (gs _) (gs _) => apply rq_gs; pr_side
  | |- rq _ _ _ (gr _) (gr _) => apply rq_gr; pr_side
  | |- rq _ _ _ (gc _) (gc _) => apply rq_gc; pr_side
  | |- rq _ _ _ aget aget => eapply rq_post; [apply rq_aget_leaf | post_side]
  | |- rq _ _ _ (us _) (us _) => apply rq_us; [eq_side | pr_side]
  | |- rq _ _ _ (uc _) (uc _) => apply rq_uc; [eq_side | pr_side]
  | |- rq _ _ _ (ur _) (ur _) => apply rq_ur; [eq_side | pr_side]
  | |- rq _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.PULLBYTE PULLBYTE => eapply rq_pre; [eapply rq_post; [apply rq_PULLBYTE | post_side] | pr_side]
  | |- rq _ _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.NEEDBITS _) (NEEDBITS _) => eapply rq_pre; [eapply rq_post; [apply rq_NEEDBITS | post_side] | pr_side]
  | |- rq _ _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1 _ _) (DECODE1 _ _) => eapply rq_pre; [eapply rq_post; [apply rq_DECODE1 | post_side] | pr_side]
  | |- rq _ _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE2 _ _) (DECODE2 _ _) => eapply rq_pre; [eapply rq_post; [apply rq_DECODE2 | post_side] | pr_side]
  | |- rq _ _ _ (amodify RESTORE) (amodify RESTORE) =>
      apply rq_amodify; [intros; reflexivity
                        | let w := fresh "w" in intros w ? ?; destruct w; cbv beta in *; unfold RESTORE; pr_goal]
  | |- rq _ _ _ (crc_input _) (crc_input _) =>
      apply rq_raw; [intros; reflexivity | let w := fresh "w" in intros w ?; destruct w; cbv beta in *; unfold crc_input;
                                           cbn [rkq]; pr_goal]
  | |- rq _ _ _ (fun w => ARun _ w) (fun w => ARun _ w) =>
      apply rq_raw; [eq_side | let w := fresh "w" in intros w ?; destruct w; cbv beta in *; cbn [rkq]; pr_goal]
  | |- rq _ _ _ (fun w => match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.match_copy _ _ with pair _ _ => _ end)
              (fun w => match match_copy _ _ with pair _ _ => _ end) =>
      apply rq_raw;
      [ intros; reflexivity
      | let w := fresh "w" in let HP := fresh "HP" in intros w HP; destruct w; cbv beta in HP |- *;
        repeat match goal with H : _ /\ _ |- _ => destruct H end; cbs; subst; unfold PR, PRc in *; cbs;
        repeat match goal with H : _ /\ _ |- _ => destruct H end;
        if_split; bool_lia; hyp_wrap;
        repeat match goal with |- context [wrap32 ?X] =>
                 lazymatch goal with _ : 0 <= wrap32 X < 2 ^ 32 |- _ => fail | _ => pose proof (wrap32_range X) end end;
        match goal with |- context [match_copy ?win (?ob, ?pt, ?fr, ?cp)] =>
          destruct (match_copy_spec (Z.to_nat cp) win ob pt fr cp ltac:(rewrite Z2Nat.id by lia; reflexivity) ltac:(lia))
            as [MA MB];
          destruct (match_copy win (ob, pt, fr, cp)) as [[[ob' pt'] fr'] cp']; cbn [fst snd] in MA, MB end;
        cbn [rkq]; pr_goal ]
  | |- rq _ _ _ ?a ?b =>
      first [ match goal with H : forall Q, rq _ _ Q a b |- _ =>
                eapply rq_pre; [eapply rq_post; [apply H | post_side] | pr_side] end
            | match goal with H : rq _ _ _ a b |- _ =>
                eapply rq_pre; [eapply rq_post; [apply H | post_side] | pr_side] end
            | progress unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.aux, aux, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.set_back, set_back, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.add_back, add_back, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.set_lens, set_lens,
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.lens_repeat, lens_repeat, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.name_like, name_like, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS,
                set_mode, set_msg, go_bad, set_adler_check, CRC2, CRC4; rq_t
            | progress (repeat (match goal with |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.scan_zero ?i ?n ?h] =>
                                  rewrite (scan_zero_agree i n h) by lia end)); rq_t
            | progress cbv zeta; rq_t
            | progress (repeat (match goal with |- context [wrap32 ?X] => rewrite (wrap32_id X) by lia end)); rq_t ]
  end.

(** ** the fast path: the model's result (from the dispatch post) puts the exit counts in range *)
Lemma rq_fast : forall P (P' : unit -> iw -> Prop) Q,
  (forall w, P w -> PR w /\ 6 <= ir_have (w_r w) /\ 258 <= ir_left (w_r w)) ->
  (forall w, P w -> Q (ARun tt (LOAD (inflate_fast (RESTORE w)))) -> CP (LOAD (inflate_fast (RESTORE w)))) ->
  (forall w, P w -> PR (LOAD (inflate_fast (RESTORE w))) -> P' tt (LOAD (inflate_fast (RESTORE w)))) ->
  rq P P' Q (amodify (fun w => LOAD (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateFastU.inflate_fast (RESTORE w)))) (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  intros P P' Q Hpre Hcp Hpost. apply rq_amodify.
  - intros w HP HQ. destruct (Hpre w HP) as (HR & H6 & H258). pose proof (Hcp w HP HQ) as HC.
    destruct w as [s c r]. unfold PR in HR. cbn [w_s w_c w_r] in HR, H6, H258.
    unfold CP, LOAD in HC. cbn [w_c w_r wset_r] in HC.
    pose proof (InflateUFast.fast_input (RESTORE (mkW s c r))) as FI.
    pose proof (InflateUFast.fast_outbuf_len (RESTORE (mkW s c r))) as FO.
    unfold RESTORE in FI, FO, HC |- *. cbn [w_s w_c w_r icset_next_out icset_avail_out icset_next_in icset_avail_in
                                            iset_hold iset_bits ic_input ic_outbuf ic_next_in ic_avail_in ic_next_out
                                            ic_avail_out] in FI, FO, HC |- *.
    rewrite FI in HC. rewrite FO in HC.
    rewrite (InflateUFast.fast_agree _ (arr_len (ic_outbuf c))); [reflexivity | ..];
      cbn [w_c w_r icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_in ic_avail_in ic_next_out
           ic_avail_out]; lia.
  - intros w HP HQ. apply Hpost; [exact HP|]. destruct (Hpre w HP) as (HR & _ & _). pose proof (Hcp w HP HQ) as HC.
    unfold PR. unfold CP in HC. cbv zeta in HC |- *.
    replace (is_length (w_s (LOAD (inflate_fast (RESTORE w))))) with (is_length (w_s w)).
    + destruct HC as (_ & _ & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
      unfold PR in HR. cbv zeta in HR. lia.
    + unfold LOAD. cbn [w_s wset_r]. rewrite InflateUFast.fast_length. destruct w as [s c r]. reflexivity.
Qed.

(** ** the arms *)
Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma rq_DONE : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DONE arm_DONE.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DONE, arm_DONE. rq_t. Qed.
  Lemma rq_BAD : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_BAD arm_BAD.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_BAD, arm_BAD. rq_t. Qed.
  Lemma rq_MEM : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_MEM arm_MEM.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_MEM, arm_MEM. rq_t. Qed.
  Lemma rq_SYNC : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_SYNC arm_SYNC.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_SYNC, arm_SYNC. rq_t. Qed.
  Lemma rq_LENGTH : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH arm_LENGTH.
  Proof. intros Q. pose proof rq_DONE as D. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH, arm_LENGTH. rq_t. Qed.
  Lemma rq_CHECK : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK arm_CHECK.
  Proof. intros Q. pose proof rq_LENGTH as D. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK, arm_CHECK. rq_t. Qed.
  Lemma rq_LIT : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LIT arm_LIT.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LIT, arm_LIT. rq_t. Qed.
  Lemma rq_MATCH : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_MATCH iv) (arm_MATCH iv).
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_MATCH, arm_MATCH. rq_t. Qed.
  Lemma rq_DISTEXT : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DISTEXT iv) (arm_DISTEXT iv).
  Proof. intros Q. pose proof rq_MATCH as M. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DISTEXT, arm_DISTEXT. rq_t. Qed.
  Lemma rq_DIST : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DIST iv) (arm_DIST iv).
  Proof. intros Q. pose proof rq_DISTEXT as M. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DIST, arm_DIST. rq_t. Qed.
  Lemma rq_LENEXT : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENEXT iv) (arm_LENEXT iv).
  Proof. intros Q. pose proof rq_DIST as M. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENEXT, arm_LENEXT. rq_t. Qed.

  Lemma rq_LEN : rq PR (fun _ => PR) Qcp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN iv) (arm_LEN iv).
  Proof.
    pose proof rq_LENEXT as LX. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN, arm_LEN.
    apply rq_gr_id; [pr_side|]. intros r Hr. unfold PRr in Hr.
    apply rq_ifd; intros E.
    - apply (rq_seq _ PR); [| intros ?; rq_t].
      apply rq_fast.
      + intros w [HP Hl]. subst r. bool_lia. split; [exact HP | lia].
      + intros w _ HQ. cbv [kont abind gs Qcp] in HQ.
        unfold set_back, aux, us, aret in HQ.
        destruct (is_mode _ =? TYPE); [destruct (iv_aux iv)|]; unfold CP in HQ |- *; cbn [w_c w_r wset_s] in HQ |- *;
          exact HQ.
      + intros w _ H. exact H.
    - rq_t.
  Qed.
  Lemma rq_LEN_ : rq PR (fun _ => PR) Qcp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_ iv) (arm_LEN_ iv).
  Proof. pose proof rq_LEN as L. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_, arm_LEN_. rq_t. Qed.

  Lemma rq_codelens_body : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.codelens_body codelens_body.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.codelens_body, codelens_body. rq_t. Qed.
  Lemma rq_codelens_while : forall k Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while k) (codelens_while k).
  Proof.
    pose proof rq_codelens_body as B.
    induction k as [|k IH]; intros Q; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while codelens_while]; rq_t.
  Qed.
  Lemma rq_CODELENS : rq PR (fun _ => PR) Qcp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CODELENS iv flush) (arm_CODELENS iv flush).
  Proof.
    pose proof rq_LEN_ as L. pose proof (rq_codelens_while 321) as W. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CODELENS, arm_CODELENS. rq_t.
  Qed.
  Lemma rq_lenlens_while1 : forall k Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.lenlens_while1 k) (lenlens_while1 k).
  Proof. induction k as [|k IH]; intros Q; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.lenlens_while1 lenlens_while1]; rq_t. Qed.
  Lemma rq_lenlens_while2 : forall k Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.lenlens_while2 k) (lenlens_while2 k).
  Proof. induction k as [|k IH]; intros Q; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.lenlens_while2 lenlens_while2]; rq_t. Qed.
  Lemma rq_LENLENS : rq PR (fun _ => PR) Qcp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENLENS iv flush) (arm_LENLENS iv flush).
  Proof.
    pose proof rq_CODELENS as C. pose proof (rq_lenlens_while1 19) as W1. pose proof (rq_lenlens_while2 19) as W2.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENLENS, arm_LENLENS. rq_t.
  Qed.
  Lemma rq_TABLE : rq PR (fun _ => PR) Qcp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TABLE iv flush) (arm_TABLE iv flush).
  Proof. pose proof rq_LENLENS as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TABLE, arm_TABLE. rq_t. Qed.
  Lemma rq_COPY : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY arm_COPY.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY, arm_COPY. rq_t. Qed.
  Lemma rq_COPY_ : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY_ arm_COPY_.
  Proof. intros Q. pose proof rq_COPY as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY_, arm_COPY_. rq_t. Qed.
  Lemma rq_STORED : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_STORED iv flush) (arm_STORED iv flush).
  Proof. intros Q. pose proof rq_COPY_ as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_STORED, arm_STORED. rq_t. Qed.
  Lemma rq_TYPEDO : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPEDO iv flush) (arm_TYPEDO iv flush).
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPEDO, arm_TYPEDO. rq_t. Qed.
  Lemma rq_TYPE : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE iv flush) (arm_TYPE iv flush).
  Proof. intros Q. pose proof rq_TYPEDO as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE, arm_TYPE. rq_t. Qed.
  Lemma rq_DICT : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DICT iv flush) (arm_DICT iv flush).
  Proof. intros Q. pose proof rq_TYPE as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DICT, arm_DICT. rq_t. Qed.
  Lemma rq_DICTID : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DICTID iv flush) (arm_DICTID iv flush).
  Proof. intros Q. pose proof rq_DICT as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DICTID, arm_DICTID. rq_t. Qed.
  Lemma rq_HCRC : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HCRC arm_HCRC.
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HCRC, arm_HCRC. rq_t. Qed.
  Lemma rq_COMMENT : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COMMENT arm_COMMENT.
  Proof. intros Q. pose proof rq_HCRC as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COMMENT, arm_COMMENT. rq_t. Qed.
  Lemma rq_NAME : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_NAME arm_NAME.
  Proof. intros Q. pose proof rq_COMMENT as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_NAME, arm_NAME. rq_t. Qed.
  Lemma rq_EXTRA : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_EXTRA arm_EXTRA.
  Proof. intros Q. pose proof rq_NAME as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_EXTRA, arm_EXTRA. rq_t. Qed.
  Lemma rq_EXLEN : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_EXLEN arm_EXLEN.
  Proof. intros Q. pose proof rq_EXTRA as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_EXLEN, arm_EXLEN. rq_t. Qed.
  Lemma rq_OS : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_OS arm_OS.
  Proof. intros Q. pose proof rq_EXLEN as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_OS, arm_OS. rq_t. Qed.
  Lemma rq_TIME : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TIME arm_TIME.
  Proof. intros Q. pose proof rq_OS as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TIME, arm_TIME. rq_t. Qed.
  Lemma rq_FLAGS : forall Q, rq PR (fun _ => PR) Q OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_FLAGS arm_FLAGS.
  Proof. intros Q. pose proof rq_TIME as C. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_FLAGS, arm_FLAGS. rq_t. Qed.
  Lemma rq_HEAD : forall Q, rq PR (fun _ => PR) Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HEAD iv) (arm_HEAD iv).
  Proof. intros Q. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HEAD, arm_HEAD. rq_t. Qed.

  (** ** one step *)
  Theorem rq_dispatch : rq PR (fun _ => PR) Qcp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch iv flush) (dispatch iv flush).
  Proof.
    pose proof rq_HEAD as A1. pose proof rq_FLAGS as A2. pose proof rq_TIME as A3. pose proof rq_OS as A4.
    pose proof rq_EXLEN as A5. pose proof rq_EXTRA as A6. pose proof rq_NAME as A7. pose proof rq_COMMENT as A8.
    pose proof rq_HCRC as A9. pose proof rq_DICTID as A10. pose proof rq_DICT as A11. pose proof rq_TYPE as A12.
    pose proof rq_TYPEDO as A13. pose proof rq_STORED as A14. pose proof rq_COPY_ as A15. pose proof rq_COPY as A16.
    pose proof rq_TABLE as A17. pose proof rq_LENLENS as A18. pose proof rq_CODELENS as A19. pose proof rq_LEN_ as A20.
    pose proof rq_LEN as A21. pose proof rq_LENEXT as A22. pose proof rq_DIST as A23. pose proof rq_DISTEXT as A24.
    pose proof rq_MATCH as A25. pose proof rq_LIT as A26. pose proof rq_CHECK as A27. pose proof rq_LENGTH as A28.
    pose proof rq_DONE as A29. pose proof rq_BAD as A30. pose proof rq_MEM as A31. pose proof rq_SYNC as A32.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch, dispatch. apply rq_gs_id; [pr_side|]. intros s Hs. cbv zeta.
    (* the mode tests carry nothing the arms need; keeping them would hand lia 31 disequalities *)
    repeat (apply rq_ifd; let E := fresh "E" in intros E; clear E).
    all: rq_t.
  Qed.
End Arms.
