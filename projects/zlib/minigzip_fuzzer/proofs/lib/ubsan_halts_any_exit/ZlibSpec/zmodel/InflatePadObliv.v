(** * spec/zmodel/InflatePadObliv: PAD_OBLIV's per-dispatch half (pc-inflate, 2026-10-30;             's 12:45Z item 5,
                           ). One dispatch of the inflate loop over a PADDED work record does not read the 4 pad bytes
    below the call's input, so it runs the same with any 4 bytes there, as long as inflate_fast cannot run (left below
    258, or have below 6): only inflate_fast hands input back below the call's start (after inflatePrime).

    [spad w]: the record with its input's entries 0..3 replaced by [p] (entries 4.. kept); the padded input starts at 4.
    The framework is               's InfStuckMono (HL triples, kM / kP / kQ, the arm automation), with one more
    conjunct in each triple: the program commutes with [spad] on the records the precondition admits, whose input
    position is at least 4. [Ps n0]: InfStuckMono's, with `left < 258` widened to `left < 258 \/ have < 6` (both only
    fall without inflate_fast, so the disjunction is kept). [kQ_dispatch]: every arm, from Ps n0 (n0 >= 4), commutes
    with spad and ends at a position >= n0.
    LIA-NEUTRAL: loads only Prog / ZIface / InflateState / Inftrees / InflateFast / InflateArms. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Section Pad.
Variable p : list Z.

(** ** The pad *)

Definition arr_padp (a : arr) : arr :=
  arr_init (arr_len a) (fun i => if i <? 4 then nth (Z.to_nat i) p 0 else arr_get a i).
Definition cpad (c : icall) : icall := icset_input c (arr_padp (ic_input c)).
Definition spad (w : iw) : iw := mkW (w_s w) (cpad (w_c w)) (w_r w).
Definition fres {A} (x : ares A) : ares A :=
  match x with ARun a w => ARun a (spad w) | ALeave w => ALeave (spad w) | ARet rc w => ARet rc (spad w) end.

Lemma arr_get_init' : forall n (f : Z -> Z) i, arr_get (arr_init n f) i = f i.
Proof. intros n f i. unfold arr_init, arr_get. destruct (_ && _); [rewrite PositiveMap.gempty|]; reflexivity. Qed.
Lemma arr_get_padp : forall a i, 4 <= i -> arr_get (arr_padp a) i = arr_get a i.
Proof.
  intros a i H. unfold arr_padp. rewrite arr_get_init'. replace (i <? 4) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.
Lemma arr_slice_nat_padp : forall a ofs n, 4 <= ofs -> arr_slice_nat (arr_padp a) ofs n = arr_slice_nat a ofs n.
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs H; cbn [arr_slice_nat]; [reflexivity|].
  rewrite arr_get_padp by lia. f_equal. apply IH. lia.
Qed.
Lemma arr_slice_padp : forall a ofs n, 4 <= ofs -> arr_slice (arr_padp a) ofs n = arr_slice a ofs n.
Proof. intros a ofs n H. unfold arr_slice. apply arr_slice_nat_padp. exact H. Qed.
Lemma arr_blit_nat_padp : forall (dst : arr) dofs (src : arr) sofs n, 4 <= sofs ->
  arr_blit_nat dst dofs (arr_padp src) sofs n = arr_blit_nat dst dofs src sofs n.
Proof.
  intros dst dofs src sofs n. revert dst dofs sofs. induction n as [|n IH]; intros dst dofs sofs H; cbn [arr_blit_nat];
    [reflexivity|].
  rewrite arr_get_padp by lia. apply IH. lia.
Qed.
Lemma arr_blit_padp : forall (dst : arr) dofs (src : arr) sofs n, 4 <= sofs ->
  arr_blit dst dofs (arr_padp src) sofs n = arr_blit dst dofs src sofs n.
Proof. intros. unfold arr_blit. apply arr_blit_nat_padp. assumption. Qed.

(** loopZ runs the same under two steps that agree on an invariant *)
Lemma loopZ_ext_inv : forall {A} (P : A -> Prop) (s1 s2 : A -> bool * A),
  (forall a, P a -> s1 a = s2 a) -> (forall a, P a -> P (snd (s2 a))) ->
  forall n a, P a -> loopZ n s1 a = loopZ n s2 a.
Proof.
  intros A P s1 s2 E I n a Ha. destruct (Z_le_gt_dec n 0) as [Hn|Hn]; [rewrite !loopZ_le0 by exact Hn; reflexivity|].
  destruct (Z_of_nat_complete n ltac:(lia)) as [k ->]. clear Hn. revert a Ha.
  induction k as [|k IH]; intros a Ha; [rewrite !loopZ_le0 by (cbn; lia); reflexivity|].
  rewrite !loopZ_step by lia. rewrite (E a Ha). specialize (I a Ha). destruct (s2 a) as [c a']. cbn [snd] in I.
  destruct c; [| reflexivity]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. exact (IH a' I).
Qed.
Lemma scan_zero_padp : forall a next have, 4 <= next -> scan_zero (arr_padp a) next have = scan_zero a next have.
Proof.
  intros a next have H. unfold scan_zero.
  apply (loopZ_ext_inv (fun cl : Z * Z => 0 <= fst cl)); [| | cbn; lia].
  - intros [copy l] Hc. cbn [fst] in Hc. cbv beta iota. rewrite arr_get_padp by lia. reflexivity.
  - intros [copy l] _. cbn [snd fst]. exact (proj1 (wrap32_range (copy + 1))).
Qed.

(** ** Triples with a leave post and the commutation *)

Definition HL {A} (P : iw -> Prop) (m : AM A) (Q : A -> iw -> Prop) (L : iw -> Prop) : Prop :=
  forall w, P w -> match m w with ARun a w' => Q a w' | ALeave w' => L w' | ARet _ _ => True end
                   /\ m (spad w) = fres (m w).

Lemma HL_bind : forall {A B} P (m : AM A) Q (f : A -> AM B) R L,
  HL P m Q L -> (forall a, HL (Q a) (f a) R L) -> HL P (abind m f) R L.
Proof.
  intros A B P m Q f R L Hm Hf w Hw. unfold abind. specialize (Hm w Hw). destruct Hm as [Hm Cm]. rewrite Cm.
  destruct (m w) as [a w'|w'|rc w']; cbn [fres].
  - exact (Hf a w' Hm).
  - split; [exact Hm| reflexivity].
  - split; [exact I| reflexivity].
Qed.
Lemma HL_conseq : forall {A} P P' (m : AM A) Q Q' L L',
  HL P m Q L -> (forall w, P' w -> P w) -> (forall a w, Q a w -> Q' a w) -> (forall w, L w -> L' w) -> HL P' m Q' L'.
Proof.
  intros A P P' m Q Q' L L' H HP HQ HLw w Hw. specialize (H w (HP w Hw)). destruct H as [H C]. split; [| exact C].
  destruct (m w); [exact (HQ _ _ H) | exact (HLw _ H) | exact I].
Qed.
Lemma HL_gs_eq : forall {A B} (f : inflate_state -> A) (k : A -> AM B) P R L,
  (forall w0, HL (fun w => w = w0 /\ P w) (k (f (w_s w0))) R L) -> HL P (abind (gs f) k) R L.
Proof. intros A B f k P R L H w Hw. exact (H w w (conj eq_refl Hw)). Qed.
Lemma HL_gr_eq : forall {A B} (f : iregs -> A) (k : A -> AM B) P R L,
  (forall w0, HL (fun w => w = w0 /\ P w) (k (f (w_r w0))) R L) -> HL P (abind (gr f) k) R L.
Proof. intros A B f k P R L H w Hw. exact (H w w (conj eq_refl Hw)). Qed.

Definition Mn (n0 : Z) (w : iw) : Prop := n0 <= ir_next (w_r w).
Definition Ps (n0 : Z) (w : iw) : Prop :=
  n0 <= ir_next (w_r w) /\ 0 <= ir_have (w_r w) /\ (0 <= ir_left (w_r w) /\ (ir_left (w_r w) < 258 \/ ir_have (w_r w) < 6))
  /\ 0 <= is_length (w_s w).
Lemma Ps_Mn : forall n0 w, Ps n0 w -> Mn n0 w. Proof. intros n0 w P. exact (proj1 P). Qed.

Definition kM {A} (m : AM A) : Prop := forall n0, 4 <= n0 -> HL (Mn n0) m (fun _ => Mn n0) (Mn n0).
Definition kP {A} (m : AM A) : Prop := forall n0, 4 <= n0 -> HL (Ps n0) m (fun _ => Ps n0) (Mn n0).
Definition kQ {A} (m : AM A) : Prop := forall n0, 4 <= n0 -> HL (Ps n0) m (fun _ => Mn n0) (Mn n0).

Lemma kM_bind : forall {A B} (m : AM A) (f : A -> AM B), kM m -> (forall a, kM (f a)) -> kM (abind m f).
Proof. intros A B m f Hm Hf n0 N0. eapply HL_bind; [apply Hm; exact N0 | intros a; apply Hf; exact N0]. Qed.
Lemma kP_bind : forall {A B} (m : AM A) (f : A -> AM B), kP m -> (forall a, kP (f a)) -> kP (abind m f).
Proof. intros A B m f Hm Hf n0 N0. eapply HL_bind; [apply Hm; exact N0 | intros a; apply Hf; exact N0]. Qed.
Lemma kQ_bindP : forall {A B} (m : AM A) (f : A -> AM B), kP m -> (forall a, kQ (f a)) -> kQ (abind m f).
Proof. intros A B m f Hm Hf n0 N0. eapply HL_bind; [apply Hm; exact N0 | intros a; apply Hf; exact N0]. Qed.
Lemma kQ_bindM : forall {A B} (m : AM A) (f : A -> AM B), kQ m -> (forall a, kM (f a)) -> kQ (abind m f).
Proof. intros A B m f Hm Hf n0 N0. eapply HL_bind; [apply Hm; exact N0 | intros a; apply Hf; exact N0]. Qed.
Lemma kM_kQ : forall {A} (m : AM A), kM m -> kQ m.
Proof. intros A m H n0 N0. eapply HL_conseq; [apply H; exact N0 | apply Ps_Mn | auto | auto]. Qed.
Lemma kM_if : forall {A} (b : bool) (m1 m2 : AM A), kM m1 -> kM m2 -> kM (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma kP_if : forall {A} (b : bool) (m1 m2 : AM A), kP m1 -> kP m2 -> kP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma kQ_if : forall {A} (b : bool) (m1 m2 : AM A), kQ m1 -> kQ m2 -> kQ (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma HL_bind_kM : forall {A B} n0 P (m : AM A) (f : A -> AM B), 4 <= n0 ->
  HL P m (fun _ => Mn n0) (Mn n0) -> (forall a, kM (f a)) -> HL P (abind m f) (fun _ => Mn n0) (Mn n0).
Proof. intros A B n0 P m f N0 Hm Hf. eapply HL_bind; [exact Hm | intros a; apply Hf; exact N0]. Qed.

(** ** kM: the primitives *)

Lemma kM_run : forall {A} (m : AM A),
  (forall w, exists a w', m w = ARun a w' /\ ir_next (w_r w) <= ir_next (w_r w') /\ (4 <= ir_next (w_r w) -> m (spad w) = ARun a (spad w'))) ->
  kM m.
Proof.
  intros A m H n0 N0 w Hw. destruct (H w) as (a & w' & E & Hle & C). rewrite E. unfold Mn in *. split; [lia|].
  rewrite C by lia. reflexivity.
Qed.
Lemma kM_aret : forall {A} (a : A), kM (aret a). Proof. intros A a n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kM_gs : forall {A} (f : inflate_state -> A), kM (gs f). Proof. intros A f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kM_gc : forall {A} (f : icall -> A), (forall c, f (cpad c) = f c) -> kM (gc f).
Proof. intros A f Hf n0 N0 w H. split; [exact H|]. unfold gc. cbn [spad w_c]. rewrite Hf. reflexivity. Qed.
Lemma kM_gr : forall {A} (f : iregs -> A), kM (gr f). Proof. intros A f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kM_us : forall f, kM (us f). Proof. intros f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kM_uc : forall f, (forall c, f (cpad c) = cpad (f c)) -> kM (uc f).
Proof. intros f Hf n0 N0 w H. split; [exact H|]. unfold uc, wset_c. cbn [spad w_s w_c w_r]. rewrite Hf. reflexivity. Qed.
Lemma kM_ur : forall f, (forall r, ir_next r <= ir_next (f r)) -> kM (ur f).
Proof. intros f Hf n0 N0 w H. split; [exact (Z.le_trans _ _ _ H (Hf (w_r w)))| reflexivity]. Qed.
Lemma kM_amodify : forall F, (forall w, ir_next (w_r w) <= ir_next (w_r (F w))) -> (forall w, F (spad w) = spad (F w)) ->
  kM (amodify F).
Proof. intros F HF CF n0 N0 w H. split; [exact (Z.le_trans _ _ _ H (HF w))|]. unfold amodify. rewrite CF. reflexivity. Qed.
Lemma kM_areturn : forall {A} rc, kM (@areturn A rc). Proof. intros A rc n0 N0 w _. split; [exact I| reflexivity]. Qed.
Lemma kM_aleave : forall {A}, kM (@aleave A). Proof. intros A n0 N0 w H. split; [exact H| reflexivity]. Qed.

Lemma kM_PULLBYTE : kM PULLBYTE.
Proof.
  intros n0 N0 w H. unfold PULLBYTE. cbn [spad w_r]. destruct (ir_have (w_r w) =? 0); [split; [exact H| reflexivity]|].
  split; [unfold Mn in *; cbn [w_r wset_r ir_next]; lia|].
  cbn [spad w_c w_s w_r cpad ic_input icset_input wset_r fres]. unfold Mn in H. rewrite arr_get_padp by lia. reflexivity.
Qed.
Lemma kM_NEEDBITS_k : forall k n, kM (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kM_aret|].
  apply kM_bind; [apply kM_gr|]. intros b. apply kM_if; [| apply kM_aret].
  apply kM_bind; [apply kM_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kM_NEEDBITS : forall n, kM (NEEDBITS n). Proof. intros n. apply kM_NEEDBITS_k. Qed.
Lemma kM_BITS : forall n, kM (BITS n). Proof. intros n. apply kM_gr. Qed.
Lemma kM_HOLD : kM HOLD. Proof. apply kM_gr. Qed.
Lemma kM_DROPBITS : forall n, kM (DROPBITS n). Proof. intros n. apply kM_ur. intros r. cbn. lia. Qed.
Lemma kM_INITBITS : kM INITBITS. Proof. apply kM_ur. intros r. cbn. lia. Qed.
Lemma kM_BYTEBITS : kM BYTEBITS. Proof. apply kM_ur. intros r. cbn. lia. Qed.
Lemma kM_set_mode : forall m, kM (set_mode m). Proof. intros m. apply kM_us. Qed.
Lemma kM_set_msg : forall m, kM (set_msg m). Proof. intros m. apply kM_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma kM_go_bad : forall m, kM (go_bad m).
Proof. intros m. unfold go_bad. apply kM_bind; [apply kM_set_msg | intros ?; apply kM_set_mode]. Qed.
Lemma kM_set_adler_check : forall v, kM (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply kM_bind; [apply kM_us | intros ?; apply kM_uc].
  intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity.
Qed.
Lemma kM_DECODE_k : forall k p' index need, kM (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kM_bind; [apply kM_HOLD | intros h; apply kM_gs].
  - apply kM_bind; [apply kM_HOLD | intros h]. apply kM_bind; [apply kM_gr | intros b]. apply kM_bind; [apply kM_gs | intros here].
    apply kM_if; [apply kM_aret|]. apply kM_bind; [apply kM_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kM_DECODE1 : forall p' n, kM (DECODE1 p' n). Proof. intros. apply kM_DECODE_k. Qed.
Lemma kM_DECODE2 : forall p' l, kM (DECODE2 p' l). Proof. intros. apply kM_DECODE_k. Qed.
Lemma kM_crc_input : forall copy, kM (crc_input copy).
Proof.
  intros copy n0 N0 w H. split; [exact H|]. unfold crc_input. cbn [spad w_s w_c w_r cpad ic_input icset_input].
  unfold Mn in H. rewrite arr_slice_padp by lia. reflexivity.
Qed.
Lemma kM_CRC2 : forall v, kM (CRC2 v). Proof. intros v. apply kM_us. Qed.
Lemma kM_CRC4 : forall v, kM (CRC4 v). Proof. intros v. apply kM_us. Qed.

(** ** kP: the primitives *)

Lemma kP_aret : forall {A} (a : A), kP (aret a). Proof. intros A a n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kP_gs : forall {A} (f : inflate_state -> A), kP (gs f). Proof. intros A f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kP_gc : forall {A} (f : icall -> A), (forall c, f (cpad c) = f c) -> kP (gc f).
Proof. intros A f Hf n0 N0 w H. split; [exact H|]. unfold gc. cbn [spad w_c]. rewrite Hf. reflexivity. Qed.
Lemma kP_gr : forall {A} (f : iregs -> A), kP (gr f). Proof. intros A f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kP_uc : forall f, (forall c, f (cpad c) = cpad (f c)) -> kP (uc f).
Proof. intros f Hf n0 N0 w H. split; [exact H|]. unfold uc, wset_c. cbn [spad w_s w_c w_r]. rewrite Hf. reflexivity. Qed.
Lemma kP_us : forall f, (forall s, 0 <= is_length s -> 0 <= is_length (f s)) -> kP (us f).
Proof. intros f Hf n0 N0 w (A & B & C & D). split; [exact (conj A (conj B (conj C (Hf _ D))))| reflexivity]. Qed.
Lemma kP_ur : forall f, (forall r, ir_next (f r) = ir_next r /\ ir_have (f r) = ir_have r /\ ir_left (f r) = ir_left r) ->
  kP (ur f).
Proof.
  intros f Hf n0 N0 w (A & B & C & D). destruct (Hf (w_r w)) as (E1 & E2 & E3). split; [| reflexivity].
  change (Ps n0 (wset_r w (f (w_r w)))). unfold Ps. cbn [w_r w_s wset_r]. rewrite E1, E2, E3.
  exact (conj A (conj B (conj C D))).
Qed.
Lemma kP_areturn : forall {A} rc, kP (@areturn A rc). Proof. intros A rc n0 N0 w _. split; [exact I| reflexivity]. Qed.
Lemma kP_aleave : forall {A}, kP (@aleave A). Proof. intros A n0 N0 w H. split; [exact (proj1 H)| reflexivity]. Qed.

Lemma kP_PULLBYTE : kP PULLBYTE.
Proof.
  intros n0 N0 w (A & B & C & D). unfold PULLBYTE. cbn [spad w_r]. destruct (ir_have (w_r w) =? 0) eqn:EH;
    [split; [exact A| reflexivity]|].
  split.
  - unfold Ps. cbn [w_r w_s wset_r ir_next ir_have ir_left]. pose proof (wrap32_range (ir_have (w_r w) - 1)).
    apply Z.eqb_neq in EH. destruct C as [C1 [C2|C2]]; [lia|]. rewrite wrap32_id by lia. lia.
  - cbn [spad w_c w_s w_r cpad ic_input icset_input wset_r fres]. rewrite arr_get_padp by lia. reflexivity.
Qed.
Lemma kP_NEEDBITS_k : forall k n, kP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kP_aret|].
  apply kP_bind; [apply kP_gr|]. intros b. apply kP_if; [| apply kP_aret].
  apply kP_bind; [apply kP_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kP_NEEDBITS : forall n, kP (NEEDBITS n). Proof. intros n. apply kP_NEEDBITS_k. Qed.
Lemma kP_BITS : forall n, kP (BITS n). Proof. intros n. apply kP_gr. Qed.
Lemma kP_HOLD : kP HOLD. Proof. apply kP_gr. Qed.
Lemma kP_DROPBITS : forall n, kP (DROPBITS n). Proof. intros n. apply kP_ur. intros r. cbn. repeat split. Qed.
Lemma kP_INITBITS : kP INITBITS. Proof. apply kP_ur. intros r. cbn. repeat split. Qed.
Lemma kP_BYTEBITS : kP BYTEBITS. Proof. apply kP_ur. intros r. cbn. repeat split. Qed.
Lemma kP_set_mode : forall m, kP (set_mode m). Proof. intros m. apply kP_us. intros s H. exact H. Qed.
Lemma kP_set_msg : forall m, kP (set_msg m). Proof. intros m. apply kP_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma kP_go_bad : forall m, kP (go_bad m).
Proof. intros m. unfold go_bad. apply kP_bind; [apply kP_set_msg | intros ?; apply kP_set_mode]. Qed.
Lemma kP_set_adler_check : forall v, kP (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply kP_bind; [| intros ?; apply kP_uc; intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity].
  apply kP_us. intros s H. exact H.
Qed.
Lemma kP_DECODE_k : forall k p' index need, kP (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kP_bind; [apply kP_HOLD | intros h; apply kP_gs].
  - apply kP_bind; [apply kP_HOLD | intros h]. apply kP_bind; [apply kP_gr | intros b]. apply kP_bind; [apply kP_gs | intros here].
    apply kP_if; [apply kP_aret|]. apply kP_bind; [apply kP_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kP_DECODE1 : forall p' n, kP (DECODE1 p' n). Proof. intros. apply kP_DECODE_k. Qed.
Lemma kP_DECODE2 : forall p' l, kP (DECODE2 p' l). Proof. intros. apply kP_DECODE_k. Qed.
Lemma kP_crc_input : forall copy, kP (crc_input copy).
Proof.
  intros copy n0 N0 w H. split; [exact H|]. unfold crc_input. cbn [spad w_s w_c w_r cpad ic_input icset_input].
  destruct H as (A & _). rewrite arr_slice_padp by lia. reflexivity.
Qed.
Lemma kP_CRC2 : forall v, kP (CRC2 v). Proof. intros v. apply kP_us. intros s H. exact H. Qed.
Lemma kP_CRC4 : forall v, kP (CRC4 v). Proof. intros v. apply kP_us. intros s H. exact H. Qed.

Lemma loopZ_invP : forall {A} (P : A -> Prop) (step : A -> bool * A), (forall a, P a -> P (snd (step a))) ->
  forall n a, P a -> P (loopZ n step a).
Proof.
  intros A P step H n a Ha. destruct (Z_le_gt_dec n 0) as [Hn|Hn]; [rewrite loopZ_le0 by exact Hn; exact Ha|].
  destruct (Z_of_nat_complete n ltac:(lia)) as [k ->]. clear Hn. revert a Ha.
  induction k as [|k IH]; intros a Ha; [rewrite loopZ_le0 by (cbn; lia); exact Ha|].
  rewrite loopZ_step by lia. specialize (H a Ha). destruct (step a) as [c a']. cbn [snd] in H.
  destruct c; [| exact H]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. exact (IH a' H).
Qed.
Lemma scan_zero_nonneg : forall input next have, 0 <= fst (scan_zero input next have).
Proof.
  intros input next have. unfold scan_zero.
  apply (loopZ_invP (fun cl : Z * Z => 0 <= fst cl)); [| cbn; lia].
  intros [copy l] _. cbn [snd fst]. exact (proj1 (wrap32_range (copy + 1))).
Qed.

(** ** The automation *)

Create HintDb mdb discriminated.
Create HintDb pdb discriminated.
Create HintDb qdb discriminated.
Hint Resolve kM_aret kM_gs kM_gr kM_us kM_areturn kM_aleave kM_PULLBYTE
  kM_NEEDBITS_k kM_NEEDBITS kM_BITS kM_HOLD kM_DROPBITS kM_INITBITS kM_BYTEBITS kM_set_mode kM_set_msg kM_go_bad
  kM_set_adler_check kM_DECODE_k kM_DECODE1 kM_DECODE2 kM_crc_input kM_CRC2 kM_CRC4 : mdb.
Hint Resolve kP_aret kP_gs kP_gr kP_areturn kP_aleave kP_PULLBYTE
  kP_NEEDBITS_k kP_NEEDBITS kP_BITS kP_HOLD kP_DROPBITS kP_INITBITS kP_BYTEBITS kP_set_mode kP_set_msg kP_go_bad
  kP_set_adler_check kP_DECODE_k kP_DECODE1 kP_DECODE2 kP_crc_input kP_CRC2 kP_CRC4 : pdb.

(** a call update or read that leaves the input alone commutes with the pad *)
Ltac cpad_eq := intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity.

Ltac m1 :=
  lazymatch goal with
  | |- kM (abind _ _) => apply kM_bind; [ | intros ? ]
  | |- kM (if _ then _ else _) => apply kM_if
  | |- kM (match ?x with _ => _ end) => destruct x
  | |- kM (ur _) => apply kM_ur; intros ?; cbn; lia
  | |- kM (uc _) => apply kM_uc; cpad_eq
  | |- kM (gc _) => apply kM_gc; cpad_eq
  | |- kM (amodify RESTORE) =>
      apply kM_amodify; [intros ?; unfold RESTORE; cbn; lia | intros [? [? ? ? ? ? ? ? ? ? ? ?] ?]; reflexivity]
  | |- kM (fun _ => _) => apply kM_run; intros [?s [?c0 ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10] ?r]; cbv beta;
                           cbn [spad cpad w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out
                                ic_total_in ic_total_out ic_adler ic_data_type ic_msg icset_input];
                           repeat match goal with |- context [let '(_, _) := ?e in _] => destruct e end;
                           eexists; eexists; split; [reflexivity | split; [cbn; lia | intros _; reflexivity]]
  | |- kM _ => solve [auto 2 with mdb nocore]
  end.
Ltac mcrush := repeat m1.

Ltac p1 :=
  lazymatch goal with
  | |- kP (abind _ _) => apply kP_bind; [ | intros ? ]
  | |- kP (if _ then _ else _) => apply kP_if
  | |- kP (match ?x with _ => _ end) => destruct x
  | |- kP (us _) => apply kP_us; intros ? ?; cbn;
                     first [ assumption | apply (proj2 (Z.land_nonneg _ _)); right; lia
                           | apply (proj1 (wrap32_range _)) | lia ]
  | |- kP (ur _) => apply kP_ur; intros ?; cbn; repeat split
  | |- kP (uc _) => apply kP_uc; cpad_eq
  | |- kP (gc _) => apply kP_gc; cpad_eq
  | |- kP _ => solve [auto 2 with pdb nocore]
  end.
Ltac pcrush := repeat p1.

Ltac q1 :=
  lazymatch goal with
  | |- kQ (abind _ _) => first [ apply kQ_bindP; [ solve [pcrush] | intros ? ]
                               | apply kQ_bindM; [ | intros ?; solve [mcrush] ] ]
  | |- kQ (if _ then _ else _) => apply kQ_if
  | |- kQ (match ?x with _ => _ end) => destruct x
  | |- kQ _ => first [ solve [auto 2 with qdb nocore] | apply kM_kQ; solve [mcrush] ]
  end.
Ltac qcrush := repeat q1.

(** ** The arms *)

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma kM_aux : forall f, kM (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply kM_us | apply kM_aret]. Qed.
  Lemma kM_set_back : forall v, kM (set_back iv v). Proof. intros v. apply kM_aux. Qed.
  Lemma kM_add_back : forall v, kM (add_back iv v). Proof. intros v. apply kM_aux. Qed.
  Lemma kP_aux : forall f, (forall s, is_length (f s) = is_length s) -> kP (aux iv f).
  Proof.
    intros f Hf. unfold aux. destruct (iv_aux iv); [| apply kP_aret]. apply kP_us. intros s H. rewrite Hf. exact H.
  Qed.
  Lemma kP_set_back : forall v, kP (set_back iv v). Proof. intros v. apply kP_aux. intros s. reflexivity. Qed.
  Lemma kP_add_back : forall v, kP (add_back iv v). Proof. intros v. apply kP_aux. intros s. reflexivity. Qed.
  Hint Resolve kM_aux kM_set_back kM_add_back : mdb.
  Hint Resolve kP_set_back kP_add_back : pdb.

  (** the arms that keep Mn alone *)
  Lemma m_DONE : kM arm_DONE. Proof. unfold arm_DONE. mcrush. Qed.
  Hint Resolve m_DONE : mdb.
  Lemma m_LENGTH : kM arm_LENGTH. Proof. unfold arm_LENGTH. mcrush. Qed.
  Hint Resolve m_LENGTH : mdb.
  Lemma m_CHECK : kM arm_CHECK. Proof. unfold arm_CHECK. mcrush. Qed.
  Hint Resolve m_CHECK : mdb.
  Lemma m_LIT : kM arm_LIT. Proof. unfold arm_LIT. mcrush. Qed.
  Hint Resolve m_LIT : mdb.
  Lemma m_MATCH : kM (arm_MATCH iv). Proof. unfold arm_MATCH. mcrush. Qed.
  Hint Resolve m_MATCH : mdb.
  Lemma m_DISTEXT : kM (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. mcrush. Qed.
  Hint Resolve m_DISTEXT : mdb.
  Lemma m_DIST : kM (arm_DIST iv). Proof. unfold arm_DIST. mcrush. Qed.
  Hint Resolve m_DIST : mdb.
  Lemma m_LENEXT : kM (arm_LENEXT iv). Proof. unfold arm_LENEXT. mcrush. Qed.
  Hint Resolve m_LENEXT : mdb.
  Lemma m_TYPEDO : kM (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. mcrush. Qed.
  Hint Resolve m_TYPEDO : mdb.
  Lemma m_TYPE : kM (arm_TYPE iv flush). Proof. unfold arm_TYPE. mcrush. Qed.
  Hint Resolve m_TYPE : mdb.
  Lemma m_DICT : kM (arm_DICT iv flush). Proof. unfold arm_DICT. mcrush. Qed.
  Hint Resolve m_DICT : mdb.
  Lemma m_DICTID : kM (arm_DICTID iv flush). Proof. unfold arm_DICTID. mcrush. Qed.
  Hint Resolve m_DICTID : mdb.
  Lemma m_HCRC : kM arm_HCRC. Proof. unfold arm_HCRC. mcrush. Qed.
  Hint Resolve m_HCRC : mdb.
  (** the NUL scans read the input from the position on, so at index >= 4 *)
  Lemma m_name_like : forall f, kM (name_like f).
  Proof.
    intros f n0 N0 [s c r] H. unfold Mn in H. cbn [w_r] in H.
    unfold name_like, abind, gs, gr, aget, aret, ur. cbv beta iota. cbn [spad w_s w_c w_r].
    destruct (negb (Z.land (is_flags s) f =? 0)); [| split; [exact H| reflexivity]].
    cbn [spad w_s w_c w_r].
    destruct (ir_have r =? 0); [split; [exact H| reflexivity]|].
    cbn [spad w_s w_c w_r].
    cbn [cpad ic_input icset_input]. rewrite scan_zero_padp by lia.
    pose proof (scan_zero_nonneg (ic_input c) (ir_next r) (ir_have r)) as SN.
    destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len]. cbn [fst] in SN.
    destruct (hcrc_on s); unfold crc_input; cbv beta iota zeta; cbn [spad w_s w_c w_r wset_r wset_s cpad ic_input icset_input];
      [rewrite arr_slice_padp by lia|]; destruct (negb (len =? 0)); cbn; (split; [unfold Mn; cbn; lia| reflexivity]).
  Qed.
  Hint Resolve m_name_like : mdb.
  Lemma m_COMMENT : kM arm_COMMENT. Proof. unfold arm_COMMENT. mcrush. Qed.
  Hint Resolve m_COMMENT : mdb.
  Lemma m_NAME : kM arm_NAME. Proof. unfold arm_NAME. mcrush. Qed.
  Hint Resolve m_NAME : mdb.
  Lemma m_HEAD : kM (arm_HEAD iv). Proof. unfold arm_HEAD. mcrush. Qed.
  Hint Resolve m_HEAD : mdb.
  Lemma m_BAD : kM arm_BAD. Proof. unfold arm_BAD. mcrush. Qed.
  Hint Resolve m_BAD : mdb.
  Lemma m_MEM : kM arm_MEM. Proof. unfold arm_MEM. mcrush. Qed.
  Hint Resolve m_MEM : mdb.
  Lemma m_SYNC : kM arm_SYNC. Proof. unfold arm_SYNC. mcrush. Qed.
  Hint Resolve m_SYNC : mdb.

  (** the stored copy and the extra field move forward by a count in [0, have], and read the input from the position *)
  Lemma q_COPY : kQ arm_COPY.
  Proof.
    intros n0 N0. unfold arm_COPY. apply HL_gs_eq. intros w0 [s c r] [<- P]. cbv beta zeta.
    destruct P as (P1 & P2 & (P3 & P4) & P5). cbn [w_s w_r] in *.
    destruct (negb (is_length s =? 0)); cbv iota; [| split; [exact P1| reflexivity]].
    unfold abind, gr, uc, ur, us, aleave. cbv beta iota zeta.
    cbn [spad cpad w_s w_c w_r wset_r wset_c wset_s ic_input icset_input ic_outbuf]. unfold Mn.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [H1|H1];
      [ destruct (Z.ltb_spec (ir_left r) (ir_have r)) as [H2|H2]
      | destruct (Z.ltb_spec (ir_left r) (is_length s)) as [H2|H2] ];
      match goal with |- context [if ?c =? 0 then _ else _] => destruct (Z.eqb_spec c 0) end; cbn;
      (split; [lia| try (rewrite arr_blit_padp by lia); reflexivity]).
  Qed.
  Hint Resolve q_COPY : qdb.
  Lemma q_EXTRA : kQ arm_EXTRA.
  Proof.
    intros n0 N0. unfold arm_EXTRA. apply HL_gs_eq. intros w0. cbv beta. apply HL_bind_kM; [exact N0| | intros ok; mcrush].
    intros [s c r] [<- P]. destruct P as (P1 & P2 & (P3 & P4) & P5). cbn [w_s w_r] in *.
    destruct (negb (Z.land (is_flags s) 1024 =? 0)); cbv iota; [| split; [exact P1| reflexivity]].
    unfold abind, gr, gs, aret, ur, us, crc_input. cbv beta iota zeta.
    cbn [spad cpad w_s w_c w_r wset_r wset_c wset_s ic_input icset_input]. unfold Mn.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [H1|H1];
      match goal with |- context [if negb (?c =? 0) then _ else _] => destruct (Z.eqb_spec c 0) end; cbn [negb];
      try destruct (hcrc_on s); cbn;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn;
      (split; [lia| try (rewrite arr_slice_padp by lia); reflexivity]).
  Qed.
  Hint Resolve q_EXTRA : qdb.

  (** LEN takes the fast path only with 6 bytes of input AND 258 bytes of output room *)
  Lemma q_LEN : kQ (arm_LEN iv).
  Proof.
    intros n0 N0. unfold arm_LEN. apply HL_gr_eq. intros w0 w [<- P]. cbv beta.
    destruct P as (P1 & P2 & (P3 & P4) & P5).
    (* s1 (            ) 2026-11-12, zlib 1.4 [14]: arm_LEN's fast-path test has the fourth conjunct bits < 8 *)
    assert (G : iv_fast iv && (6 <=? ir_have (w_r w)) && (258 <=? ir_left (w_r w)) && (ir_bits (w_r w) <? 8) = false).
    { destruct P4 as [P4|P4].
      - replace (258 <=? ir_left (w_r w)) with false by (symmetry; apply Z.leb_gt; exact P4).
        rewrite andb_false_r. reflexivity.
      - replace (6 <=? ir_have (w_r w)) with false by (symmetry; apply Z.leb_gt; exact P4).
        rewrite andb_false_r. reflexivity. }
    cbn [spad w_r]. rewrite G. cbv iota.
    lazymatch goal with |- match ?m w with _ => _ end /\ _ =>
      assert (K : kM m) by mcrush; exact (K n0 N0 w P1) end.
  Qed.
  Hint Resolve q_LEN : qdb.

  (** the chains into LEN, COPY and EXTRA keep Ps up to the chained arm *)
  Lemma q_LEN_ : kQ (arm_LEN_ iv). Proof. unfold arm_LEN_. qcrush. Qed.
  Hint Resolve q_LEN_ : qdb.
  Lemma p_set_lens : forall i v, kP (set_lens i v). Proof. intros. unfold set_lens. pcrush. Qed.
  Hint Resolve p_set_lens : pdb.
  Lemma p_lens_repeat : forall c l, kP (lens_repeat c l).
  Proof. intros c l. unfold lens_repeat. apply kP_us. intros s H. destruct (loopZ _ _ _) as [[? ?] ?]. exact H. Qed.
  Hint Resolve p_lens_repeat : pdb.
  Lemma p_codelens_body : kP codelens_body. Proof. unfold codelens_body. pcrush. Qed.
  Hint Resolve p_codelens_body : pdb.
  Lemma p_codelens_while : forall k, kP (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; pcrush. Qed.
  Hint Resolve p_codelens_while : pdb.
  Lemma q_CODELENS : kQ (arm_CODELENS iv flush). Proof. unfold arm_CODELENS. qcrush. Qed.
  Hint Resolve q_CODELENS : qdb.
  Lemma p_lenlens_while1 : forall k, kP (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; pcrush. Qed.
  Hint Resolve p_lenlens_while1 : pdb.
  Lemma p_lenlens_while2 : forall k, kP (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; pcrush. Qed.
  Hint Resolve p_lenlens_while2 : pdb.
  Lemma q_LENLENS : kQ (arm_LENLENS iv flush). Proof. unfold arm_LENLENS. qcrush. Qed.
  Hint Resolve q_LENLENS : qdb.
  Lemma q_TABLE : kQ (arm_TABLE iv flush). Proof. unfold arm_TABLE. qcrush. Qed.
  Hint Resolve q_TABLE : qdb.
  Lemma q_COPY_ : kQ arm_COPY_. Proof. unfold arm_COPY_. qcrush. Qed.
  Hint Resolve q_COPY_ : qdb.
  Lemma q_STORED : kQ (arm_STORED iv flush). Proof. unfold arm_STORED. qcrush. Qed.
  Hint Resolve q_STORED : qdb.
  Lemma q_EXLEN : kQ arm_EXLEN. Proof. unfold arm_EXLEN. qcrush. Qed.
  Hint Resolve q_EXLEN : qdb.
  Lemma q_OS : kQ arm_OS. Proof. unfold arm_OS. qcrush. Qed.
  Hint Resolve q_OS : qdb.
  Lemma q_TIME : kQ arm_TIME. Proof. unfold arm_TIME. qcrush. Qed.
  Hint Resolve q_TIME : qdb.
  Lemma q_FLAGS : kQ arm_FLAGS. Proof. unfold arm_FLAGS. qcrush. Qed.
  Hint Resolve q_FLAGS : qdb.

  (** every arm, so the dispatch: from Ps n0 (n0 >= 4) it commutes with the pad and ends at a position >= n0 *)
  Theorem kQ_dispatch : kQ (dispatch iv flush).
  Proof. unfold dispatch. qcrush. Qed.
End Arms.

End Pad.
