(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbMono6p.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* ZIB_P (g-residue): the P twin of             (       ), cut by                 ; model-side, only its imports name the
   build (pull1 from IbMem6a).        's header follows. *)
(* E24b, IbMono6 (       ): the model's replay after in() serves. lift re-runs an input helper from its start on the
   refilled input (the unread bytes, then in()'s). A piece of the helper that completed on the bytes it had completes
   the same way on the longer input: the same answer, and the same state up to where the unread input sits (erase),
   with in()'s bytes still unread behind (xrel). The C takes those bytes only where the first run left. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** w2 is w with the bytes e behind its unread input *)
Definition xrel (e : list Z) (w w2 : iw) : Prop :=
  erase w2 = erase w /\ rest_in w2 = rest_in w ++ e
  /\ 0 <= ir_have (w_r w) /\ 0 <= ir_have (w_r w2) < 2 ^ 32.

Definition mono {A} (a : AM A) : Prop :=
  forall e w w2 x w', xrel e w w2 -> a w = ARun x w' -> exists w2', a w2 = ARun x w2' /\ xrel e w' w2'.

Lemma slice_of_list : forall l, arr_slice (arr_of_list l) 0 (zlength l) = l.
Proof.
  intros l. apply nth_ext with (d := 0) (d' := 0).
  - unfold arr_slice. rewrite arr_slice_nat_length. unfold zlength. apply Nat2Z.id.
  - intros n Hn. unfold arr_slice in *. rewrite arr_slice_nat_length in Hn. unfold zlength in Hn.
    rewrite Nat2Z.id in Hn. rewrite arr_slice_nat_nth by (unfold zlength; rewrite Nat2Z.id; exact Hn).
    rewrite Z.add_0_l. rewrite arr_get_of_list_ib by (unfold zlength; lia). rewrite Nat2Z.id. reflexivity.
Qed.

Lemma rest_in_len : forall w, 0 <= ir_have (w_r w) -> zlength (rest_in w) = ir_have (w_r w).
Proof. intros w H. unfold rest_in. rewrite arr_slice_length. lia. Qed.

Lemma xrel_refill : forall w bs, 0 <= ir_have (w_r w) -> ir_have (w_r w) + zlength bs < 2 ^ 32 ->
  xrel bs w (refill w bs).
Proof.
  intros w bs H0 H1. unfold xrel. split; [apply erase_refill|].
  pose proof (rest_in_len w H0) as Lr. pose proof (zlength_nonneg bs) as Lb.
  split.
  - change (rest_in (refill w bs)) with (arr_slice (arr_of_list (rest_in w ++ bs)) 0 (zlength (rest_in w ++ bs))).
    apply slice_of_list.
  - split; [exact H0|]. rewrite refill_have by exact H0. lia.
Qed.

(* the have of the longer input *)
Lemma xrel_have : forall e w w2, xrel e w w2 -> ir_have (w_r w2) = ir_have (w_r w) + zlength e.
Proof.
  intros e w w2 (E & Er & H0 & H2). rewrite <- (rest_in_len w H0), <- (rest_in_len w2 (proj1 H2)), Er.
  apply zlength_app.
Qed.

(** ** composition *)
Lemma mono_ret : forall {A} (x : A), mono (aret x).
Proof. intros A x e w w2 y w' X H. unfold aret in *. injection H as <- <-. exists w2. split; [reflexivity | exact X]. Qed.

Lemma mono_bind : forall {A B} (m : AM A) (k : A -> AM B), mono m -> (forall x, mono (k x)) -> mono (abind m k).
Proof.
  intros A B m k Hm Hk e w w2 y w' X H. unfold abind in H |- *.
  destruct (m w) as [a w1| w1 | rc w1] eqn:E1; try discriminate.
  destruct (Hm e w w2 a w1 X E1) as (w2' & E2 & X2). rewrite E2.
  exact (Hk a e w1 w2' y w' X2 H).
Qed.

Lemma mono_if : forall {A} (c : bool) (a1 a2 : AM A), mono a1 -> mono a2 -> mono (if c then a1 else a2).
Proof. intros A c a1 a2 H1 H2. destruct c; assumption. Qed.

(** ** the pieces: what erase keeps is all they read; they keep where the unread input sits *)
Lemma erase_eq : forall s1 c1 r1 s2 c2 r2, erase (mkW s2 c2 r2) = erase (mkW s1 c1 r1) ->
  s2 = s1 /\ icset_input c2 (arr_of_list []) = icset_input c1 (arr_of_list [])
  /\ irset_have (irset_next r2 0) 0 = irset_have (irset_next r1 0) 0.
Proof. intros s1 c1 r1 s2 c2 r2 E. split; [exact (f_equal w_s E)|]. split; [exact (f_equal w_c E) | exact (f_equal w_r E)]. Qed.

Lemma mono_gs : forall {A} (f : inflate_state -> A), mono (gs f).
Proof.
  intros A f e w w2 x w' X H. unfold gs in *. injection H as <- <-. exists w2. split; [|exact X].
  destruct X as (E & _). rewrite (erase_s _ _ E). reflexivity.
Qed.

Lemma mono_gr : forall {A} (f : iregs -> A), (forall r, f (irset_have (irset_next r 0) 0) = f r) -> mono (gr f).
Proof.
  intros A f Hf e [s1 c1 r1] [s2 c2 r2] x w' X H. unfold gr in *. cbn [w_r] in *. injection H as <- <-.
  exists (mkW s2 c2 r2). split; [|exact X]. destruct X as (E & _).
  destruct (erase_eq s1 c1 r1 s2 c2 r2 E) as (_ & _ & Er). rewrite <- (Hf r2), <- (Hf r1), Er. reflexivity.
Qed.

Lemma mono_us : forall (f : inflate_state -> inflate_state), mono (us f).
Proof.
  intros f e [s1 c1 r1] [s2 c2 r2] x w' X H. unfold us in *. cbn [w_s] in *. injection H as <- <-.
  exists (wset_s (mkW s2 c2 r2) (f s2)). split; [reflexivity|].
  destruct X as (E & Er & H0 & H2). destruct (erase_eq s1 c1 r1 s2 c2 r2 E) as (-> & Ec & Erg).
  unfold xrel. split; [unfold erase; cbn [wset_s wset_c wset_r w_s w_c w_r]; rewrite Ec, Erg; reflexivity|].
  split; [exact Er|]. split; assumption.
Qed.

Lemma mono_ur : forall (f : iregs -> iregs),
  (forall r, ir_next (f r) = ir_next r) -> (forall r, ir_have (f r) = ir_have r) ->
  (forall r, irset_have (irset_next (f r) 0) 0 = f (irset_have (irset_next r 0) 0)) -> mono (ur f).
Proof.
  intros f Fn Fh Fe e [s1 c1 r1] [s2 c2 r2] x w' X H. unfold ur in *. cbn [w_r] in *. injection H as <- <-.
  exists (wset_r (mkW s2 c2 r2) (f r2)). split; [reflexivity|].
  destruct X as (E & Er & H0 & H2). destruct (erase_eq s1 c1 r1 s2 c2 r2 E) as (-> & Ec & Erg).
  unfold xrel. split; [unfold erase; cbn [wset_s wset_c wset_r w_s w_c w_r]; rewrite Ec, Fe, Fe, Erg; reflexivity|].
  unfold rest_in in *. cbn [wset_r w_r w_c] in *. rewrite !Fn, !Fh.
  split; [exact Er|]. split; assumption.
Qed.

Lemma mono_uc : forall (f : icall -> icall),
  (forall c, ic_input (f c) = ic_input c) ->
  (forall c, icset_input (f c) (arr_of_list []) = f (icset_input c (arr_of_list []))) -> mono (uc f).
Proof.
  intros f Fi Fe e [s1 c1 r1] [s2 c2 r2] x w' X H. unfold uc in *. cbn [w_c] in *. injection H as <- <-.
  exists (wset_c (mkW s2 c2 r2) (f c2)). split; [reflexivity|].
  destruct X as (E & Er & H0 & H2). destruct (erase_eq s1 c1 r1 s2 c2 r2 E) as (-> & Ec & Erg).
  unfold xrel. split; [unfold erase; cbn [wset_s wset_c wset_r w_s w_c w_r]; rewrite Fe, Fe, Ec, Erg; reflexivity|].
  unfold rest_in in *. cbn [wset_c w_r w_c] in *. rewrite !Fi.
  split; [exact Er|]. split; assumption.
Qed.

(** ** PULLBYTE and NEEDBITS *)
Lemma rest_in_pull1 : forall w, 0 < ir_have (w_r w) < 2 ^ 32 ->
  rest_in w = arr_get (ic_input (w_c w)) (ir_next (w_r w)) :: rest_in (pull1 w).
Proof.
  intros w H. unfold rest_in, pull1, arr_slice. cbn [w_c w_r wset_r ir_next ir_have].
  rewrite wrap32_id by lia.
  replace (Z.to_nat (ir_have (w_r w))) with (S (Z.to_nat (ir_have (w_r w) - 1))) by lia.
  reflexivity.
Qed.

Lemma pullbyte_pull1 : forall w, ir_have (w_r w) <> 0 -> PULLBYTE w = ARun tt (pull1 w).
Proof.
  intros w H. unfold PULLBYTE. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [contradiction|]. reflexivity.
Qed.

Lemma mono_PULLBYTE : mono PULLBYTE.
Proof.
  intros e w w2 x w' X H.
  pose proof (xrel_have e w w2 X) as Eh. pose proof (zlength_nonneg e) as Le.
  destruct X as (E & Er & H0 & H2).
  assert (Hh : ir_have (w_r w) <> 0).
  { intro Z0. unfold PULLBYTE in H. rewrite Z0 in H. cbn in H. discriminate H. }
  rewrite (pullbyte_pull1 w Hh) in H. injection H as <- <-.
  exists (pull1 w2). split; [apply pullbyte_pull1; lia|].
  pose proof (rest_in_pull1 w ltac:(lia)) as R1. pose proof (rest_in_pull1 w2 ltac:(lia)) as R2.
  rewrite R1, R2 in Er. cbn [app] in Er. injection Er as Eb Er'.
  unfold xrel. split; [apply erase_pull1; [exact E | exact Eb]|].
  split; [exact Er'|].
  unfold pull1. cbn [w_r wset_r ir_have]. rewrite !wrap32_id by lia. lia.
Qed.

Lemma mono_NEEDBITS_k : forall k n, mono (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply mono_ret|].
  apply mono_bind; [apply mono_gr; intros r; destruct r; reflexivity|].
  intros bits. apply mono_if; [apply mono_bind; [apply mono_PULLBYTE | intros _; apply IH] | apply mono_ret].
Qed.

Lemma mono_NEEDBITS : forall n, mono (NEEDBITS n).
Proof. intros n. apply mono_NEEDBITS_k. Qed.

Lemma mono_BITS : forall n, mono (BITS n).
Proof. intros n. apply mono_gr. intros r. destruct r; reflexivity. Qed.

Lemma mono_DROPBITS : forall n, mono (DROPBITS n).
Proof. intros n. apply mono_ur; intros r; destruct r; reflexivity. Qed.

Lemma mono_set_mode : forall m, mono (set_mode m).
Proof. intros m. apply mono_us. Qed.

Lemma mono_set_msg : forall m, mono (set_msg m).
Proof. intros m. apply mono_uc; intros c; destruct c; reflexivity. Qed.

Lemma mono_go_bad : forall m, mono (go_bad m).
Proof. intros m. apply mono_bind; [apply mono_set_msg | intros _; apply mono_set_mode]. Qed.

Lemma mono_ur_ret : forall rc, mono (ur (fun r => irset_ret r rc)).
Proof. intros rc. apply mono_ur; intros r; destruct r; reflexivity. Qed.
