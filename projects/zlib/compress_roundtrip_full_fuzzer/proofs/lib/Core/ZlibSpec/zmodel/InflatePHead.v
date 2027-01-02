(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* pc-inflate            (                           (A)): the plain model never reads or writes is_head, so
   HarnessFacts.inflate_p commutes with iset_head: the state part carries the head through, the return value and the
   window request are unchanged. Users: arm 20's postc on the head-erased state (UIc's SRNGq pins is_head = 0, and
   inflateGetHeader sets it), zi2_inflate's TWF, and InflateHmBridge's u32 exit fact.
   Proved by rewriting, never by one big conversion: a checksum update over a literal byte list (CRC2 / CRC4) commutes
   only by rewriting (the kernel otherwise evaluates icrc32_upd on symbolic bytes). *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Local Open Scope Z_scope.

(** the state with another header pointer *)
Definition whd (w : iw) (h : Z) : iw := mkW (iset_head (w_s w) h) (w_c w) (w_r w).

Definition amap {A} (f : iw -> iw) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (f w)
  | ALeave w => ALeave (f w)
  | ARet rc w => ARet rc (f w)
  end.

(** a head-oblivious action *)
Definition hob {A} (m : AM A) : Prop := forall w h, m (whd w h) = amap (fun w' => whd w' h) (m w).

(** ** iterZ / iterK_nat: extensional in the step, and related runs stay related *)
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall y, f y = g y) -> iterK_nat n f a = iterK_nat n g a.
Proof.
  intros A B n. induction n as [|n IH]; intros f g a E; [reflexivity|].
  cbn [iterK_nat]. rewrite E. destruct (g a); [apply IH; exact E| reflexivity].
Qed.
Lemma iterZ_ext : forall {A B} n (f g : A -> A + B) (d : A -> B) a, (forall y, f y = g y) -> iterZ n f d a = iterZ n g d a.
Proof. intros A B n f g d a E. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ f g a E). reflexivity. Qed.

Lemma iterK_nat_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  R a a' -> match iterK_nat n f a, iterK_nat n g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end.
Proof.
  intros A A' B B' R Q n. induction n as [|n IH]; intros f g a a' H Ra; cbn [iterK_nat]; [exact Ra|].
  pose proof (H a a' Ra) as Ha. destruct (f a), (g a'); try contradiction; [apply IH; assumption| exact Ha].
Qed.
Lemma iterZ_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B')
                         (d : A -> B) (d' : A' -> B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  (forall a a', R a a' -> Q (d a) (d' a')) -> R a a' -> Q (iterZ n f d a) (iterZ n g d' a').
Proof.
  intros A A' B B' R Q n f g d d' a a' H Hd Ra. rewrite !iterZ_nat.
  pose proof (iterK_nat_rel R Q (Z.to_nat n) f g a a' H Ra) as X.
  destruct (iterK_nat _ f a), (iterK_nat _ g a'); try contradiction; [apply Hd; exact X| exact X].
Qed.

(** ** inflate_fast reads the state through its tables, window and bit buffer: never the head *)
Lemma code_at_head : forall s h p i, code_at (iset_head s h) p i = code_at s p i.
Proof. intros s h [o| |] i; reflexivity. Qed.
Lemma dodist_head : forall k x s h here f, dodist k x (iset_head s h) here f = dodist k x s here f.
Proof.
  induction k as [|k IH]; intros x s h here f; [reflexivity|].
  cbn [dodist]. cbv zeta. rewrite ?code_at_head, ?IH. reflexivity.
Qed.
Lemma dolen_head : forall k x s h here f, dolen k x (iset_head s h) here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s h here f; [reflexivity|].
  cbn [dolen]. cbv zeta. rewrite ?code_at_head, ?dodist_head, ?IH. reflexivity.
Qed.
Lemma fast_trip_head : forall x s h f, fast_trip x (iset_head s h) f = fast_trip x s f.
Proof. intros x s h f. unfold fast_trip. cbv zeta. rewrite code_at_head, dolen_head. reflexivity. Qed.

Lemma hob_inflate_fast : forall w h, inflate_fast (whd w h) = whd (inflate_fast w) h.
Proof.
  intros [s c r] h. unfold inflate_fast, whd. cbn [w_s w_c w_r].
  erewrite iterZ_ext; [| intros y; rewrite fast_trip_head; reflexivity].
  destruct s. cbn [InflateState.iset_head InflateState.is_wsize InflateState.is_whave InflateState.is_wnext InflateState.is_window
                  InflateState.is_lenbits InflateState.is_distbits InflateState.is_sane InflateState.is_hold InflateState.is_bits].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

(** ** the step framework *)
Lemma hob_ret : forall {A} (a : A), hob (aret a).
Proof. intros A a w h. reflexivity. Qed.
Lemma hob_leave : forall {A}, hob (@aleave A).
Proof. intros A w h. reflexivity. Qed.
Lemma hob_return : forall {A} rc, hob (@areturn A rc).
Proof. intros A rc w h. reflexivity. Qed.
Lemma hob_bind : forall {A B} (m : AM A) (k : A -> AM B), hob m -> (forall a, hob (k a)) -> hob (abind m k).
Proof.
  intros A B m k Hm Hk w h. unfold abind. rewrite Hm.
  destruct (m w) as [a w'|w'|rc w']; cbn [amap]; [apply Hk| reflexivity| reflexivity].
Qed.
Lemma hob_if : forall {A} (b : bool) (m1 m2 : AM A), hob m1 -> hob m2 -> hob (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma hob_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s h, k (iset_head s h) = k s) -> (forall s, hob (k s)) -> hob (abind (gs (fun s => s)) k).
Proof. intros B k Hk Hs [s c r] h. unfold abind, gs. cbn [w_s whd]. rewrite Hk. exact (Hs s (mkW s c r) h). Qed.
Lemma hob_gs : forall {A} (f : inflate_state -> A), (forall s h, f (iset_head s h) = f s) -> hob (gs f).
Proof. intros A f Hf [s c r] h. unfold gs. cbn [w_s whd amap]. rewrite Hf. reflexivity. Qed.
Lemma hob_gr : forall {A} (f : iregs -> A), hob (gr f).
Proof. intros A f w h. reflexivity. Qed.
Lemma hob_ur : forall f, hob (ur f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma hob_uc : forall f, hob (uc f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma hob_us : forall f, (forall s h, f (iset_head s h) = iset_head (f s) h) -> hob (us f).
Proof. intros f Hf [s c r] h. unfold us, wset_s. cbn [w_s w_c w_r whd amap]. rewrite Hf. reflexivity. Qed.
Lemma hob_aget : forall {B} (k : iw -> AM B), (forall w h, k (whd w h) = k w) -> (forall w, hob (k w)) -> hob (abind aget k).
Proof. intros B k Hk Hw w h. unfold abind, aget. rewrite Hk. apply Hw. Qed.
Lemma hob_amodify : forall f, (forall w h, f (whd w h) = whd (f w) h) -> hob (amodify f).
Proof. intros f Hf w h. unfold amodify. cbn [amap]. rewrite Hf. reflexivity. Qed.
Lemma hob_PULLBYTE : hob PULLBYTE.
Proof. intros [s c r] h. unfold PULLBYTE. cbn [w_r w_c whd]. destruct (ir_have r =? 0); reflexivity. Qed.
Lemma hob_NEEDBITS_k : forall k n, hob (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply hob_ret|].
  apply hob_bind; [apply hob_gr| intros b; apply hob_if; [apply hob_bind; [apply hob_PULLBYTE| intros _; apply IH]| apply hob_ret]].
Qed.
Lemma hob_DECODE_k : forall k p idx need, hob (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply hob_bind; [apply hob_gr| intros hd; apply hob_gs; intros s h; apply code_at_head].
  - apply hob_bind; [apply hob_gr| intros hd]. apply hob_bind; [apply hob_gr| intros b].
    apply hob_bind; [apply hob_gs; intros s h; apply code_at_head| intros here].
    apply hob_if; [apply hob_ret| apply hob_bind; [apply hob_PULLBYTE| intros _; apply IH]].
Qed.
Lemma hob_crc_input : forall n, hob (crc_input n).
Proof. intros n [s c r] h. reflexivity. Qed.
Lemma hob_fast : hob (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. apply hob_amodify. intros w h. change (RESTORE (whd w h)) with (whd (RESTORE w) h). rewrite hob_inflate_fast. reflexivity. Qed.

(** a checksum update commutes by rewriting *)
Lemma is_check_head : forall s h, is_check (iset_head s h) = is_check s.
Proof. reflexivity. Qed.
Lemma check_head : forall s h v, iset_check (iset_head s h) v = iset_head (iset_check s v) h.
Proof. reflexivity. Qed.
Lemma is_window_head : forall s h, is_window (iset_head s h) = is_window s.
Proof. reflexivity. Qed.
Ltac us_comm_h := let s := fresh "s" in let h := fresh "h" in intros s h;
  first [(cbv beta; rewrite is_check_head, check_head; reflexivity)
        | reflexivity
        | (destruct s; cbn -[loopZ iterZ icrc32_upd iadler32_upd]; cbv beta zeta;
           repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end; reflexivity)].

Ltac hob_t := first [assumption | hob_t0]
with hob_t0 :=
  lazymatch goal with
  | |- hob (abind (gs (fun s => s)) _) => apply hob_gs_id; [intros ? ?; reflexivity| intros ?; hob_t]
  | |- hob (abind aget _) => apply hob_aget; [intros ? ?; reflexivity| intros ?; hob_t]
  | |- hob (abind _ _) => apply hob_bind; [hob_t| intros ?; hob_t]
  | |- hob (if _ then _ else _) => apply hob_if; hob_t
  | |- hob (match ?e with pair _ _ => _ end) => destruct e; hob_t
  | |- hob (match ?e with Some _ => _ | None => _ end) => destruct e; hob_t
  | |- hob (aret _) => apply hob_ret
  | |- hob aleave => apply hob_leave
  | |- hob (areturn _) => apply hob_return
  | |- hob (gr _) => apply hob_gr
  | |- hob (ur _) => apply hob_ur
  | |- hob (uc _) => apply hob_uc
  | |- hob (gs _) => apply hob_gs; intros ? ?; reflexivity
  | |- hob (us _) => apply hob_us; us_comm_h
  | |- hob PULLBYTE => apply hob_PULLBYTE
  | |- hob (NEEDBITS_k _ _) => apply hob_NEEDBITS_k
  | |- hob (DECODE_k _ _ _ _) => apply hob_DECODE_k
  | |- hob (crc_input _) => apply hob_crc_input
  | |- hob (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact hob_fast
  | |- hob (amodify RESTORE) => apply hob_amodify; intros ? ?; reflexivity
  | |- hob (fun w => _) => let h := fresh "h" in intros [? ? ?] h; cbv beta; unfold whd; cbn [w_s w_c w_r];
                            rewrite ?is_window_head;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            reflexivity
  | |- hob _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; hob_t
  | |- hob _ => progress cbv zeta; hob_t
  end.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma hob_lenlens_while1 : forall k, hob (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; hob_t. Qed.
  Lemma hob_lenlens_while2 : forall k, hob (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; hob_t. Qed.
  Lemma hob_codelens_body : hob codelens_body.
  Proof. unfold codelens_body. hob_t. Qed.
  Lemma hob_codelens_while : forall k, hob (codelens_while k).
  Proof. pose proof hob_codelens_body. induction k as [|k IH]; cbn [codelens_while]; hob_t. Qed.

  Lemma hob_dispatch : hob (dispatch iv flush).
  Proof.
    pose proof (hob_lenlens_while1 19) as W1. pose proof (hob_lenlens_while2 19) as W2.
    pose proof (hob_codelens_while 321) as W3.
    unfold dispatch. apply hob_gs_id; [intros ? ?; reflexivity| intros s]. cbv zeta.
    repeat apply hob_if.
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: hob_t.
  Qed.

  (** the loop: same fuel (the icall is untouched), and every step commutes *)
  Lemma inf_loop_head : forall w h,
    inf_loop iv flush (whd w h) = (fst (inf_loop iv flush w), whd (snd (inf_loop iv flush w)) h).
  Proof.
    intros w h. unfold inf_loop. change (w_c (whd w h)) with (w_c w).
    apply (iterZ_rel (fun x y => x = whd y h) (fun a b => a = (fst b, whd (snd b) h))); [| | reflexivity].
    - intros x y ->. cbv beta. rewrite hob_dispatch. destruct (dispatch iv flush y); reflexivity.
    - intros x y ->. reflexivity.
  Qed.
End Arms.

(* ======================================================================== *)
(** ** The leave and the call *)
(* ======================================================================== *)

(** the window fields through the window setters (uw_core's reads) *)
Section WinFields.
  Variables (s : inflate_state) (v : Z) (a : arr).
  Lemma wsize_wsize : is_wsize (iset_wsize s v) = v. Proof. reflexivity. Qed.
  Lemma wsize_whave : is_wsize (iset_whave s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_wnext : is_wsize (iset_wnext s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_window : is_wsize (iset_window s a) = is_wsize s. Proof. reflexivity. Qed.
  Lemma whave_wsize : is_whave (iset_wsize s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_whave : is_whave (iset_whave s v) = v. Proof. reflexivity. Qed.
  Lemma whave_wnext : is_whave (iset_wnext s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_window : is_whave (iset_window s a) = is_whave s. Proof. reflexivity. Qed.
  Lemma wnext_wsize : is_wnext (iset_wsize s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_whave : is_wnext (iset_whave s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_wnext : is_wnext (iset_wnext s v) = v. Proof. reflexivity. Qed.
  Lemma wnext_window : is_wnext (iset_window s a) = is_wnext s. Proof. reflexivity. Qed.
  Lemma window_wsize : is_window (iset_wsize s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_whave : is_window (iset_whave s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_wnext : is_window (iset_wnext s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_window : is_window (iset_window s a) = a. Proof. reflexivity. Qed.
  Lemma wbits_wsize : is_wbits (iset_wsize s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_whave : is_wbits (iset_whave s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_wnext : is_wbits (iset_wnext s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_window : is_wbits (iset_window s a) = is_wbits s. Proof. reflexivity. Qed.
End WinFields.

(** iset_head moves out of the other setters, and the other fields read through it *)
Section HeadFields.
  Variables (s : inflate_state) (h v : Z) (a : arr).
  Lemma wsize_head : iset_wsize (iset_head s h) v = iset_head (iset_wsize s v) h. Proof. reflexivity. Qed.
  Lemma whave_head : iset_whave (iset_head s h) v = iset_head (iset_whave s v) h. Proof. reflexivity. Qed.
  Lemma wnext_head : iset_wnext (iset_head s h) v = iset_head (iset_wnext s v) h. Proof. reflexivity. Qed.
  Lemma window_head : iset_window (iset_head s h) a = iset_head (iset_window s a) h. Proof. reflexivity. Qed.
  Lemma total_head : iset_total (iset_head s h) v = iset_head (iset_total s v) h. Proof. reflexivity. Qed.
  Lemma mode_head : iset_mode (iset_head s h) v = iset_head (iset_mode s v) h. Proof. reflexivity. Qed.
  Lemma hold_head : iset_hold (iset_head s h) v = iset_head (iset_hold s v) h. Proof. reflexivity. Qed.
  Lemma bits_head : iset_bits (iset_head s h) v = iset_head (iset_bits s v) h. Proof. reflexivity. Qed.
  Lemma is_wsize_head : is_wsize (iset_head s h) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_head : is_whave (iset_head s h) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_head : is_wnext (iset_head s h) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_wbits_head : is_wbits (iset_head s h) = is_wbits s. Proof. reflexivity. Qed.
  Lemma is_window_blk_head : is_window_blk (iset_head s h) = is_window_blk s. Proof. reflexivity. Qed.
  Lemma is_total_head : is_total (iset_head s h) = is_total s. Proof. reflexivity. Qed.
  Lemma is_wrap_head : is_wrap (iset_head s h) = is_wrap s. Proof. reflexivity. Qed.
  Lemma is_bits_head : is_bits (iset_head s h) = is_bits s. Proof. reflexivity. Qed.
  Lemma is_last_head : is_last (iset_head s h) = is_last s. Proof. reflexivity. Qed.
  Lemma is_mode_head : is_mode (iset_head s h) = is_mode s. Proof. reflexivity. Qed.
  Lemma ucb_head : UPDATE_CHECK_bytes (iset_head s h) = UPDATE_CHECK_bytes s. Proof. reflexivity. Qed.
  Lemma leave_need_head : forall flush c r, leave_need flush (iset_head s h) c r = leave_need flush s c r.
  Proof. reflexivity. Qed.
  Lemma uw_fresh_head : forall b g, uw_fresh (iset_head s h) b g = iset_head (uw_fresh s b g) h.
  Proof. reflexivity. Qed.
End HeadFields.
#[local] Hint Rewrite wsize_head whave_head wnext_head window_head total_head mode_head hold_head bits_head check_head
  is_wsize_head is_whave_head is_wnext_head is_window_head is_wbits_head is_window_blk_head is_total_head is_wrap_head
  is_check_head is_bits_head is_last_head is_mode_head ucb_head leave_need_head uw_fresh_head
  wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window wnext_wsize
  wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize wbits_whave
  wbits_wnext wbits_window : headdb.

Lemma uw_core_head : forall s h src e cp, uw_core (iset_head s h) src e cp = iset_head (uw_core s src e cp) h.
Proof.
  intros s h src e cp. set (f := fun s0 => iset_head s0 h). change (uw_core (f s) src e cp = f (uw_core s src e cp)).
  cbv beta delta [uw_core]. LetStep.lock_step f f ltac:(reflexivity).
Qed.
#[local] Hint Rewrite uw_core_head : headdb.

Lemma leave_tail_head : forall flush s h c r,
  leave_tail flush (iset_head s h) c r = (iset_head (fst (leave_tail flush s c r)) h, snd (leave_tail flush s c r)).
Proof.
  intros flush s h c r. unfold leave_tail. cbv zeta. autorewrite with headdb.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; autorewrite with headdb; reflexivity.
Qed.

Lemma inf_leave_p_head : forall ans flush w h,
  inf_leave_p ans flush (whd w h) = let '((s', z), a) := inf_leave_p ans flush w in ((iset_head s' h, z), a).
Proof.
  intros ans flush [s c r] h. unfold inf_leave_p, whd, RESTORE. cbn [w_s w_c w_r]. cbv zeta. autorewrite with headdb.
  destruct (leave_need flush _ _ _); [| rewrite leave_tail_head; destruct (leave_tail _ _ _ _); reflexivity].
  destruct (is_window_blk _); [rewrite leave_tail_head; destruct (leave_tail _ _ _ _); reflexivity|].
  destruct ans as [[b g]|]; autorewrite with headdb; [rewrite leave_tail_head; destruct (leave_tail _ _ _ _)|]; reflexivity.
Qed.

(** the call: the entry state, then the loop, then the leave *)
Definition sent (s : inflate_state) : inflate_state := if is_mode s =? TYPE then iset_mode s TYPEDO else s.
Definition wentry (s : inflate_state) (c : icall) : iw :=
  let w := LOAD (mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma inflate_p_entry : forall iv ans s zc flush, inflateStateCheck s = false ->
  inflate_p iv ans s zc flush =
    let '(stop, w) := inf_loop iv flush (wentry (sent s) (icall_of_zcall zc)) in
    match stop with SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None) | SLeave => inf_leave_p ans flush w end.
Proof. intros iv ans s zc flush Hc. unfold inflate_p. rewrite Hc. reflexivity. Qed.

Lemma sent_head : forall s h, sent (iset_head s h) = iset_head (sent s) h.
Proof. intros s h. unfold sent. rewrite is_mode_head. destruct (is_mode s =? TYPE); reflexivity. Qed.
Lemma wentry_head : forall s h c, wentry (iset_head s h) c = whd (wentry s c) h.
Proof. reflexivity. Qed.

Theorem inflate_p_head : forall iv ans s zc flush h,
  inflate_p iv ans (iset_head s h) zc flush = let '((s', z), a) := inflate_p iv ans s zc flush in ((iset_head s' h, z), a).
Proof.
  intros iv ans s zc flush h. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. change (inflateStateCheck (iset_head s h)) with (inflateStateCheck s). rewrite Hc. reflexivity.
  - rewrite (inflate_p_entry iv ans (iset_head s h) zc flush) by exact Hc. rewrite (inflate_p_entry iv ans s zc flush Hc).
    rewrite sent_head, wentry_head, inf_loop_head.
    destruct (inf_loop iv flush (wentry (sent s) (icall_of_zcall zc))) as [[|rc] w]; cbn [fst snd];
      [rewrite inf_leave_p_head; reflexivity| reflexivity].
Qed.

(** the loop's exit, from the head-erased call entry *)
Lemma inf_loop_entry_head : forall iv flush s h c,
  inf_loop iv flush (wentry (sent (iset_head s h)) c)
  = (fst (inf_loop iv flush (wentry (sent s) c)), whd (snd (inf_loop iv flush (wentry (sent s) c))) h).
Proof. intros iv flush s h c. rewrite sent_head, wentry_head. apply inf_loop_head. Qed.
