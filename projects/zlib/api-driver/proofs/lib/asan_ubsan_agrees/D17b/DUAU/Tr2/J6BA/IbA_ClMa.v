(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_ClMp.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_ClM (       ): CODELENS's model pieces (no machine). codelens_body is DECODE1 then cl_rest; the decode
   needs at most one byte (a code of at most 7 bits), and so does each repeat's NEEDBITS (here.bits + 2 / 3 / 7 with
   bits >= here.bits); the repeat's fill (lens_repeat) as a recursive fill. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClM.
Local Open Scope am_scope.

(** what codelens_body does once it has here *)
Definition cl_need (here : Z) : AM (option (Z * Z)) :=
  if code_val here =? 16 then
    NEEDBITS (code_bits here + 2) ;;
    DROPBITS (code_bits here) ;;
    do s <- gs (fun s => s) ;
    if is_have s =? 0 then go_bad MSG_invalid_bit_length_repeat ;; aret None
    else
      let len := arr_get (is_lens s) (is_have s - 1) in
      do b <- BITS 2 ;
      DROPBITS 2 ;;
      aret (Some (len, 3 + b))
  else if code_val here =? 17 then
    NEEDBITS (code_bits here + 3) ;;
    DROPBITS (code_bits here) ;;
    do b <- BITS 3 ;
    DROPBITS 3 ;;
    aret (Some (0, 3 + b))
  else
    NEEDBITS (code_bits here + 7) ;;
    DROPBITS (code_bits here) ;;
    do b <- BITS 7 ;
    DROPBITS 7 ;;
    aret (Some (0, 11 + b)).

Definition cl_end (lc : option (Z * Z)) : AM bool :=
  match lc with
  | None => aret false
  | Some (len, copy) =>
      do s <- gs (fun s => s) ;
      if is_nlen s + is_ndist s <? is_have s + copy
      then go_bad MSG_invalid_bit_length_repeat ;; aret false
      else lens_repeat copy len ;; aret true
  end.

Definition cl_rest (here : Z) : AM bool :=
  if code_val here <? 16 then
    DROPBITS (code_bits here) ;;
    do s <- gs (fun s => s) ;
    set_lens (is_have s) (code_val here) ;;
    us (fun s => iset_have s (wrap32 (is_have s + 1))) ;;
    aret true
  else abind (cl_need here) cl_end.

Lemma codelens_body_eq : forall w,
  codelens_body w = abind (DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w))) cl_rest w.
Proof. intros w. reflexivity. Qed.

(** ** the decode: here at once, after one byte, or a leave with nothing taken *)
Lemma dec_step : forall (k : nat) (p : codeptr) (idx need : Z -> Z) (w : iw),
  DECODE_k (S k) p idx need w =
  (if need (code_at (w_s w) p (idx (ir_hold (w_r w)))) <=? ir_bits (w_r w)
   then aret (code_at (w_s w) p (idx (ir_hold (w_r w))))
   else abind PULLBYTE (fun _ => DECODE_k k p idx need)) w.
Proof. intros. reflexivity. Qed.

Lemma dec_hit : forall (k : nat) (p : codeptr) (n : Z) (w : iw),
  code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) n)) <= ir_bits (w_r w) ->
  DECODE_k (S k) p (fun h => BITSv h n) code_bits w = ARun (code_at (w_s w) p (BITSv (ir_hold (w_r w)) n)) w.
Proof.
  intros k p n w H. cbn [DECODE_k]. cbv beta iota delta [abind HOLD gr gs aret].
  rewrite (proj2 (Z.leb_le _ _) H). reflexivity.
Qed.

Lemma dec_leave : forall (k : nat) (p : codeptr) (n : Z) (w : iw),
  ir_bits (w_r w) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) n)) -> ir_have (w_r w) = 0 ->
  DECODE_k (S k) p (fun h => BITSv h n) code_bits w = ALeave w.
Proof.
  intros k p n w H H0. cbn [DECODE_k]. cbv beta iota delta [abind HOLD gr gs aret].
  rewrite (proj2 (Z.leb_gt _ _) H). unfold PULLBYTE. rewrite H0. reflexivity.
Qed.

Lemma dec_pull : forall (k : nat) (p : codeptr) (n : Z) (w : iw),
  ir_bits (w_r w) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) n)) -> ir_have (w_r w) <> 0 ->
  code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r (pull1 w))) n)) <= ir_bits (w_r (pull1 w)) ->
  DECODE_k (S (S k)) p (fun h => BITSv h n) code_bits w
  = ARun (code_at (w_s w) p (BITSv (ir_hold (w_r (pull1 w))) n)) (pull1 w).
Proof.
  intros k p n w H H1 H2. rewrite dec_step. rewrite (proj2 (Z.leb_gt _ _) H).
  unfold abind at 1. rewrite (pullbyte_pull1 w H1).
  assert (E : DECODE_k (S k) p (fun h => BITSv h n) code_bits (pull1 w)
              = ARun (code_at (w_s (pull1 w)) p (BITSv (ir_hold (w_r (pull1 w))) n)) (pull1 w))
    by (apply dec_hit; exact H2).
  rewrite E. reflexivity.
Qed.

(** ** NEEDBITS(n) with at most one byte *)
Lemma nb_pull : forall (k : nat) (n : Z) (w : iw),
  ir_bits (w_r w) < n -> ir_have (w_r w) <> 0 -> n <= ir_bits (w_r (pull1 w)) ->
  NEEDBITS_k (S k) n w = ARun tt (pull1 w).
Proof.
  intros k n w H H1 H2. rewrite (needbits_k_pull k n w H H1). apply needbits_k_done. exact H2.
Qed.
Lemma nb_leave : forall (k : nat) (n : Z) (w : iw),
  ir_bits (w_r w) < n -> ir_have (w_r w) = 0 -> NEEDBITS_k (S k) n w = ALeave w.
Proof.
  intros k n w H H0. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  rewrite (proj2 (Z.ltb_lt _ _) H). unfold PULLBYTE. rewrite H0. reflexivity.
Qed.

(** ** the rest's states *)
Definition dropw (n : Z) (w : iw) : iw :=
  wset_r w (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) n)) (wrap32 (ir_bits (w_r w) - n))).

(** a length below 16: DROPBITS(here.bits), lens[have] = val, have + 1 *)
Definition litw (here : Z) (w : iw) : iw :=
  let w1 := dropw (code_bits here) w in
  wset_s w1 (iset_have (iset_lens (w_s w1) (arr_set (is_lens (w_s w1)) (is_have (w_s w1)) (wrap16 (code_val here))))
                       (wrap32 (is_have (w_s w1) + 1))).
Lemma rest_lit : forall here w, code_val here < 16 -> cl_rest here w = ARun true (litw here w).
Proof. intros here w H. unfold cl_rest. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.

Lemma rest_rep : forall here w, 16 <= code_val here -> cl_rest here w = abind (cl_need here) cl_end w.
Proof. intros here w H. unfold cl_rest. rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity. Qed.

(** a repeat after its NEEDBITS: DROPBITS(here.bits), BITS(n), DROPBITS(n) *)
Definition rep_w (here n : Z) (w : iw) : iw := dropw n (dropw (code_bits here) w).
Definition rep_b (here n : Z) (w : iw) : Z := BITSv (ir_hold (w_r (dropw (code_bits here) w))) n.
Definition badw (w : iw) : iw :=
  wset_s (wset_c w (icset_msg (w_c w) MSG_invalid_bit_length_repeat)) (iset_mode (w_s w) BAD).

Lemma need17 : forall here w w2, code_val here = 17 -> NEEDBITS (code_bits here + 3) w = ARun tt w2 ->
  cl_need here w = ARun (Some (0, 3 + rep_b here 3 w2)) (rep_w here 3 w2).
Proof.
  intros here w w2 Hv HN. unfold cl_need. rewrite Hv. cbn [Z.eqb Pos.eqb].
  unfold abind at 1. rewrite HN. reflexivity.
Qed.
Lemma need18 : forall here w w2, 18 <= code_val here -> NEEDBITS (code_bits here + 7) w = ARun tt w2 ->
  cl_need here w = ARun (Some (0, 11 + rep_b here 7 w2)) (rep_w here 7 w2).
Proof.
  intros here w w2 Hv HN. unfold cl_need.
  rewrite (proj2 (Z.eqb_neq (code_val here) 16)) by lia. rewrite (proj2 (Z.eqb_neq (code_val here) 17)) by lia.
  unfold abind at 1. rewrite HN. reflexivity.
Qed.
Lemma need16 : forall here w w2, code_val here = 16 -> NEEDBITS (code_bits here + 2) w = ARun tt w2 ->
  is_have (w_s w2) <> 0 ->
  cl_need here w = ARun (Some (arr_get (is_lens (w_s w2)) (is_have (w_s w2) - 1), 3 + rep_b here 2 w2))
                        (rep_w here 2 w2).
Proof.
  intros here w w2 Hv HN Hh. unfold cl_need. rewrite Hv. cbn [Z.eqb Pos.eqb].
  unfold abind at 1. rewrite HN. destruct w2 as [s2 c2 r2]. cbn [w_s] in Hh |- *.
  cbv beta iota delta [abind DROPBITS ur gs wset_r w_s w_c w_r].
  rewrite (proj2 (Z.eqb_neq _ _) Hh). reflexivity.
Qed.
Lemma need16_bad : forall here w w2, code_val here = 16 -> NEEDBITS (code_bits here + 2) w = ARun tt w2 ->
  is_have (w_s w2) = 0 -> cl_need here w = ARun None (badw (dropw (code_bits here) w2)).
Proof.
  intros here w w2 Hv HN Hh. unfold cl_need. rewrite Hv. cbn [Z.eqb Pos.eqb].
  unfold abind at 1. rewrite HN. destruct w2 as [s2 c2 r2]. cbn [w_s] in Hh |- *.
  cbv beta iota delta [abind DROPBITS ur gs wset_r w_s w_c w_r].
  rewrite Hh. reflexivity.
Qed.
Lemma need_leave : forall here w wl, 16 <= code_val here ->
  NEEDBITS (code_bits here + (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7)) w = ALeave wl ->
  cl_need here w = ALeave wl.
Proof.
  intros here w wl Hv HN. unfold cl_need.
  destruct (code_val here =? 16); [|destruct (code_val here =? 17)]; unfold abind at 1; rewrite HN; reflexivity.
Qed.

(** ** the repeat's end *)
Definition rep_fillf (copy len : Z) (s : inflate_state) : inflate_state :=
  let '(lens, have, _) :=
    loopZ copy
      (fun st : arr * Z * Z => let '(lens, have, copy) := st in
         if negb (copy =? 0) then
           (true, (arr_set lens have (wrap16 len), wrap32 (have + 1), wrap32 (copy - 1)))
         else (false, (lens, have, copy)))
      (is_lens s, is_have s, copy) in
  iset_have (iset_lens s lens) have.

Lemma end_none : forall w, cl_end None w = ARun false w.
Proof. reflexivity. Qed.
Lemma end_bad : forall len copy w, is_nlen (w_s w) + is_ndist (w_s w) < is_have (w_s w) + copy ->
  cl_end (Some (len, copy)) w = ARun false (badw w).
Proof.
  intros len copy w H. unfold cl_end. cbv beta iota delta [abind gs]. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity.
Qed.
Lemma end_ok : forall len copy w, is_have (w_s w) + copy <= is_nlen (w_s w) + is_ndist (w_s w) ->
  cl_end (Some (len, copy)) w = ARun true (wset_s w (rep_fillf copy len (w_s w))).
Proof.
  intros len copy w H. unfold cl_end. cbv beta iota delta [abind gs]. rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

(** lens_repeat as a fill *)
Fixpoint fillL (L : arr) (h : Z) (c : nat) (v : Z) : arr :=
  match c with O => L | S c' => fillL (arr_set L h (wrap16 v)) (h + 1) c' v end.

Definition fstep (v : Z) (st : arr * Z * Z) : bool * (arr * Z * Z) :=
  let '(lens, have, copy) := st in
  if negb (copy =? 0) then (true, (arr_set lens have (wrap16 v), wrap32 (have + 1), wrap32 (copy - 1)))
  else (false, (lens, have, copy)).

Lemma loop_fill : forall (c : nat) (L : arr) (h v : Z), 0 <= h -> h + Z.of_nat c < 2 ^ 31 ->
  loopZ (Z.of_nat c) (fstep v) (L, h, Z.of_nat c) = (fillL L h c v, h + Z.of_nat c, 0).
Proof.
  induction c as [|c IH]; intros L h v Hh Hc.
  - cbn [fillL]. rewrite loopZ_le0 by lia. f_equal. f_equal. lia.
  - rewrite loopZ_step by lia.
    assert (Fs : fstep v (L, h, Z.of_nat (S c))
                 = (true, (arr_set L h (wrap16 v), wrap32 (h + 1), wrap32 (Z.of_nat (S c) - 1)))).
    { unfold fstep. rewrite (proj2 (Z.eqb_neq (Z.of_nat (S c)) 0)) by lia. reflexivity. }
    rewrite Fs. cbv beta iota zeta.
    rewrite (wrap32_id (h + 1)) by lia. rewrite (wrap32_id (Z.of_nat (S c) - 1)) by lia.
    replace (Z.of_nat (S c) - 1) with (Z.of_nat c) by lia.
    rewrite IH by lia. cbn [fillL]. f_equal. f_equal. lia.
Qed.

Lemma rep_fillf_eq : forall copy len s, 0 <= copy -> 0 <= is_have s -> is_have s + copy < 2 ^ 31 ->
  rep_fillf copy len s = iset_have (iset_lens s (fillL (is_lens s) (is_have s) (Z.to_nat copy) len)) (is_have s + copy).
Proof.
  intros copy len s Hc Hh Hb. unfold rep_fillf. fold (fstep len).
  destruct (Z_of_nat_complete copy Hc) as [n ->]. rewrite Nat2Z.id.
  rewrite loop_fill by lia. reflexivity.
Qed.
End ClM.
