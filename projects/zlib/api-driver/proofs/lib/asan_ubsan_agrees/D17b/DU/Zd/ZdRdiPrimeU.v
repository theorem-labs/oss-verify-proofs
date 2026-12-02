(*              (Part D, RDI partial un-hold:          ,                    ), DRAFT until srep_def r16 is cut:
   deflatePrime and the drafted RDI. The call writes bi_buf, bi_valid, pending and pending_buf (its loop's bit puts and
   _tr_flush_bits) and nothing else (FRAME: every other field equal, stated over fields, never over the RDI's text).
   Model-level, image free. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdPrimeU.   (* its loop lemmas (dp_step, flush_inv, dp_second) *)
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Lemma prime_cases : forall s bits value s' rc, deflatePrime_m s bits value = (s', rc) ->
  (deflateStateCheck s = false /\ 0 <= bits <= 16 /\ ds_pending_out s + Z.shiftr (Buf_size + 7) 3 <= ds_lit_bufsize s
   /\ rc = Z_OK /\ s' = deflatePrime_loop 20 s bits value)
  \/ (rc <> Z_OK /\ s' = s).
Proof.
  intros s bits value s' rc E. unfold deflatePrime_m in E.
  destruct (deflateStateCheck s) eqn:C; [injection E as <- <-; right; split; [discriminate| reflexivity]|].
  (* pair_equal_spec, not injection: injection would reduce deflatePrime_loop's 20 unrolled trips *)
  destruct (bits <? 0) eqn:B1; cbn [orb] in E;
    [apply pair_equal_spec in E as [<- <-]; right; split; [discriminate| reflexivity]|].
  destruct (16 <? bits) eqn:B2; cbn [orb] in E;
    [apply pair_equal_spec in E as [<- <-]; right; split; [discriminate| reflexivity]|].
  destruct (ds_lit_bufsize s <? ds_pending_out s + Z.shiftr (Buf_size + 7) 3) eqn:B3; cbn [orb] in E;
    [apply pair_equal_spec in E as [<- <-]; right; split; [discriminate| reflexivity]|].
  apply pair_equal_spec in E as [<- <-]. left. apply Z.ltb_ge in B1, B2, B3.
  split; [reflexivity|]. split; [lia|]. split; [lia|]. split; reflexivity.
Qed.

(** FRAME: the state with the four fields the call writes zeroed *)
Definition prime_rest (s : deflate_state) : deflate_state :=
  set_pending_buf (set_pending (set_bi_valid (set_bi_buf s 0) 0) 0) (arr_make 0 0).

Lemma prime_rest_put_byte : forall s c, prime_rest (put_byte s c) = prime_rest s.
Proof. intros [] c. reflexivity. Qed.

Lemma prime_rest_bits : forall s b v, prime_rest (set_bi_valid (set_bi_buf s b) v) = prime_rest s.
Proof. intros [] b v. reflexivity. Qed.

Lemma prime_rest_flush : forall s, prime_rest (tr_flush_bits s) = prime_rest s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short. cbv zeta.
  destruct (ds_bi_valid s =? 16).
  - rewrite prime_rest_bits, !prime_rest_put_byte. reflexivity.
  - destruct (8 <=? ds_bi_valid s); [| reflexivity].
    rewrite prime_rest_bits, prime_rest_put_byte. reflexivity.
Qed.

Lemma prime_rest_loop : forall fuel s bits value, prime_rest (deflatePrime_loop fuel s bits value) = prime_rest s.
Proof.
  induction fuel as [|f IH]; intros s bits value; [reflexivity|].
  cbn [deflatePrime_loop]. cbv zeta.
  set (s1 := tr_flush_bits (set_bi_valid (set_bi_buf s _) _)).
  assert (E1 : prime_rest s1 = prime_rest s) by (unfold s1; rewrite prime_rest_flush; apply prime_rest_bits).
  destruct (_ =? 0); [exact E1| rewrite IH; exact E1].
Qed.

Corollary prime_frame : forall s bits value s' rc, deflatePrime_m s bits value = (s', rc) -> prime_rest s' = prime_rest s.
Proof.
  intros s bits value s' rc E. destruct (prime_cases s bits value s' rc E) as [(_ & _ & _ & _ & ->)|(_ & ->)];
    [apply prime_rest_loop| reflexivity].
Qed.

(** *** the written fields. The loop is at most two trips (ZdPrimeU.dp_second): the bit buffer stays a u16 with at
    most 16 bits, and each trip's _tr_flush_bits adds at most two bytes (ZdPrimeU.flush_inv) *)
Lemma prime_step_post : forall s bits value, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2^16 -> 0 <= bits ->
  let s' := ZdPrimeU.dp_step s bits value in
  0 <= ds_bi_valid s' <= 16 /\ 0 <= ds_bi_buf s' < 2^16 /\ ds_pending s <= ds_pending s' <= ds_pending s + 2
  /\ (ds_bi_valid s + ZdPrimeU.dp_put s bits = 16 -> ds_bi_valid s' = 0).
Proof.
  intros s bits value BV BB B0 s'. unfold s', ZdPrimeU.dp_step.
  destruct (ZdPrimeU.dp_put_range s bits BV B0) as (PR1 & PR2). unfold Buf_size in PR1.
  assert (BVM : 0 <= ds_bi_valid (ZdPrimeU.dp_mid s bits value) <= 16)
    by (cbn [ds_bi_valid ZdPrimeU.dp_mid set_bi_valid]; lia).
  assert (BBM : 0 <= ds_bi_buf (ZdPrimeU.dp_mid s bits value) < 2^16).
  { cbn [ds_bi_buf ZdPrimeU.dp_mid set_bi_valid set_bi_buf]. apply ZdPrimeU.lor16; [lia|].
    unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  destruct (ZdPrimeU.flush_inv (ZdPrimeU.dp_mid s bits value) BVM BBM)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
        & F28 & F29 & F30 & F31 & _).
  cbn [ds_pending ds_bi_valid ZdPrimeU.dp_mid set_bi_valid set_bi_buf] in F28, F30.
  split; [exact F29|]. split; [exact F31|]. split; [exact F28| exact F30].
Qed.

Lemma prime_loop_post : forall s bits value, 0 <= bits <= 16 -> 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2^16 ->
  let s' := deflatePrime_loop 20 s bits value in
  0 <= ds_bi_valid s' <= 16 /\ 0 <= ds_bi_buf s' < 2^16 /\ ds_pending s <= ds_pending s' <= ds_pending s + 4.
Proof.
  intros s bits value BR BV BB s'. unfold s'. rewrite ZdPrimeU.dp_loop_S.
  destruct (prime_step_post s bits value BV BB ltac:(lia)) as (V1 & B1 & P1 & Z1).
  destruct (Z.eqb_spec (bits - ZdPrimeU.dp_put s bits) 0) as [E|NE]; [split; [exact V1|]; split; [exact B1| lia]|].
  destruct (ZdPrimeU.dp_second s bits value BV BR NE) as (F16 & SEC).
  specialize (SEC (Z1 F16)) as (R0 & R1). rewrite ZdPrimeU.dp_loop_S, R1, Z.eqb_refl.
  destruct (prime_step_post (ZdPrimeU.dp_step s bits value) (bits - ZdPrimeU.dp_put s bits)
              (Z.shiftr value (ZdPrimeU.dp_put s bits)) V1 B1 ltac:(lia)) as (V2 & B2 & P2 & _).
  split; [exact V2|]. split; [exact B2| lia].
Qed.

(** cty (the arrays' cell ranges) across the loop *)
Lemma prime_cty : forall fuel s bits value, DeflateInvKeep.cty s -> DeflateInvKeep.cty (deflatePrime_loop fuel s bits value).
Proof.
  induction fuel as [|f IH]; intros s bits value C; [exact C|].
  rewrite ZdPrimeU.dp_loop_S. unfold ZdPrimeU.dp_step, ZdPrimeU.dp_mid.
  assert (C1 : DeflateInvKeep.cty (tr_flush_bits (set_bi_valid (set_bi_buf s (Z.lor (ds_bi_buf s)
                  (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 (ZdPrimeU.dp_put s bits) - 1)) (ds_bi_valid s)))))
                  (ds_bi_valid s + ZdPrimeU.dp_put s bits))))
    by (apply DeflateInvKeep.cty_tr_flush_bits, DeflateInvKeep.cty_set_bi_valid, DeflateInvKeep.cty_set_bi_buf; exact C).
  destruct (_ =? 0); [exact C1| apply IH; exact C1].
Qed.
