(*         2026-11-02 (HNE-2 plain P5, granted window; image-free): a call that asks for a window (its run at ans None
   returns Some n) and then gets one (ans Some (b, g)) asks for the same n and leaves a window of length n: the leave
   makes a fresh window of 1 << wbits bytes (uw_fresh), uw_core and leave_tail keep its length, and the ask is
   mul32 (shl32 1 wbits) 1, which is shl32 1 wbits. gzio's post needs it: malloc's block (pw, n) is the model's new
   iblocks row. NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  HarnessFacts InflatePHead InflateCall InflateWbFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateLeave InflateWinLenR.
Local Open Scope Z_scope.

Lemma mul32_shl32 : forall k, mul32 (shl32 1 k) 1 = shl32 1 k.
Proof.
  intros k. unfold mul32, shl32, wrap32. rewrite Z.mul_1_r. rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Theorem inflate_p_wl_some : forall iv b g s zc flush n,
  snd (inflate_p iv None s zc flush) = Some n ->
  arr_len (is_window (fst (fst (inflate_p iv (Some (b, g)) s zc flush)))) = n
  /\ snd (inflate_p iv (Some (b, g)) s zc flush) = Some n.
Proof.
  intros iv b g s zc flush n H. destruct (inflateStateCheck s) eqn:Hc.
  { unfold inflate_p in H. rewrite Hc in H. discriminate H. }
  rewrite (inflate_p_entry iv None s zc flush Hc) in H. rewrite (inflate_p_entry iv (Some (b, g)) s zc flush Hc).
  destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd] in H |- *; [| discriminate H].
  unfold inf_leave_p in H |- *. rewrite RESTORE_eq in H |- *. cbn [w_s w_c w_r] in H |- *.
  set (sR := iset_bits (iset_hold s' (ir_hold r')) (ir_bits r')) in *.
  destruct (leave_need flush sR (cRest c' r') r'); [| cbn [snd] in H; discriminate H].
  destruct (is_window_blk sR) eqn:EW; cbn [snd] in H; [discriminate H|].
  injection H as <-. cbn [fst snd]. split; [| reflexivity].
  rewrite InflateCall.leave_tail_fstW. cbv zeta. rewrite mul32_shl32.
  destruct (_ && _); cbwl; rewrite uw_core_len; unfold uw_fresh; cbwl; reflexivity.
Qed.

(** the output a leaving call returns is the loop's put, whatever the answer *)
Theorem inflate_p_out_len : forall iv ans s zc flush sx cx rx,
  inflateStateCheck s = false ->
  inf_loop iv flush (InflateInvApi.W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx) ->
  zlength (zr_output (snd (fst (inflate_p iv ans s zc flush)))) = Z.max 0 (ir_put rx).
Proof.
  intros iv ans s zc flush sx cx rx Hc EQL.
  rewrite (InflateCall.inflate_p_W1M iv ans s zc flush Hc), EQL. cbv beta iota.
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  set (sR := iset_bits (iset_hold sx (ir_hold rx)) (ir_bits rx)).
  assert (KT : forall t c' r', ic_next_out c' = ir_put rx ->
            zlength (zr_output (snd (leave_tail flush t c' r'))) = Z.max 0 (ir_put rx)).
  { intros t c' r' E. unfold leave_tail. cbv zeta. destruct (_ && _); cbn [snd zr_output zret_of_icall];
      rewrite arr_slice_length; cbn [ic_next_out icset_data_type icset_adler icset_total_out icset_total_in];
      rewrite E; reflexivity. }
  assert (EN : ic_next_out (cRest cx rx) = ir_put rx) by reflexivity.
  destruct (leave_need flush sR (cRest cx rx) rx); [destruct (is_window_blk sR) |]; cbn [fst snd].
  - apply KT. exact EN.
  - destruct ans as [[b g]|]; cbn [fst snd]; [apply KT; exact EN|].
    cbn [zr_output zret_of_icall]. rewrite arr_slice_length, EN. reflexivity.
  - apply KT. exact EN.
Qed.

(** an ask is a uInt *)
Theorem inflate_p_ask_range : forall iv ans s zc flush n, snd (inflate_p iv ans s zc flush) = Some n -> 0 <= n < 2 ^ 32.
Proof.
  intros iv ans s zc flush n H. destruct (inflateStateCheck s) eqn:Hc.
  { unfold inflate_p in H. rewrite Hc in H. discriminate H. }
  rewrite (inflate_p_entry iv ans s zc flush Hc) in H.
  destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd] in H; [| discriminate H].
  unfold inf_leave_p in H. rewrite RESTORE_eq in H. cbn [w_s w_c w_r] in H.
  destruct (leave_need _ _ _ _); [| cbn [snd] in H; discriminate H].
  destruct (is_window_blk _); cbn [snd] in H; [discriminate H|].
  destruct ans as [[b g]|]; injection H as <-; unfold mul32, wrap32; change 4294967295 with (Z.ones 32);
    rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia.
Qed.
