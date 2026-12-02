(** * spec/zmodel/InfBackFuelFastB — inflateBack's fast arm lowers BK_FUEL's measure (g-residue,           ;
           's BK_FUEL)

    [back_fast] is RESTORE ([bf_restore]: the registers into the state and the call record; at 1.4 no whave update), one
    [inflate_fast_bk] call and LOAD ([bf_load]); [back_fast_mu] reads InfBackFuelFast's [ifbk_spec] through the two
    record moves, over abstract records (no unfolding of the fast loop). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InfBack InflateInv InfBackFuelFast.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition bf_restore (w : iw) : iw :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let s := iset_bits (iset_hold s (ir_hold r)) (ir_bits r) in
  (* zlib 1.4 (            ,           ): no whave update here any more (InfBack.back_fast) *)
  let c := icset_avail_out (icset_next_out (icset_outbuf (icset_avail_in (icset_next_in c (ir_next r)) (ir_have r))
                                                         (is_window s)) (ir_put r)) (ir_left r) in
  mkW s c (irset_out r (is_wsize s)).

Definition bf_load (w' : iw) : iw :=
  let s' := w_s w' in let c' := w_c w' in
  mkW (iset_window s' (ic_outbuf c')) c'
      (irset_bits (irset_hold (irset_have (irset_next (irset_left (irset_put (w_r w') (ic_next_out c')) (ic_avail_out c'))
                                                      (ic_next_in c')) (ic_avail_in c'))
                              (is_hold s')) (is_bits s')).

Lemma back_fast_split : forall w, back_fast w = bf_load (inflate_fast_bk (bf_restore w)).
Proof. intros w. reflexivity. Qed.

(** [back_fast]: RESTORE, the whave update, one [inflate_fast_bk] call ([ifbk_spec]), LOAD *)
Lemma back_fast_mu : forall s c r,
  6 <= ir_have r < 2 ^ 31 -> 258 <= ir_left r -> 0 <= ir_next r -> 0 <= ir_put r ->
  ir_put r + ir_left r = is_wsize s -> is_wsize s < 2 ^ 32 ->
  0 <= is_whave s <= is_wsize s -> 0 <= is_wnext s <= is_wsize s -> is_sane s <> 0 ->
  0 <= ir_bits r < 8 -> 0 <= ir_hold r < 2 ^ ir_bits r ->
  (forall j, 0 <= j < ir_next r + ir_have r -> 0 <= arr_get (ic_input c) j < 256) ->
  0 <= is_lenbits s <= 15 -> 0 <= is_distbits s <= 15 ->
  (exists extL, tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true) ->
  (exists extD, tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true) ->
  let w' := back_fast (mkW s c r) in
  8 * ir_have (w_r w') + ir_bits (w_r w') < 8 * ir_have r + ir_bits r
  /\ 0 <= ir_have (w_r w') /\ ir_next r <= ir_next (w_r w')
  /\ ir_next (w_r w') + ir_have (w_r w') = ir_next r + ir_have r
  /\ 0 <= ir_bits (w_r w') < 8 /\ 0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w')
  /\ 0 <= ir_put (w_r w') /\ 0 <= ir_left (w_r w') /\ ir_put (w_r w') + ir_left (w_r w') = is_wsize s
  /\ ic_input (w_c w') = ic_input c
  /\ is_wsize (w_s w') = is_wsize s /\ is_wnext (w_s w') = is_wnext s /\ is_sane (w_s w') = is_sane s
  /\ 0 <= is_whave (w_s w') <= is_wsize s
  /\ (is_mode (w_s w') = is_mode s \/ is_mode (w_s w') = BAD \/ is_mode (w_s w') = TYPE).
Proof.
  intros s c r Hhv Hlf Hnx Hpt Hpl Hws Hwh Hwn Hsn Hbt Hhd Hin Hlb Hdb TL TD. cbv zeta.
  rewrite back_fast_split.
  change (bf_restore (mkW s c r)) with
    (mkW (w_s (bf_restore (mkW s c r))) (w_c (bf_restore (mkW s c r))) (w_r (bf_restore (mkW s c r)))).
  set (S2 := w_s (bf_restore (mkW s c r))). set (C2 := w_c (bf_restore (mkW s c r))).
  set (R2 := w_r (bf_restore (mkW s c r))).
  assert (F1 : ic_avail_in C2 = ir_have r) by reflexivity.
  assert (F2 : ic_avail_out C2 = ir_left r) by reflexivity.
  assert (F3 : ic_next_in C2 = ir_next r) by reflexivity.
  assert (F4 : ic_next_out C2 = ir_put r) by reflexivity.
  assert (F5 : ic_input C2 = ic_input c) by reflexivity.
  assert (F10 : is_bits S2 = ir_bits r) by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F11 : is_hold S2 = ir_hold r) by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F7 : is_wsize S2 = is_wsize s) by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F6 : ir_out R2 = is_wsize s) by (rewrite <- F7; reflexivity).
  assert (F8 : is_wnext S2 = is_wnext s) by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F9 : is_sane S2 = is_sane s) by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F12 : is_lenbits S2 = is_lenbits s)
    by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F13 : is_distbits S2 = is_distbits s)
    by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F15 : is_mode S2 = is_mode s) by (unfold S2, bf_restore; cbn [w_s w_c w_r]; reflexivity).
  assert (F14 : 0 <= is_whave S2 <= is_wsize s).
  { unfold S2, bf_restore. cbn [w_s w_c w_r]. cbn [is_whave is_wsize iset_bits iset_hold]. lia. }
  assert (TL2 : exists extL, tab_ok LENS (fun i => code_at S2 (is_lencode S2) i) (is_lenbits S2) extL = true)
    by (unfold S2, bf_restore; cbn [w_s w_c w_r]; exact TL).
  assert (TD2 : exists extD, tab_ok DISTS (fun i => code_at S2 (is_distcode S2) i) (is_distbits S2) extD = true)
    by (unfold S2, bf_restore; cbn [w_s w_c w_r]; exact TD).
  clearbody S2 C2 R2.
  pose proof (ifbk_spec S2 C2 R2) as IF.
  rewrite F1, F3, F5, F10, F11 in IF.
  specialize (IF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) Hhd Hin ltac:(lia) ltac:(lia) TL2 TD2).
  cbv zeta in IF. set (W := inflate_fast_bk (mkW S2 C2 R2)) in *. clearbody W. destruct W as [s' c' r'].
  cbn [w_s w_c w_r] in IF.
  destruct IF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16).
  rewrite F15 in E16.
  unfold bf_load. cbn [w_s w_c w_r iset_window is_wsize is_wnext is_sane is_whave is_mode irset_bits irset_hold
                       irset_have irset_next irset_left irset_put ir_have ir_bits ir_hold ir_next ir_put ir_left].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact E7|]. split; [exact E8|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact E2|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  exact E16.
Qed.
