(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group Type (g-residue): J6BP/IbA_Type3p copied, imports changed; the model side of the TYPE arm, one back_step at TYPE: J6B/IbA_Type's
   lines 431-593 (       ), copied unchanged; they name no image (pull1 is IbMem6a's, the same definition as IbLib6p's). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** ** The model side: one back_step at TYPE *)
(* BITSv's mask on a non-negative hold *)
Lemma land_wrap32_ones : forall x k, 0 <= x -> 0 <= k <= 32 -> Z.land (wrap32 x) (Z.ones k) = x mod 2 ^ k.
Proof.
  intros x k Hx Hk. unfold wrap32.
  replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 32)), (Z.land_ones (Z.ones k) 32) by lia.
  rewrite Z.mod_small.
  - apply Z.land_ones. lia.
  - rewrite Z.ones_equiv. pose proof (Z.pow_le_mono_r 2 k 32 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)). lia.
Qed.

(* NEEDBITS(3): nothing to do at bits >= 3; one byte at bits < 3 (one byte always suffices) *)
Lemma needbits3_noop : forall w : iw, 3 <= ir_bits (w_r w) -> NEEDBITS 3 w = ARun tt w.
Proof.
  intros w Hb. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [lia|]. reflexivity.
Qed.
(* pull1 (PULLBYTE's run) lives in IbLib6 *)
Lemma pullbyte_run : forall w : iw, ir_have (w_r w) <> 0 -> PULLBYTE w = ARun tt (pull1 w).
Proof.
  intros w Hh. unfold PULLBYTE. cbv zeta. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [contradiction|].
  reflexivity.
Qed.
Lemma needbits3_pull : forall w : iw, 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) <> 0 ->
  NEEDBITS 3 w = ARun tt (pull1 w).
Proof.
  intros w Hb Hh. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [|lia]. cbv beta iota.
  rewrite (pullbyte_run w Hh). cbv beta iota.
  assert (B8 : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
    by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
  destruct (Z.ltb_spec (ir_bits (w_r (pull1 w))) 3) as [B'|B']; [lia|]. reflexivity.
Qed.
Lemma needbits3_leave : forall w : iw, 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) = 0 ->
  NEEDBITS 3 w = ALeave w.
Proof.
  intros w Hb Hh. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [|lia]. cbv beta iota.
  unfold PULLBYTE at 1. cbv zeta. rewrite Hh. reflexivity.
Qed.

(* the header bits after NEEDBITS(3): last = BITS(1), then BITS(2) = t picks the mode *)
Definition type_post_s (t : Z) (s : inflate_state) : inflate_state :=
  if t =? 0 then iset_mode s STORED
  else if t =? 1 then iset_mode (fixedtables s) LEN
  else if t =? 2 then iset_mode s TABLE
  else iset_mode s BAD.
Definition type_post_c (t : Z) (c : icall) : icall :=
  if t =? 0 then c else if t =? 1 then c else if t =? 2 then c else icset_msg c MSG_invalid_block_type.

Lemma back_type_am_hdr : forall w w1 : iw,
  is_last (w_s w) = 0 -> NEEDBITS 3 w = ARun tt w1 ->
  3 <= ir_bits (w_r w1) < 2 ^ 31 -> 0 <= ir_hold (w_r w1) < 2 ^ 64 ->
  exists w', back_type_am w = ARun tt w'
    /\ w_c w' = type_post_c ((ir_hold (w_r w1) / 2) mod 4) (w_c w1)
    /\ w_s w' = type_post_s ((ir_hold (w_r w1) / 2) mod 4) (iset_last (w_s w1) (ir_hold (w_r w1) mod 2))
    /\ ir_hold (w_r w') = ir_hold (w_r w1) / 8 /\ ir_bits (w_r w') = ir_bits (w_r w1) - 3
    /\ ir_next (w_r w') = ir_next (w_r w1) /\ ir_have (w_r w') = ir_have (w_r w1)
    /\ ir_put (w_r w') = ir_put (w_r w1) /\ ir_left (w_r w') = ir_left (w_r w1).
Proof.
  intros w w1 Hl HN Hb Hh.
  assert (T1 : BITSv (ir_hold (w_r w1)) 1 = ir_hold (w_r w1) mod 2).
  { unfold BITSv. replace (InflateFast.zmask 1) with (Z.ones 1) by reflexivity. rewrite land_wrap32_ones by lia. reflexivity. }
  assert (T2 : BITSv (Z.shiftr (ir_hold (w_r w1)) 1) 2 = (ir_hold (w_r w1) / 2) mod 4).
  { unfold BITSv. replace (InflateFast.zmask 2) with (Z.ones 2) by reflexivity.
    rewrite land_wrap32_ones by (try apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  cbv beta iota delta [back_type_am abind gs].
  rewrite Hl. change (negb (0 =? 0)) with false. cbv beta iota.
  rewrite HN. cbv beta iota delta [BITS gr us ur DROPBITS aret].
  cbn [w_s w_c w_r wset_s wset_r iset_last irset_hold irset_bits ir_hold ir_bits].
  rewrite T1, T2.
  assert (Ht : 0 <= (ir_hold (w_r w1) / 2) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (Hb1 : wrap32 (ir_bits (w_r w1) - 1) = ir_bits (w_r w1) - 1) by (apply wrap32_id; lia).
  rewrite Hb1.
  assert (Hb2 : wrap32 (ir_bits (w_r w1) - 1 - 2) = ir_bits (w_r w1) - 3) by (rewrite wrap32_id by lia; lia).
  set (t := (ir_hold (w_r w1) / 2) mod 4) in *.
  assert (Hc : t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  destruct Hc as [E|[E|[E|E]]]; rewrite E;
    cbv beta iota delta [Z.eqb Pos.eqb set_mode go_bad set_msg us uc abind type_post_s type_post_c];
    cbn [w_s w_c w_r wset_s wset_c wset_r irset_hold irset_bits ir_hold ir_bits ir_next ir_have ir_put ir_left];
    rewrite ?Hb2;
    (eexists; split; [reflexivity|]);
    cbn [w_s w_c w_r wset_s wset_c wset_r irset_hold irset_bits ir_hold ir_bits ir_next ir_have ir_put ir_left];
    (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [rewrite Z.shiftr_shiftr, Z.shiftr_div_pow2 by lia; reflexivity|]);
    repeat split; first [reflexivity | rewrite Hb2; reflexivity].
Qed.

Lemma back_step_type_last : forall (b : ibst),
  is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) <> 0 ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  BOk bool true (bset_w b (wset_s (wset_r (b_w b)
                               (irset_bits (irset_hold (w_r (b_w b))
                                              (Z.shiftr (ir_hold (w_r (b_w b))) (Z.land (ir_bits (w_r (b_w b))) 7)))
                                           (wrap32 (ir_bits (w_r (b_w b)) - Z.land (ir_bits (w_r (b_w b))) 7))))
                             (iset_mode (w_s (b_w b)) DONE))).
Proof.
  intros b Hm Hl.
  (* back_type_am's run, alone *)
  assert (AM : back_type_am (b_w b) =
               ARun tt (wset_s (wset_r (b_w b)
                         (irset_bits (irset_hold (w_r (b_w b))
                                        (Z.shiftr (ir_hold (w_r (b_w b))) (Z.land (ir_bits (w_r (b_w b))) 7)))
                                     (wrap32 (ir_bits (w_r (b_w b)) - Z.land (ir_bits (w_r (b_w b))) 7))))
                       (iset_mode (w_s (b_w b)) DONE))).
  { unfold back_type_am. unfold abind at 1. unfold gs at 1. cbv beta iota.
    destruct (Z.eqb_spec (is_last (w_s (b_w b))) 0) as [E|E]; [contradiction|]. cbv beta iota.
    reflexivity. }
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|].
  cbn [lift_k]. rewrite AM. reflexivity.
Qed.

(* last = 0, bits < 3, have = 0: back_type_am leaves for input *)
Lemma back_type_am_leave : forall w : iw,
  is_last (w_s w) = 0 -> 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) = 0 -> back_type_am w = ALeave w.
Proof.
  intros w Hl Hb Hh. cbv beta iota delta [back_type_am abind gs]. rewrite Hl. change (negb (0 =? 0)) with false.
  cbv beta iota. rewrite (needbits3_leave w Hb Hh). reflexivity.
Qed.
(* in() answering nothing leaves its ctx as it was *)
Lemma ib_in_fst_nil : forall c, snd (ZArmsGen.ib_in c) = [] -> fst (ZArmsGen.ib_in c) = c.
Proof. intros [[|] [|x bs]] H; cbn in H |- *; try reflexivity. discriminate H. Qed.

(* one back_step at TYPE from back_type_am's run: on a run; after in() served bs (the rerun on the refill); after
   in() answered nothing *)
Lemma back_step_type_run : forall (b : ibst) (w' : iw),
  is_mode (w_s (b_w b)) = TYPE -> back_type_am (b_w b) = ARun tt w' ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool true (bset_w b w').
Proof.
  intros b w' Hm AM.
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite AM. reflexivity.
Qed.
Lemma back_step_type_refill : forall (b : ibst) (bs : list Z) (w' : iw),
  is_mode (w_s (b_w b)) = TYPE -> back_type_am (b_w b) = ALeave (b_w b) -> b_i b = (false, bs) -> bs <> [] ->
  back_type_am (refill (b_w b) bs) = ARun tt w' ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool true (mkB w' (true, bs) (b_o b)).
Proof.
  intros b bs w' Hm AM Hbi Hne AM2.
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. destruct k as [|k]; [discriminate|].
  cbn [lift_k]. rewrite AM, Hbi.
  destruct bs as [|x bs']; [contradiction|]. cbn [ZArmsGen.ib_in].
  cbn [b_w]. rewrite AM2. reflexivity.
Qed.
Lemma back_step_type_null : forall (b : ibst),
  is_mode (w_s (b_w b)) = TYPE -> back_type_am (b_w b) = ALeave (b_w b) ->
  snd (ZArmsGen.ib_in (b_i b)) = [] ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  BOut bool (mkB (set_ret (null_in (b_w b)) Z_BUF_ERROR) (fst (ZArmsGen.ib_in (b_i b))) (b_o b)).
Proof.
  intros b Hm AM Hn.
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite AM.
  destruct (ZArmsGen.ib_in (b_i b)) as [i' bytes]. cbn [snd fst] in Hn |- *. subst bytes. reflexivity.
Qed.
End FXG.
