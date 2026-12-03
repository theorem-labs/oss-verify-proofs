(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsE — MATCH in chunks (pc-inflate,           ; Z1's S2)

    - [match_fc_after]: after MATCH copied [c1] bytes of a chunk of [cp] ([c1 < cp]), the next trip's source is the
      old source moved on by [c1], and its chunk is [cp - c1].
    - [match_res_add]: [c1] bytes then [c2] bytes is [c1 + c2] bytes, when the first part leaves some length. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Import ListNotations.
Local Open Scope Z_scope.

Lemma from_add_win : forall i n, from_add (FWin i) n = FWin (i + Z.of_nat n).
Proof.
  intros i n. revert i. induction n as [|n IH]; intros i; cbn [from_add]; [f_equal; lia|].
  cbn [from_succ]. rewrite IH. f_equal. lia.
Qed.

Lemma from_add_out : forall i n, from_add (FOut i) n = FOut (i + Z.of_nat n).
Proof.
  intros i n. revert i. induction n as [|n IH]; intros i; cbn [from_add]; [f_equal; lia|].
  cbn [from_succ]. rewrite IH. f_equal. lia.
Qed.

Lemma iset_length_twice : forall s a b, iset_length (iset_length s a) b = iset_length s b.
Proof. intros s a b. reflexivity. Qed.

Lemma is_length_set : forall s a, is_length (iset_length s a) = a.
Proof. intros s a. reflexivity. Qed.

(** The ranges MATCH's arithmetic needs. *)
Definition match_rng (w : iw) : Prop :=
  0 <= ir_left (w_r w) <= ir_out (w_r w) /\ ir_out (w_r w) < 2 ^ 64
  /\ 0 <= is_offset (w_s w) < 2 ^ 32 /\ 0 <= is_length (w_s w) < 2 ^ 32
  /\ 0 <= is_wnext (w_s w) < 2 ^ 32 /\ 0 <= is_whave (w_s w) < 2 ^ 32 /\ 0 <= is_wsize (w_s w) < 2 ^ 32.

Lemma match_fc_after : forall iv s copyw put from cp c1,
  0 <= copyw < 2 ^ 64 -> 0 <= is_offset s < 2 ^ 32 -> 0 <= is_length s < 2 ^ 32 ->
  0 <= is_wnext s < 2 ^ 32 -> 0 <= is_whave s < 2 ^ 32 ->
  match_fc iv s copyw put = Some (from, cp) -> 0 <= c1 < cp -> copyw + c1 < 2 ^ 64 ->
  match_fc iv (iset_length s (is_length s - c1)) (copyw + c1) (put + c1)
  = Some (from_add from (Z.to_nat c1), cp - c1).
Proof.
  intros iv s copyw put from cp c1 Hc Ho Hl Hn Hh Hfc Hc1 Hcc.
  unfold match_fc in *. cbv zeta in *.
  change (is_offset (iset_length s (is_length s - c1))) with (is_offset s).
  change (is_whave (iset_length s (is_length s - c1))) with (is_whave s).
  change (is_wnext (iset_length s (is_length s - c1))) with (is_wnext s).
  change (is_wsize (iset_length s (is_length s - c1))) with (is_wsize s).
  change (is_sane (iset_length s (is_length s - c1))) with (is_sane s).
  rewrite is_length_set.
  destruct (Z.ltb_spec copyw (is_offset s)) as [Lt|Ge]; cbv beta iota in Hfc.
  - rewrite ?(wrap32_id (is_offset s - copyw)) in Hfc by lia.
    destruct ((is_whave s <? is_offset s - copyw) && (if iv_aux iv then negb (is_sane s =? 0) else true)) eqn:Eb;
      cbv beta iota in Hfc; [discriminate Hfc|].
    assert (Hcp : cp <= is_offset s - copyw).
    { destruct (Z.ltb_spec (is_wnext s) (is_offset s - copyw)) as [W|W]; cbv beta iota in Hfc.
      - rewrite ?(wrap32_id (is_offset s - copyw - is_wnext s)) in Hfc by lia.
        injection Hfc as _ <-.
        repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
      - injection Hfc as _ <-.
        repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia. }
    destruct (Z.ltb_spec (copyw + c1) (is_offset s)) as [Lt'|Ge']; [|lia]. cbv beta iota.
    rewrite ?(wrap32_id (is_offset s - (copyw + c1))) by lia.
    replace (is_offset s - (copyw + c1)) with (is_offset s - copyw - c1) by lia.
    assert (Eb' : ((is_whave s <? is_offset s - copyw - c1)
                   && (if iv_aux iv then negb (is_sane s =? 0) else true)) = false).
    { revert Eb. destruct (if iv_aux iv then negb (is_sane s =? 0) else true); [|rewrite !andb_false_r; auto].
      rewrite !andb_true_r. intros Eb. apply Z.ltb_ge in Eb. apply Z.ltb_ge. lia. }
    rewrite Eb'. cbv beta iota.
    destruct (Z.ltb_spec (is_wnext s) (is_offset s - copyw)) as [W|W]; cbv beta iota in Hfc.
    + rewrite ?(wrap32_id (is_offset s - copyw - is_wnext s)) in Hfc by lia. injection Hfc as <- <-.
      destruct (Z.ltb_spec (is_wnext s) (is_offset s - copyw - c1)) as [W'|W']; cbv beta iota.
      * rewrite ?(wrap32_id (is_offset s - copyw - c1 - is_wnext s)) by lia. rewrite from_add_win.
        f_equal. f_equal; [f_equal; lia|].
        repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
      * exfalso. revert Hc1.
        repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
    + injection Hfc as <- <-.
      destruct (Z.ltb_spec (is_wnext s) (is_offset s - copyw - c1)) as [W'|W']; [lia|]. cbv beta iota.
      rewrite from_add_win. f_equal. f_equal; [f_equal; lia|].
      revert Hc1. repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
  - injection Hfc as <- <-.
    destruct (Z.ltb_spec (copyw + c1) (is_offset s)) as [Lt'|Ge']; [lia|]. cbv beta iota.
    rewrite from_add_out.
    replace (put + c1 - is_offset s) with (put - is_offset s + Z.of_nat (Z.to_nat c1)) by lia. reflexivity.
Qed.

Lemma match_fc_cp : forall iv s copyw put from cp, 0 <= is_length s ->
  match_fc iv s copyw put = Some (from, cp) -> 0 <= cp <= is_length s.
Proof.
  intros iv s copyw put from cp Hl Hfc. unfold match_fc in Hfc. cbv zeta in Hfc.
  destruct (copyw <? is_offset s); cbv beta iota in Hfc; [|injection Hfc as _ <-; lia].
  destruct ((is_whave s <? wrap32 (is_offset s - copyw)) && (if iv_aux iv then negb (is_sane s =? 0) else true));
    cbv beta iota in Hfc; [discriminate Hfc|].
  pose proof (wrap32_range (is_offset s - copyw)).
  pose proof (wrap32_range (wrap32 (is_offset s - copyw) - is_wnext s)).
  destruct (is_wnext s <? wrap32 (is_offset s - copyw)); cbv beta iota in Hfc; injection Hfc as _ <-;
    repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
Qed.

(** ** Field lemmas (all by computation) *)

Lemma is_window_set_length : forall s a, is_window (iset_length s a) = is_window s.
Proof. reflexivity. Qed.
Lemma is_mode_set_length : forall s a, is_mode (iset_length s a) = is_mode s.
Proof. reflexivity. Qed.
Lemma ic_outbuf_set : forall c o, ic_outbuf (icset_outbuf c o) = o.
Proof. reflexivity. Qed.
Lemma ir_left_left : forall r a, ir_left (irset_left r a) = a.
Proof. reflexivity. Qed.
Lemma ir_left_put : forall r p, ir_left (irset_put r p) = ir_left r.
Proof. reflexivity. Qed.
Lemma ir_put_left : forall r a, ir_put (irset_left r a) = ir_put r.
Proof. reflexivity. Qed.
Lemma ir_put_put : forall r p, ir_put (irset_put r p) = p.
Proof. reflexivity. Qed.
Lemma ir_out_left : forall r a, ir_out (irset_left r a) = ir_out r.
Proof. reflexivity. Qed.
Lemma ir_out_put : forall r p, ir_out (irset_put r p) = ir_out r.
Proof. reflexivity. Qed.

Lemma iw_ext : forall w w', w_s w = w_s w' -> w_c w = w_c w' -> w_r w = w_r w' -> w = w'.
Proof. intros [s c r] [s' c' r']. cbn [w_s w_c w_r]. intros -> -> ->. reflexivity. Qed.

(** ** [match_res] by fields *)

Lemma mr_s : forall w f c, w_s (match_res w f c) =
  (if is_length (iset_length (w_s w) (wrap32 (is_length (w_s w) - c))) =? 0
   then iset_mode (iset_length (w_s w) (wrap32 (is_length (w_s w) - c))) LEN
   else iset_length (w_s w) (wrap32 (is_length (w_s w) - c))).
Proof.
  intros w f c. unfold match_res. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma mr_c : forall w f c, w_c (match_res w f c) =
  icset_outbuf (w_c w) (fst (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) (ir_put (w_r w)) f))).
Proof.
  intros w f c. unfold match_res. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma mr_r : forall w f c, w_r (match_res w f c) =
  irset_put (irset_left (w_r w) ((ir_left (w_r w) - c)))
            (snd (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) (ir_put (w_r w)) f))).
Proof.
  intros w f c. unfold match_res. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma mr_s_lt : forall w f c, 0 <= c < is_length (w_s w) -> is_length (w_s w) < 2 ^ 32 ->
  w_s (match_res w f c) = iset_length (w_s w) (is_length (w_s w) - c).
Proof.
  intros w f c Hc Hl. rewrite mr_s. rewrite is_length_set.
  rewrite ?(wrap32_id (is_length (w_s w) - c)) by lia.
  destruct (Z.eqb_spec (is_length (w_s w) - c) 0); [lia | reflexivity].
Qed.

(** [c1] bytes then [c2] bytes is [c1 + c2] bytes, when the first part leaves some length. *)
Lemma match_res_add : forall w f c1 c2, 0 <= c1 -> 0 <= c2 -> c1 < is_length (w_s w) ->
  c1 + c2 <= is_length (w_s w) < 2 ^ 32 -> c1 + c2 <= ir_left (w_r w) ->
  match_res (match_res w f c1) (from_add f (Z.to_nat c1)) c2 = match_res w f (c1 + c2).
Proof.
  intros w f c1 c2 H1 H2 Hlt Hl Hf.
  pose proof (mc_nat_from (Z.to_nat c1) (is_window (w_s w)) (ic_outbuf (w_c w)) (ir_put (w_r w)) f) as F1.
  assert (Es : w_s (match_res w f c1) = iset_length (w_s w) (is_length (w_s w) - c1)) by (apply mr_s_lt; lia).
  apply iw_ext.
  - rewrite (mr_s (match_res w f c1)), (mr_s w f (c1 + c2)), Es.
    rewrite !is_length_set, !iset_length_twice.
    replace (is_length (w_s w) - (c1 + c2)) with (is_length (w_s w) - c1 - c2) by lia. reflexivity.
  - rewrite (mr_c (match_res w f c1)), (mr_c w f (c1 + c2)), (mr_c w f c1), (mr_r w f c1), Es.
    rewrite is_window_set_length, ic_outbuf_set, ir_put_put.
    rewrite (Z2Nat.inj_add c1 c2) by lia. rewrite mc_nat_add. rewrite <- F1.
    destruct (mc_nat (Z.to_nat c1) (is_window (w_s w)) (ic_outbuf (w_c w)) (ir_put (w_r w)) f) as [[ob1 p1] f1].
    cbn [fst snd]. reflexivity.
  - rewrite (mr_r (match_res w f c1)), (mr_r w f (c1 + c2)), (mr_c w f c1), (mr_r w f c1), Es.
    rewrite is_window_set_length, ic_outbuf_set, ir_put_put, ir_left_put, ir_left_left.
    rewrite ?(wrap32_id (ir_left (w_r w) - c1)) by lia.
    replace (ir_left (w_r w) - (c1 + c2)) with (ir_left (w_r w) - c1 - c2) by lia.
    rewrite (Z2Nat.inj_add c1 c2) by lia. rewrite mc_nat_add. rewrite <- F1.
    destruct (mc_nat (Z.to_nat c1) (is_window (w_s w)) (ic_outbuf (w_c w)) (ir_put (w_r w)) f) as [[ob1 p1] f1].
    cbn [fst snd]. reflexivity.
Qed.

(** ** MATCH's chunk-relaxed property *)

Lemma dispatch_MATCH : forall iv fl w, is_mode (w_s w) = MATCH -> dispatch iv fl w = arm_MATCH iv w.
Proof. intros iv fl w H. unfold dispatch. cbv [abind gs]. rewrite H. reflexivity. Qed.

Lemma more_bad_res : forall dI dO V u, More dI dO V u -> More dI dO (bad_res V) (bad_res u).
Proof.
  intros dI dO V u M.
  destruct (MonoA_go_bad MSG_invalid_distance_too_far_back dI dO V u M) as [R _].
  destruct (R tt (bad_res V) eq_refl) as [u1 [E M1]].
  assert (Eu : go_bad MSG_invalid_distance_too_far_back u = ARun tt (bad_res u)) by reflexivity.
  rewrite Eu in E. injection E as <-. exact M1.
Qed.

Theorem MonoC_MATCH : forall iv fl dI dO V u, is_mode (w_s V) = MATCH -> More dI dO V u -> match_rng V ->
  (forall V1, arm_MATCH iv V = ARun tt V1 -> exists u1', arm_MATCH iv u = ARun tt u1'
     /\ exists u1, More dI dO V1 u1 /\ (u1 = u1' \/ dispatch iv fl u1 = ARun tt u1'))
  /\ (forall rc V1, arm_MATCH iv V <> ARet rc V1)
  /\ (forall V1, arm_MATCH iv V = ALeave V1 -> Starved V1).
Proof.
  intros iv fl dI dO V u HmV M Hr. pose proof M as M'. more_open M'.
  destruct Hr as (Rlo & Rout & Roff & Rlen & Rwn & Rwh & Rws).
  destruct (Z.eqb_spec (ir_left (w_r V)) 0) as [L0|L0].
  { rewrite (arm_MATCH_leave iv V L0). split; [|split].
    - intros V1 E. discriminate E.
    - intros rc V1 E. discriminate E.
    - intros V1 E. injection E as <-. unfold Starved. right. exact L0. }
  assert (Lu : ir_left (w_r u) <> 0) by lia.
  assert (Ecw : (ir_out (w_r u) - ir_left (w_r u)) = ir_out (w_r V) - ir_left (w_r V)).
  { rewrite Hou, Hlf.
    replace (ir_out (w_r V) + dO - (ir_left (w_r V) + dO)) with (ir_out (w_r V) - ir_left (w_r V)) by lia.
    try apply wrap32_id. lia. }
  assert (EcwV : (ir_out (w_r V) - ir_left (w_r V)) = ir_out (w_r V) - ir_left (w_r V))
    by (try apply wrap32_id; lia).
  destruct (match_fc iv (w_s V) (ir_out (w_r V) - ir_left (w_r V)) (ir_put (w_r V))) as [[from cp]|] eqn:Efc.
  2: { rewrite (arm_MATCH_bad iv V L0) by (try rewrite EcwV; exact Efc).
       rewrite (arm_MATCH_bad iv u Lu) by (rewrite Ecw, Hs, Hpt; exact Efc).
       split; [|split].
       - intros V1 E. injection E as <-. eexists. split; [reflexivity|].
         eexists. split; [apply more_bad_res; exact M | left; reflexivity].
       - intros rc V1 E. discriminate E.
       - intros V1 E. discriminate E. }
  pose proof (match_fc_cp iv (w_s V) (ir_out (w_r V) - ir_left (w_r V)) (ir_put (w_r V)) from cp
                ltac:(lia) Efc) as Hcp.
  rewrite (arm_MATCH_run iv V from cp L0) by first [try rewrite EcwV; exact Efc | lia].
  rewrite (arm_MATCH_run iv u from cp Lu) by first [rewrite Ecw, Hs, Hpt; exact Efc | lia].
  split; [|split].
  2: { intros rc V1 E. discriminate E. }
  2: { intros V1 E. discriminate E. }
  intros V1 E. injection E as <-. eexists. split; [reflexivity|].
  exists (match_res u from (Z.min (ir_left (w_r V)) cp)).
  split; [apply more_match_res; [exact M | lia]|].
  destruct (Z.eq_dec (Z.min (ir_left (w_r u)) cp) (Z.min (ir_left (w_r V)) cp)) as [Eq|Ne].
  { left. rewrite Eq. reflexivity. }
  right.
  assert (Hlt : ir_left (w_r V) < cp) by lia.
  assert (Hlt2 : ir_left (w_r V) < ir_left (w_r u)) by lia.
  replace (Z.min (ir_left (w_r V)) cp) with (ir_left (w_r V)) by lia.
  assert (Es1 : w_s (match_res u from (ir_left (w_r V)))
                = iset_length (w_s V) (is_length (w_s V) - ir_left (w_r V))).
  { rewrite mr_s_lt by (rewrite Hs; lia). rewrite Hs. reflexivity. }
  rewrite dispatch_MATCH by (rewrite Es1; exact HmV).
  assert (El1 : ir_left (w_r (match_res u from (ir_left (w_r V)))) = ir_left (w_r u) - ir_left (w_r V)).
  { rewrite mr_r, ir_left_put, ir_left_left. try apply wrap32_id. lia. }
  rewrite (arm_MATCH_run iv (match_res u from (ir_left (w_r V))) (from_add from (Z.to_nat (ir_left (w_r V))))
             (cp - ir_left (w_r V))).
  - rewrite El1.
    replace (Z.min (ir_left (w_r u) - ir_left (w_r V)) (cp - ir_left (w_r V)))
      with (Z.min (ir_left (w_r u)) cp - ir_left (w_r V)) by lia.
    rewrite match_res_add by (rewrite ?Hs; lia).
    replace (ir_left (w_r V) + (Z.min (ir_left (w_r u)) cp - ir_left (w_r V))) with (Z.min (ir_left (w_r u)) cp)
      by lia.
    reflexivity.
  - rewrite El1. lia.
  - rewrite Es1, El1, mr_r, ir_out_put, ir_out_left, ir_put_put, mc_nat_pos.
    rewrite Z2Nat.id by lia. rewrite Hou, Hpt.
    replace (ir_out (w_r V) + dO - (ir_left (w_r u) - ir_left (w_r V)))
      with (ir_out (w_r V) - ir_left (w_r V) + ir_left (w_r V)) by lia.
    rewrite ?(wrap32_id (ir_out (w_r V) - ir_left (w_r V) + ir_left (w_r V))) by lia.
    apply match_fc_after; first [exact Efc | lia].
  - rewrite El1. lia.
Qed.
