(** * M0J.DOutStmt — (c), the deflate output total: the STATEMENT (              ,           , r0;          
      ruling: option A, an invariant of the M1 harness model; condition 3: the statement file first).

    WHY.  M0's call step (DM0Pure.dm0_call) needs, at every deflate() call of a harness run,
    [zs_totalout + room + 2^17 < 2^64].  Deflate alone does not bound its output (a Z_SYNC_FLUSH after a
    Z_NO_FLUSH with no input writes an empty stored block every time), so the bound is a property of the HARNESS's
    calls: the flush is fixed within a deflate step (C deflate_step l.504-526, RtLoop dloop l.317-335), the room is at
    least 7 at flushes 1-3 (C rt_deflate_room l.249-251, RtLoop droom l.88-89), and the steps are at most n + 1
    (C stream_mem l.546-555 with rt_piece l.242-246, RtLoop mem_loop l.391-396).

    THE INVARIANT [OBud k fl t] at a call of step [k] with flush [fl], on RT state [t]:
    - [rtout t]: total_out is the length of the output (g-residue's D4dTot TT, as DTinRT's rtin);
    - [0 <= rkC t] and [0 <= bw_valid]: the work and the bit count are not negative (so the budget bounds |out|);
    - r1 (      ): at FINISH_STATE the lookahead is 0 (D4dCall2.call_rank's premise; D4dKeep's FC without its
      input clause, which a harness call at FINISH_STATE may break: deflate() then answers Z_BUF_ERROR);
    - [ob_phi fl t <= ob_budget k t], where
      ob_phi    = 8 |out| + 8 (pending bits) + W * rkC + W * rkP + (a marker credit, 8 * mbits fl, when the next call
                  may write a marker without consuming input: rank of fl above last_flush's, or unread input, or
                  pending bytes),
      ob_budget = 7 W * (|consumed| + |unread|) + C_STEP * k + 8 W,   W = 2^24, C_STEP = 2^12
      (rkC / rkP / mbits are g-residue's D4dRank / D4dCall2: the work left, the header / trailer phase, a marker's
      bits).  Weight 8 on pending: a call that ends with input or a credit left wrote at least 6 bytes or filled a room
      of 7 (D4dDrain2 RF), which pays a marker's 8 * 42 bits.  W per unit of work: one call that lowers the work writes
      at most room + pending bytes (at most 2^16 + 2^17 bytes: the bridge's pending capacity is
      4 lit_bufsize <= 2^17 at memory level 9; r1           , dm0 at every geometry: W was 2^23 at 15 / 8).
    PROVED HERE: [ob_init] (deflateInit2's reset), [ob_step_start] (a new step, any flush), [ob_bound] (the call's
    output fact from the invariant, with the harness's sizes), and [rtout] kept by a call.
    THE ONE OPEN LEMMA: [OB_CALL] (one harness call keeps [OBud]), stated below as a Prop; its proof is the rest of (c).
    r3 (      , a widening): the step count bound is 2^40, not 2^30 (OB_CALL, ob_bound).  A run feeds at least one
    byte per step but the finish step, and up to 2^32 bytes in file mode, so its steps can pass 2^30.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 ubsan_halts.ZL2.D4dTot ubsan_agrees.ZL2.D4dTot3 ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.RtDeflate14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Pure.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** 1. The potential and the budget *)

Definition OB_W : Z := 2 ^ 24.
Definition OB_STEP : Z := 2 ^ 12.

Definition rtout (t : DSt) : Prop := zs_totalout (d_strm t) = zlen (zs_out (d_strm t)).

Definition ob_cond (fl : Z) (t : DSt) : bool :=
  (Z.ltb (RANK (d_lastflush t)) (RANK fl)) || negb (Z.eqb (zlen (zs_in (d_strm t))) 0)
  || negb (Z.eqb (zlen (bw_out (ts_bw (d_ts t)))) 0).

Definition ob_mcred (fl : Z) (t : DSt) : Z := if ob_cond fl t then 8 * D4dCall2.mbits fl else 0.

Definition ob_phi (fl : Z) (t : DSt) : Z :=
  8 * zlen (zs_out (d_strm t)) + 8 * bwT (ts_bw (d_ts t)) + OB_W * rkC t + OB_W * D4dCall2.rkP t + ob_mcred fl t.

Definition ob_budget (k : Z) (t : DSt) : Z :=
  7 * OB_W * (zlen (zs_done (d_strm t)) + zlen (zs_in (d_strm t))) + OB_STEP * k + 8 * OB_W.

Definition OBud (k fl : Z) (t : DSt) : Prop :=
  rtout t /\ 0 <= rkC t /\ 0 <= bw_valid (ts_bw (d_ts t))
  /\ (d_status t = FINISH_STATE -> ls_lookahead (d_ls t) = 0)
  /\ ob_phi fl t <= ob_budget k t.

(** ** 2. The open lemma: one harness call keeps the invariant *)

(** The call is the harness's: the unread input plus what the step adds, a room of 1..65536 (at least 7 at flushes
    1-3), a flush 0..5 at any level (r2,         the level-0 premise is gone,             's IRelCallL0M through
    DCallRT.dcall_rbi_all), the data total under 2^32 and at most 2^30 steps; [dm0] is M0's relation (the S5 state the
    machine holds). *)
Definition OB_CALL : Prop :=
  forall (k fl : Z) sa (t : DSt) (extra : list Z) (room c : Z) (t1 : DSt) (used : Z) (made : list Z),
    DM0Pure.dm0 sa t ->
    Forall (fun b => 0 <= b < 256) extra ->
    zlen (zs_in (d_strm t) ++ extra) < 2 ^ 31 ->
    1 <= room <= 65536 ->
    ((fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= room) ->
    0 <= fl <= 5 ->
    zlen (zs_done (d_strm t)) + zlen (zs_in (d_strm t) ++ extra) < 2 ^ 32 ->
    0 <= k <= 2 ^ 40 ->
    OBud k fl t ->
    (D4d14.rt_dcall14 RtDeflate14.deflate) t (zs_in (d_strm t) ++ extra) room fl = (c, t1, used, made) ->
    OBud k fl t1.

(** ** 3. What is proved now *)

Lemma rkP_range : forall t, 0 <= D4dCall2.rkP t <= 4.
Proof.
  intros t. unfold D4dCall2.rkP.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.

Lemma mbits_range : forall f, 0 <= D4dCall2.mbits f <= 42.
Proof.
  intros f. unfold D4dCall2.mbits.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.

Lemma ob_mcred_range : forall fl t, 0 <= ob_mcred fl t <= 336.
Proof. intros fl t. unfold ob_mcred. pose proof (mbits_range fl). destruct (ob_cond fl t); lia. Qed.

(** deflateInit2's state: nothing out, no work, the header / trailer phase at most 4 *)
Lemma ob_init : forall g w fl, OBud 0 fl (deflate_reset g w).
Proof.
  intros g w fl.
  pose proof (rkP_range (deflate_reset g w)) as P. pose proof (ob_mcred_range fl (deflate_reset g w)) as M.
  assert (C0 : rkC (deflate_reset g w) = 0) by reflexivity.
  assert (O0 : zlen (zs_out (d_strm (deflate_reset g w))) = 0) by reflexivity.
  assert (B0 : bwT (ts_bw (d_ts (deflate_reset g w))) = 0) by reflexivity.
  assert (V0 : bw_valid (ts_bw (d_ts (deflate_reset g w))) = 0) by reflexivity.
  assert (F0 : zlen (zs_done (d_strm (deflate_reset g w))) + zlen (zs_in (d_strm (deflate_reset g w))) = 0)
    by reflexivity.
  split; [reflexivity|]. split; [rewrite C0; lia|]. split; [rewrite V0; lia|].
  split; [cbn [deflate_reset d_status]; destruct (Z.eqb w 2); intros E;
          unfold GZIP_STATE, INIT_STATE, FINISH_STATE in E; discriminate E|].
  unfold ob_phi, ob_budget. rewrite C0, O0, B0, F0. unfold OB_W, OB_STEP. lia.
Qed.

(** a new step: any flush; the credit it may open is at most one marker *)
Lemma ob_step_start : forall k fl fl' t, OBud k fl t -> OBud (k + 1) fl' t.
Proof.
  intros k fl fl' t (O & C & V & L & H). split; [exact O|]. split; [exact C|]. split; [exact V|].
  split; [exact L|].
  unfold ob_phi, ob_budget in *.
  pose proof (ob_mcred_range fl t). pose proof (ob_mcred_range fl' t). unfold OB_STEP in *. lia.
Qed.

(** the call's output fact (M0's dm0_call premise) from the invariant, at the harness's sizes *)
Lemma ob_bound : forall k fl t room, OBud k fl t -> 0 <= k <= 2 ^ 40 ->
  zlen (zs_done (d_strm t)) + zlen (zs_in (d_strm t)) < 2 ^ 32 -> 0 <= room < 2 ^ 31 ->
  zs_totalout (d_strm t) + room + 2 ^ 17 < 2 ^ 64.
Proof.
  intros k fl t room (O & C & V & _ & H) Hk Hf Hr. unfold rtout in O. rewrite O.
  unfold ob_phi, ob_budget in H.
  pose proof (rkP_range t). pose proof (ob_mcred_range fl t).
  assert (Bw : 0 <= bwT (ts_bw (d_ts t))) by (unfold bwT, zlen; lia).
  assert (Fd : 0 <= zlen (zs_done (d_strm t)) + zlen (zs_in (d_strm t))) by (unfold zlen; lia).
  assert (Ou : 0 <= zlen (zs_out (d_strm t))) by (unfold zlen; lia).
  unfold OB_W, OB_STEP in H. lia.
Qed.

(** RT's total_out is the output's length, kept by a call (RtDeflate14Facts.call_ot, as DTinRT.rtin_deflate) *)
Lemma rtout_deflate : forall f t0 c t1, D4dRank.rkI t0 -> D4dCall.GW t0 -> 0 <= zs_availout (d_strm t0) ->
  RtDeflate14.deflate f t0 = DfRet c t1 -> rtout t0 -> rtout t1.   (* [fb14]          the 1.4 call (rt_dcall14's) *)
Proof.
  intros f t0 c t1 Hi Hg Ha E H.
  destruct (RtDeflate14Facts.call_ot f t0 c t1 Hi Hg Ha E) as (_ & T).
  destruct (T Ha) as (To & _). unfold rtout in *. lia.
Qed.

Lemma rtout_reset : forall g w, rtout (deflate_reset g w).
Proof. intros g w. reflexivity. Qed.
