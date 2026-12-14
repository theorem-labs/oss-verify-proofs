(** * ZL2.D4dDrain2 —        D4d: deflate_stored leaves input only when the room is full; dispatch.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Over [SQ] (an empty queue, at most 7 bits pending, block_start <= strstart <= window_size = 2 * w_size) and
    [GS] (1 <= w_size <= 32768, pending_buf_size >= 8; the stored-corner fix of            dropped
    w_size + 7 <= pending_buf_size, so every memory level is covered):
    - [dst_step_q] / [dst_loop_q]: the copy loop stops only for want of room or of data ([BKp]), each trip that goes on
      pays at least 5 bytes from the room (so the fuel [avail_out / 5 + 3] never runs out), and once it has taken
      input nothing of the window is left unsent;
    - [wu_q]: the window bookkeeping after the loop keeps all of that;
    - [tr_emit_q] / [tail_q]: if input is left after the tail's fill, the window is full (at least w_size unsent), so
      the tail writes one block whose header and data cover the room, and the drain fills it, or (the stored corner)
      the block is pending_buf_size bytes and the drain writes all of them; at Z_FINISH the tail always writes its
      block and the same bound holds;
    - [deflate_stored_f]: [FnFr] for deflate_stored; [dispatch_f]: [FnFr] for the dispatch, with D4dDrain's four. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M1.M1L0Step ubsan_halts.J2M1.M1L0QuietW ubsan_halts.J2M1.M1L0Fin2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M2.M2L0Step plain_halts.J2M2.M2L0Trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.J2M3 Require M3L0Fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored plain_halts.ZL2.D4dRoom plain_halts.ZL2.D4dDrain.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The numbers, the invariant, the break *)

Definition hdr (s : DSt) : Z := Z.shiftr (bw_valid (ts_bw (d_ts s)) + 42) 3.
Definition lft (s : DSt) : Z := ls_strstart (d_ls s) - ls_blockstart (d_ls s).
Definition nin (s : DSt) : Z := zlen (zs_in (d_strm s)).
Definition av (s : DSt) : Z := zs_availout (d_strm s).

(** the geometry D4d takes (g-residue           , the stored-corner fix: no [w_size + 7 <= pending_buf_size]; it
    fails at memory levels 1-7 with a 32 KiB window, and the stored tail no longer needs it, see [RF]) *)
Definition GS (g : DeflGeom) : Prop :=
  1 <= dg_w_size g <= 32768 /\ 8 <= dg_pending_buf_size g.

(** The room a call leaves, against the room [a0] it was given: full, or at least 6 bytes written.  The stored
    tail's corner (14-16 bits pending, a room of pending_buf_size + 1, pending_buf_size - 5 <= w_size) writes
    pending_buf_size bytes and leaves one byte of room with input left; 6 bytes are more than a marker's 42 bits, so
    the harness loop's rank still falls (D4dLoop.loop_ends). *)
Definition RF (a0 : Z) (s' : DSt) : Prop := zs_availout (d_strm s') = 0 \/ zs_availout (d_strm s') + 6 <= a0.

(** [FnF] with [RF] for the room: what the stored function gives *)
Definition FnFr (f a0 : Z) (bs : BlockState) (s' : DSt) : Prop :=
  (bs = NeedMore -> zs_in (d_strm s') <> [] -> RF a0 s')
  /\ (bs = BlockDone -> zs_in (d_strm s') = [])
  /\ (f = Z_FINISH -> bs = FinishDone \/ zs_availout (d_strm s') = 0
                      \/ (bs = NeedMore /\ zs_availout (d_strm s') + 6 <= a0))
  /\ (bs = FinishStarted \/ bs = FinishDone -> f = Z_FINISH /\ zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0).

Lemma fnfr_of : forall f a0 bs s', FnF f bs s' -> FnFr f a0 bs s'.
Proof.
  intros f a0 bs s' (F1 & F2 & F3 & F4).
  split; [intros B N; left; exact (F1 B N)|]. split; [exact F2|]. split; [|exact F4].
  intros Ff. destruct (F3 Ff) as [D|A]; [left; exact D | right; left; exact A].
Qed.

Lemma fnfr_le : forall f a0 a1 bs s', a0 <= a1 -> FnFr f a0 bs s' -> FnFr f a1 bs s'.
Proof.
  intros f a0 a1 bs s' L (F1 & F2 & F3 & F4).
  split; [intros B N; destruct (F1 B N) as [A|A]; [left; exact A | right; lia]|].
  split; [exact F2|]. split; [|exact F4].
  intros Ff. destruct (F3 Ff) as [D|[A|(B & A)]];
    [left; exact D | right; left; exact A | right; right; split; [exact B | lia]].
Qed.

Definition SQ (g : DeflGeom) (s : DSt) : Prop :=
  d_cfg s = g /\ bw_out (ts_bw (d_ts s)) = [] /\ 0 <= bw_valid (ts_bw (d_ts s)) <= 16
  /\ ls_windowsize (d_ls s) = 2 * dg_w_size g /\ 0 <= ls_blockstart (d_ls s) <= ls_strstart (d_ls s)
  /\ ls_strstart (d_ls s) <= ls_windowsize (d_ls s) /\ 0 <= zs_availout (d_strm s) /\ ls_lookahead (d_ls s) = 0.

(** What deflate_stored leaves: [SQ] but for the queue *)
Definition SK (g : DeflGeom) (s : DSt) : Prop :=
  d_cfg s = g /\ 0 <= bw_valid (ts_bw (d_ts s)) <= 16
  /\ ls_windowsize (d_ls s) = 2 * dg_w_size g /\ 0 <= ls_blockstart (d_ls s) <= ls_strstart (d_ls s)
  /\ ls_strstart (d_ls s) <= ls_windowsize (d_ls s) /\ 0 <= zs_availout (d_strm s) /\ ls_lookahead (d_ls s) = 0.

Lemma sq_sk : forall g s, SQ g s -> SK g s.
Proof. intros g s (C & _ & V & W & B & S & A & L). exact (conj C (conj V (conj W (conj B (conj S (conj A L)))))). Qed.

Lemma sk_lw : forall s, GeomOk (d_cfg s) -> SK (d_cfg s) s -> LW s.
Proof. intros s G (_ & _ & W & B & S & A & L). split; [exact G|]. unfold LWl. repeat split; lia. Qed.

(** The copy loop's break, in the form the tail uses *)
Definition BKp (f mb : Z) (t : DSt) : Prop :=
  av t < hdr t \/ (av t - hdr t < mb /\ av t - hdr t < lft t + nin t) \/ (lft t + nin t < mb /\ f <> Z_FINISH).

Lemma hdr_rng : forall s, 0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> 5 <= hdr s <= 7.
Proof.
  intros s H. unfold hdr. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma fp_wrap2 : forall s, d_wrap (flush_pending s) = d_wrap s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma fp_fill_le : forall s, bw_valid (ts_bw (d_ts s)) = 0 -> 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm s) <= zlen (bw_out (ts_bw (d_ts s))) -> zs_availout (d_strm (flush_pending s)) = 0.
Proof.
  intros s Hv Ha Hle.
  destruct (Z.lt_ge_cases (zs_availout (d_strm s)) (zlen (bw_out (ts_bw (d_ts s))))) as [L|L].
  - exact (M1L0Fin2.fp_fill s Hv Ha L).
  - destruct (M1L0Step.fp_all s Hv ltac:(lia)) as (_ & _ & A). rewrite A. lia.
Qed.

(** ** 2. One trip of the copy loop, and the loop *)

Lemma dst_step_q : forall f g mb s brk last s', GS g -> 1 <= mb <= dg_w_size g -> SQ g s ->
  dst_step f mb s = (brk, last, s') ->
  (brk = true /\ s' = s /\ BKp f mb s)
  \/ (brk = false /\ SQ g s' /\ av s' + 5 <= av s /\ (last <> 0 -> f = Z_FINISH)
      /\ ls_strstart (d_ls s') = ls_strstart (d_ls s) /\ d_wrap s' = d_wrap s /\ nin s' <= nin s
      /\ (nin s' < nin s -> lft s' = 0) /\ (lft s = 0 -> lft s' = 0) /\ (last <> 0 -> nin s' = 0)).
Proof.
  intros f g mb s brk last s' (Gw & Gp) Hmb Hs E.
  pose proof Hs as (C & Hq & Hv & Hws & Hbs & Hss & Ha & Hla).
  pose proof (hdr_rng s Hv) as Hh.
  unfold dst_step in E. cbv zeta in E.
  set (have0 := Z.shiftr (bw_valid (ts_bw (d_ts s)) + 42) 3) in E.
  assert (Eh : have0 = hdr s) by reflexivity.
  destruct (Z.ltb_spec (zs_availout (d_strm s)) have0) as [Hlt|Hge].
  { injection E as <- <- <-. left. split; [reflexivity|]. split; [reflexivity|]. left. unfold av. lia. }
  cbv iota in E. rewrite !zmin_min' in E.
  set (left0 := ls_strstart (d_ls s) - ls_blockstart (d_ls s)) in E.
  assert (El0 : left0 = lft s) by reflexivity.
  assert (El0' : left0 = ls_strstart (d_ls s) - ls_blockstart (d_ls s)) by reflexivity.
  set (avail := zlen (zs_in (d_strm s))) in E.
  assert (Eav : avail = nin s) by reflexivity.
  assert (Eav' : avail = zlen (zs_in (d_strm s))) by reflexivity.
  assert (Hav0 : 0 <= avail) by (unfold avail; apply zlen_nn).
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm s) - have0))) in E.
  assert (Elen : len0 = Z.min 65535 (Z.min (left0 + avail) (zs_availout (d_strm s) - have0))) by reflexivity.
  assert (Hl0 : 0 <= left0) by lia.
  assert (Hlen0 : 0 <= len0 <= left0 + avail /\ len0 <= zs_availout (d_strm s) - have0) by lia.
  match type of E with context [if ?c then (true, 0, s) else _] => destruct c eqn:Ebk end.
  { injection E as <- <- <-. left. split; [reflexivity|]. split; [reflexivity|].
    apply andb_prop in Ebk. destruct Ebk as (B1 & B2). apply Z.ltb_lt in B1.
    assert (B3 : (len0 = 0 /\ f <> Z_FINISH) \/ f = Z_NO_FLUSH \/ len0 <> left0 + avail).
    { apply orb_prop in B2. destruct B2 as [B2|B2]; [apply orb_prop in B2; destruct B2 as [B2|B2]|].
      - left. apply andb_prop in B2. destruct B2 as (X & Y). apply Z.eqb_eq in X.
        apply negb_true_iff, Z.eqb_neq in Y. split; assumption.
      - right; left. apply Z.eqb_eq in B2. exact B2.
      - right; right. apply negb_true_iff, Z.eqb_neq in B2. exact B2. }
    unfold BKp, av. rewrite <- Eh, <- El0, <- Eav.
    change Z_FINISH with 4 in *. change Z_NO_FLUSH with 0 in *. lia. }
  set (last0 := if (f =? Z_FINISH) && (len0 =? left0 + avail) then 1 else 0) in E.
  pose proof (M2L0Step.st_hdr_len last0 (d_ts s) Hq ltac:(lia)) as Hhl. fold have0 in Hhl.
  destruct (M2L0Step.st_hdr_vb [] 0 last0 (d_ts s)) as (Vh & Bh).
  set (P := patch_len4 len0 (bw_out (ts_bw (tr_stored_block [] 0 last0 (d_ts s))))) in E.
  assert (HPl : zlen P = have0).
  { unfold P, zlen. rewrite M2L0Trip.patch_len4_len; [unfold zlen in Hhl; exact Hhl|]. unfold zlen in Hhl. lia. }
  set (ts2 := set_bw {| bw_out := P;
                        bw_buf := bw_buf (ts_bw (tr_stored_block [] 0 last0 (d_ts s)));
                        bw_valid := bw_valid (ts_bw (tr_stored_block [] 0 last0 (d_ts s))) |}
                      (tr_stored_block [] 0 last0 (d_ts s))) in E.
  assert (Ets2 : ts_bw ts2 = mkBW P 0 0) by (unfold ts2; cbn [ts_bw set_bw]; rewrite Vh, Bh; reflexivity).
  set (u1 := setD_ts ts2 s) in E.
  assert (Hv1 : bw_valid (ts_bw (d_ts u1)) = 0) by (unfold u1; cbn [d_ts setD_ts]; rewrite Ets2; reflexivity).
  assert (Hz5 : zlen (bw_out (ts_bw (d_ts u1))) <= zs_availout (d_strm u1)).
  { unfold u1. cbn [d_ts d_strm setD_ts]. rewrite Ets2. cbn [bw_out]. lia. }
  destruct (M1L0Step.fp_all u1 Hv1 Hz5) as (_ & Q1 & A1).
  assert (V1 : bw_valid (ts_bw (d_ts (flush_pending u1))) = 0)
    by (rewrite fp_valid; unfold bw_flush; rewrite Hv1; exact Hv1).
  destruct (fp_parts u1) as (L1 & In1 & _).
  assert (C1 : d_cfg (flush_pending u1) = d_cfg s) by (rewrite fp_cfg; reflexivity).
  assert (Wr1 : d_wrap (flush_pending u1) = d_wrap s) by (rewrite fp_wrap2; reflexivity).
  set (s1 := flush_pending u1) in E, Q1, A1, V1, L1, In1, C1, Wr1.
  change (d_strm u1) with (d_strm s) in A1, In1. change (d_ts u1) with ts2 in A1. rewrite Ets2 in A1.
  cbn [bw_out] in A1. rewrite HPl in A1. change (d_ls u1) with (d_ls s) in L1.
  clearbody s1.
  set (left := Z.min left0 len0) in E.
  assert (Elf : left = Z.min left0 len0) by reflexivity.
  injection E as <- <- <-.
  right. split; [reflexivity|].
  set (s2 := if Z.eqb left0 0 then s1 else _).
  set (len := if Z.eqb left0 0 then len0 else len0 - left).
  assert (Hln : len = len0 - left) by (unfold len; destruct (Z.eqb_spec left0 0); lia).
  assert (F2 : d_cfg s2 = d_cfg s /\ d_wrap s2 = d_wrap s /\ d_ts s2 = d_ts s1 /\ zs_in (d_strm s2) = zs_in (d_strm s)
               /\ zs_availout (d_strm s2) = zs_availout (d_strm s) - have0 - left
               /\ ls_strstart (d_ls s2) = ls_strstart (d_ls s) /\ ls_windowsize (d_ls s2) = ls_windowsize (d_ls s)
               /\ ls_blockstart (d_ls s2) = ls_blockstart (d_ls s) + left
               /\ ls_lookahead (d_ls s2) = ls_lookahead (d_ls s)).
  { unfold s2. destruct (Z.eqb_spec left0 0) as [EL0|EL0].
    - rewrite C1, Wr1, In1, A1, L1. repeat split; try reflexivity; lia.
    - kvs. cbn [zs_in zs_availout setZ_out setZ_availout setZ_totalout]. rewrite C1, Wr1, In1, A1, L1.
      repeat split; try reflexivity; lia. }
  clearbody s2. destruct F2 as (C2 & Wr2 & T2 & In2 & A2 & S2 & W2 & B2 & La2).
  assert (Fin : forall x, d_cfg x = d_cfg s -> d_ts x = d_ts s1 -> ls_strstart (d_ls x) = ls_strstart (d_ls s) ->
            ls_windowsize (d_ls x) = ls_windowsize (d_ls s) -> ls_blockstart (d_ls x) = ls_blockstart (d_ls s) + left ->
            zs_availout (d_strm x) = zs_availout (d_strm s) - have0 - len0 -> zlen (zs_in (d_strm x)) = avail - len ->
            d_wrap x = d_wrap s -> ls_lookahead (d_ls x) = ls_lookahead (d_ls s) ->
            SQ g x /\ av x + 5 <= av s /\ (last0 <> 0 -> f = Z_FINISH) /\ ls_strstart (d_ls x) = ls_strstart (d_ls s)
            /\ d_wrap x = d_wrap s /\ nin x <= nin s /\ (nin x < nin s -> lft x = 0) /\ (lft s = 0 -> lft x = 0)
            /\ (last0 <> 0 -> nin x = 0)).
  { intros x Cx Tx Sx Wx Bx Ax Nx Wrx Lx.
    assert (HL : last0 <> 0 -> f = Z_FINISH).
    { unfold last0. destruct (Z.eqb_spec f Z_FINISH) as [Ef|Ef]; [intros _; exact Ef|].
      cbn [andb]. intros N; exfalso; exact (N eq_refl). }
    assert (HL2 : last0 <> 0 -> len0 = left0 + avail).
    { unfold last0. destruct ((f =? Z_FINISH) && (len0 =? left0 + avail)) eqn:Q; [|intros N; exfalso; exact (N eq_refl)].
      intros _. apply andb_prop in Q. destruct Q as (_ & Q). apply Z.eqb_eq in Q. exact Q. }
    unfold SQ, av, nin, lft. rewrite Cx, Tx, Sx, Wx, Bx, Ax, Nx, Wrx, Lx. rewrite Q1, V1.
    repeat split; first [exact C | exact HL | lia]. }
  destruct (Z.eqb_spec len 0) as [EN|EN].
  - apply Fin; try assumption; [rewrite A2; lia | rewrite In2; lia].
  - destruct (rb_out' (d_wrap s2) len (d_strm s2)) as (O3 & A3).
    destruct (rb_len (d_wrap s2) len (d_strm s2)) as (R3 & _).
    pose proof (rb_exact (d_wrap s2) len (d_strm s2) ltac:(lia) ltac:(rewrite In2; lia)) as R4.
    apply Fin; kvs; cbn [zs_in zs_availout setZ_out setZ_availout setZ_totalout]; try assumption;
      [rewrite A3, A2; lia | rewrite In2 in R3; lia].
Qed.

Lemma dst_loop_q : forall n f g mb s last s1, GS g -> 1 <= mb <= dg_w_size g -> SQ g s ->
  av s < 5 * Z.of_nat n -> dst_loop n f mb s = (last, s1) ->
  SQ g s1 /\ ls_strstart (d_ls s1) = ls_strstart (d_ls s) /\ d_wrap s1 = d_wrap s /\ nin s1 <= nin s
  /\ (nin s1 < nin s -> lft s1 = 0) /\ (lft s = 0 -> lft s1 = 0)
  /\ ((last = 0 /\ BKp f mb s1) \/ (last <> 0 /\ f = Z_FINISH /\ nin s1 = 0))
  /\ av s1 <= av s.
Proof.
  induction n as [|n IH]; intros f g mb s last s1 Hg Hmb Hs Hn E.
  - exfalso. destruct Hs as (_ & _ & _ & _ & _ & _ & Ha & _). unfold av in Hn. change (Z.of_nat 0) with 0 in Hn. lia.
  - cbn [dst_loop] in E.
    destruct (dst_step f mb s) as [[brk l1] s2] eqn:Es.
    destruct (dst_step_q f g mb s brk l1 s2 Hg Hmb Hs Es)
      as [(-> & -> & B) | (-> & S2 & A2 & L2 & Ss2 & Wr2 & N2 & U2 & Z2 & NZ)].
    + cbv iota beta in E. injection E as <- <-. split; [exact Hs|]. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. split; [intros N; lia|]. split; [intros X; exact X|].
      split; [left; split; [reflexivity | exact B] | lia].
    + cbv iota beta in E. destruct (Z.eqb_spec l1 0) as [E0|E0].
      * destruct (IH f g mb s2 last s1 Hg Hmb S2 ltac:(rewrite Nat2Z.inj_succ in Hn; lia) E)
          as (S1 & Ss1 & Wr1 & N1 & U1 & Z1 & R1 & Av1).
        split; [exact S1|]. split; [congruence|]. split; [congruence|]. split; [lia|].
        split; [intros N; destruct (Z.lt_ge_cases (nin s2) (nin s)) as [L|L];
                [exact (Z1 (U2 L)) | exact (U1 ltac:(lia))]|].
        split; [intros X; exact (Z1 (Z2 X))|]. split; [exact R1 | lia].
      * injection E as <- <-. split; [exact S2|]. split; [exact Ss2|]. split; [exact Wr2|]. split; [exact N2|].
        split; [exact U2|]. split; [exact Z2|].
        split; [right; split; [exact E0|]; split; [exact (L2 E0) | exact (NZ E0)] | lia].
Qed.

(** ** 3. The bookkeeping after the loop *)

Lemma hw_q : forall g s, SQ g s -> SQ g (dst_highwater s) /\ lft (dst_highwater s) = lft s
  /\ av (dst_highwater s) = av s /\ nin (dst_highwater s) = nin s /\ hdr (dst_highwater s) = hdr s
  /\ d_wrap (dst_highwater s) = d_wrap s.
Proof.
  intros g s Hs. unfold dst_highwater. destruct (Z.ltb _ _); (split; [exact Hs|]); repeat split; reflexivity.
Qed.

Lemma wu_q : forall g used s1, GS g -> SQ g s1 -> 0 <= used -> (0 < used -> lft s1 = 0) ->
  SQ g (dst_highwater (dst_win_update g used s1)) /\ lft (dst_highwater (dst_win_update g used s1)) = lft s1
  /\ av (dst_highwater (dst_win_update g used s1)) = av s1 /\ nin (dst_highwater (dst_win_update g used s1)) = nin s1
  /\ hdr (dst_highwater (dst_win_update g used s1)) = hdr s1
  /\ d_wrap (dst_highwater (dst_win_update g used s1)) = d_wrap s1.
Proof.
  intros g used s1 Hg Hs Hu Hl.
  assert (W : SQ g (dst_win_update g used s1) /\ lft (dst_win_update g used s1) = lft s1
              /\ av (dst_win_update g used s1) = av s1 /\ nin (dst_win_update g used s1) = nin s1
              /\ hdr (dst_win_update g used s1) = hdr s1 /\ d_wrap (dst_win_update g used s1) = d_wrap s1).
  { unfold dst_win_update. destruct (Z.eqb_spec used 0) as [U0|U0]; [split; [exact Hs|]; repeat split; reflexivity|].
    cbv zeta. pose proof Hs as (C & Hq & Hv & Hws & Hbs & Hss & Ha & Hla). destruct Hg as (Gw & Gp).
    specialize (Hl ltac:(lia)). unfold lft in Hl.
    destruct (Z.leb_spec (dg_w_size g) used) as [U1|U1];
      [| destruct (Z.leb_spec (ls_windowsize (d_ls s1) - ls_strstart (d_ls s1)) used) as [U2|U2]];
      cbn [andb]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      unfold SQ, lft, av, nin, hdr; kvs; cbn [ts_bw set_matches];
      repeat split; first [assumption | reflexivity | lia]. }
  destruct W as (S & L & A & N & H & Wr).
  destruct (hw_q g _ S) as (S' & L' & A' & N' & H' & Wr').
  split; [exact S'|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; congruence.
Qed.

(** ** 4. The tail *)

Lemma tr_s4_q : forall g s3, GS g -> SQ g s3 ->
  SQ g (tr_s4 g s3) /\ lft (tr_s4 g s3) = lft s3 /\ av (tr_s4 g s3) = av s3 /\ nin (tr_s4 g s3) = nin s3
  /\ hdr (tr_s4 g s3) = hdr s3 /\ d_wrap (tr_s4 g s3) = d_wrap s3
  /\ snd (fst (tr_p g s3)) = ls_windowsize (d_ls (tr_s4 g s3)) - ls_strstart (d_ls (tr_s4 g s3))
  /\ (snd (fst (tr_p g s3)) < nin s3 -> ls_blockstart (d_ls (tr_s4 g s3)) <= dg_w_size g).
Proof.
  intros g s3 (Gw & Gp) (C & Hq & Hv & Hws & Hbs & Hss & Ha & Hla). unfold tr_s4, tr_p. cbv zeta.
  destruct (Z.ltb_spec (ls_windowsize (d_ls s3) - ls_strstart (d_ls s3)) (zlen (zs_in (d_strm s3)))) as [H1|H1];
  destruct (Z.leb_spec (dg_w_size g) (ls_blockstart (d_ls s3))) as [H2|H2]; cbn [andb fst snd];
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    unfold SQ, lft, av, nin, hdr; kvs; cbn [ts_bw set_matches];
    repeat split; first [assumption | reflexivity | lia].
Qed.

Lemma tr_s5_q : forall g s4 have, GS g -> SQ g s4 -> 0 <= have <= nin s4 ->
  have <= ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) ->
  SQ g (tr_s5 g s4 have) /\ lft (tr_s5 g s4 have) = lft s4 + have /\ av (tr_s5 g s4 have) = av s4
  /\ nin (tr_s5 g s4 have) = nin s4 - have /\ hdr (tr_s5 g s4 have) = hdr s4.
Proof.
  intros g s4 have Hg Hs Hh Hh2. pose proof Hs as (C & Hq & Hv & Hws & Hbs & Hss & Ha & Hla). unfold tr_s5.
  destruct (Z.eqb_spec have 0) as [H0|H0].
  - split; [exact Hs|]. unfold lft, nin. rewrite H0. repeat split; lia.
  - cbv zeta. destruct (rb_len (d_wrap s4) have (d_strm s4)) as (R1 & _).
    destruct (rb_out' (d_wrap s4) have (d_strm s4)) as (_ & A1).
    pose proof (rb_exact (d_wrap s4) have (d_strm s4) ltac:(lia) ltac:(unfold nin in Hh; lia)) as R2.
    unfold SQ, lft, av, nin, hdr. kvs. rewrite A1.
    repeat split; first [assumption | reflexivity | lia].
Qed.

Lemma tr_emit_q : forall f g mb s6 bs t', GS g ->
  (1 <= mb <= dg_w_size g /\ mb = Z.min (dg_pending_buf_size g - 5) (dg_w_size g)) -> SQ g s6 -> BKp f mb s6 ->
  (0 < nin s6 -> dg_w_size g <= lft s6) -> tr_emit f g s6 = (bs, t') -> FnFr f (av s6) bs t' /\ SK g t'.
Proof.
  intros f g mb s6 bs t' (Gw & Gp) (Hmb & Emb) Hs HB HE E.
  pose proof Hs as (C & Hq & Hv & Hws & Hbs & Hss & Ha & Hla).
  pose proof (hdr_rng s6 Hv) as Hh.
  assert (Hn0 : 0 <= nin s6) by apply zlen_nn.
  assert (Enin : nin s6 = zlen (zs_in (d_strm s6))) by reflexivity.
  unfold tr_emit in E. cbv zeta in E.
  set (h2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3) in E.
  assert (Eh : h2a = hdr s6) by reflexivity.
  rewrite !zmin_min' in E.
  set (h2 := Z.min (dg_pending_buf_size g - h2a) MAX_STORED) in E.
  assert (Eh2 : h2 = Z.min (dg_pending_buf_size g - h2a) 65535) by reflexivity.
  set (lf := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) in E.
  assert (Elf : lf = lft s6) by reflexivity.
  assert (Elf' : lf = ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) by reflexivity.
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c eqn:Ec end.
  2:{ injection E as <- <-.
      assert (Nf : ~ (0 < nin s6 \/ f = Z_FINISH)).
      { intros Hx. apply orb_false_iff in Ec. destruct Ec as (Ec1 & Ec2). apply Z.leb_gt in Ec1.
        destruct Hx as [Hx | Ff]; [pose proof (HE Hx); lia|].
        destruct (Z.eqb_spec (zlen (zs_in (d_strm s6))) 0) as [Z0|Z0]; [|pose proof (HE ltac:(lia)); lia].
        rewrite Ff in Ec2. replace (lf <=? h2) with true in Ec2 by (symmetry; apply Z.leb_le; lia).
        change (negb (Z_FINISH =? Z_NO_FLUSH)) with true in Ec2. change (Z_FINISH =? Z_FINISH) with true in Ec2.
        rewrite orb_true_r in Ec2. cbn in Ec2. discriminate Ec2. }
      split; [|exact (sq_sk g s6 Hs)].
      split; [intros _ N; exfalso; apply N; apply zlen_nil'; lia|].
      split; [intros D; discriminate D|].
      split; [intros Ff; exfalso; apply Nf; right; exact Ff | intros [D|D]; discriminate D]. }
  set (len := Z.min lf h2) in E.
  assert (Elen : len = Z.min lf h2) by reflexivity.
  set (last := if (f =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? lf) then 1 else 0) in E.
  injection E as <- <-.
  match goal with |- context [flush_pending ?X] => set (s7 := X) end.
  assert (Hv7 : bw_valid (ts_bw (d_ts s7)) = 0)
    by (unfold s7; cbn [d_ts setD_ts]; exact (proj1 (M2L0Step.st_hdr_vb _ _ _ _))).
  assert (Hz7 : zlen (bw_out (ts_bw (d_ts s7))) = h2a + len).
  { unfold s7. cbn [d_ts setD_ts]. rewrite M3L0Fill.st_len. rewrite (M2L0Step.st_hdr_len _ _ Hq ltac:(lia)).
    rewrite M1L0QuietW.wt_len by lia. reflexivity. }
  assert (A7 : zs_availout (d_strm s7) = zs_availout (d_strm s6)) by reflexivity.
  assert (I8 : zs_in (d_strm (flush_pending s7)) = zs_in (d_strm s6))
    by (rewrite (proj1 (proj2 (fp_parts s7))); reflexivity).
  (* the stored-corner fix: the drain fills the room, or the block (at least 6 bytes) fits in it and it is not the
     last block *)
  assert (A8 : (0 < nin s6 \/ f = Z_FINISH) -> zs_availout (d_strm (flush_pending s7)) = 0
               \/ (last = 0 /\ zs_availout (d_strm (flush_pending s7)) + 6 <= av s6)).
  { intros Hx.
    destruct (Z.le_gt_cases (zs_availout (d_strm s7)) (zlen (bw_out (ts_bw (d_ts s7))))) as [Le|Gt].
    - left. exact (fp_fill_le s7 Hv7 ltac:(rewrite A7; lia) Le).
    - right. rewrite Hz7, A7 in Gt.
      unfold BKp, av in HB. rewrite <- Eh, <- Elf in HB. rewrite <- Elf in HE.
      destruct (M1L0Step.fp_all s7 Hv7 ltac:(rewrite Hz7, A7; lia)) as (_ & _ & Af).
      split.
      + unfold last.
        destruct ((f =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? lf)) eqn:Q; [|reflexivity].
        exfalso. apply andb_prop in Q. destruct Q as (Q & Q3). apply andb_prop in Q. destruct Q as (Q1 & Q2).
        apply Z.eqb_eq in Q1, Q2, Q3. rewrite <- Enin in Q2.
        change Z_FINISH with 4 in *. lia.
      + unfold av. rewrite Af, Hz7, A7. change Z_FINISH with 4 in *. lia. }
  assert (Pz : forall l : list Z, l <> [] -> 0 < zlen l)
    by (intros [|a r] N; [exfalso; exact (N eq_refl) | unfold zlen; cbn [length]; lia]).
  assert (SK8 : SK g (flush_pending s7)).
  { destruct (fp_parts s7) as (FL & _ & _ & _ & _).
    assert (V8 : bw_valid (ts_bw (d_ts (flush_pending s7))) = 0)
      by (rewrite fp_valid; unfold bw_flush; rewrite Hv7; exact Hv7).
    destruct (oi_fp1 s7) as (_ & _ & R8). destruct (R8 ltac:(rewrite A7; lia)) as (A8' & _).
    assert (F7 : d_cfg s7 = d_cfg s6 /\ ls_windowsize (d_ls s7) = ls_windowsize (d_ls s6)
                 /\ ls_blockstart (d_ls s7) = ls_blockstart (d_ls s6) + len
                 /\ ls_strstart (d_ls s7) = ls_strstart (d_ls s6) /\ ls_lookahead (d_ls s7) = ls_lookahead (d_ls s6))
      by (unfold s7; kvs; repeat split; reflexivity).
    destruct F7 as (C7 & W7 & B7 & S7 & L7).
    unfold SK. rewrite fp_cfg, FL, V8, C7, W7, B7, S7, L7.
    repeat split; first [exact C | lia]. }
  split; [|exact SK8].
  split; [intros _ N; rewrite I8 in N; destruct (A8 (or_introl (Pz _ N))) as [A|(_ & A)];
          [left; exact A | right; exact A]|].
  split; [intros D; revert D; destruct (last =? 0); intros D; discriminate D|].
  split; [intros Ff; destruct (A8 (or_intror Ff)) as [A|(L0 & A)];
          [right; left; exact A | right; right; split; [rewrite L0; reflexivity | exact A]]|].
  intros Hb. destruct (Z.eqb_spec f Z_FINISH) as [Ef|N].
  - split; [exact Ef|]. split; [|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SK8))))))].
    assert (Lz : last <> 0) by (intros L0'; rewrite L0' in Hb; destruct Hb as [D|D]; cbn in D; discriminate D).
    assert (Nz : zlen (zs_in (d_strm s6)) = 0).
    { revert Lz. unfold last. destruct (zlen (zs_in (d_strm s6)) =? 0) eqn:Qz; [intros _; apply Z.eqb_eq in Qz; exact Qz|].
      rewrite andb_false_r. cbn. intros N0; exfalso; exact (N0 eq_refl). }
    rewrite I8. exact (zlen_nil' _ Nz).
  - exfalso.
    assert (L0 : last = 0)
      by (unfold last; destruct (f =? Z_FINISH) eqn:Ef'; [apply Z.eqb_eq in Ef'; exfalso; exact (N Ef') | reflexivity]).
    rewrite L0 in Hb. destruct Hb as [D|D]; cbn in D; discriminate D.
Qed.

Lemma tail_q : forall f g mb s3 bs t', GS g ->
  (1 <= mb <= dg_w_size g /\ mb = Z.min (dg_pending_buf_size g - 5) (dg_w_size g)) -> SQ g s3 -> BKp f mb s3 ->
  dst_tail f g s3 = (bs, t') -> FnFr f (av s3) bs t' /\ SK g t'.
Proof.
  intros f g mb s3 bs t' Hg Hmb Hs HB E. rewrite dst_tail_split in E.
  destruct (negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb f Z_FINISH) && _ && _) eqn:E0.
  - injection E as <- <-. split; [|exact (sq_sk g s3 Hs)]. apply andb_prop in E0. destruct E0 as (E0 & _). apply andb_prop in E0.
    destruct E0 as (E0 & E3). apply andb_prop in E0. destruct E0 as (_ & E2).
    apply negb_true_iff, Z.eqb_neq in E2. apply Z.eqb_eq in E3.
    split; [intros D; discriminate D|]. split; [intros _; exact (zlen_nil' _ E3)|].
    split; [intros F; exfalso; exact (E2 F) | intros [D|D]; discriminate D].
  - destruct (tr_s4_q g s3 Hg Hs) as (S4 & L4 & A4 & N4 & H4 & Wr4 & Hb4 & Bs4).
    set (s4 := tr_s4 g s3) in *.
    set (hb := snd (fst (tr_p g s3))) in *.
    set (hv := tr_have s4 hb) in *.
    assert (Ehv : hv = Z.min hb (nin s4)) by (unfold hv, tr_have; apply zmin_min').
    pose proof S4 as (_ & _ & _ & Hws4 & Hbs4 & Hss4 & _).
    assert (Hn4 : 0 <= nin s4) by apply zlen_nn.
    destruct (tr_s5_q g s4 hv Hg S4 ltac:(lia) ltac:(lia)) as (S5 & L5 & A5 & N5 & H5).
    set (s5 := tr_s5 g s4 hv) in *.
    destruct (hw_q g s5 S5) as (S6 & L6 & A6 & N6 & H6 & _).
    pose proof Hg as (Gw & Gp).
    assert (HB6 : BKp f mb (dst_highwater s5)).
    { unfold BKp in *. rewrite L6, A6, N6, H6, L5, A5, N5, H5, L4, A4, N4, H4. lia. }
    assert (HE6 : 0 < nin (dst_highwater s5) -> dg_w_size g <= lft (dst_highwater s5)).
    { intros Hp. rewrite N6, N5 in Hp. rewrite L6, L5. unfold lft.
      assert (Hhb : hv = hb) by lia.
      rewrite N4 in Hp. pose proof (Bs4 ltac:(lia)) as Bw. lia. }
    destruct (tr_emit_q f g mb (dst_highwater s5) bs t' Hg Hmb S6 HB6 HE6 E) as (F & K).
    rewrite A6, A5, A4 in F. exact (conj F K).
Qed.

(** ** 5. deflate_stored and the dispatch *)

Theorem deflate_stored_f : forall f s bs s', GS (d_cfg s) -> SQ (d_cfg s) s ->
  deflate_stored f s = (bs, s') -> FnFr f (av s) bs s' /\ SK (d_cfg s) s'.
Proof.
  intros f s bs s' Hg Hs E. unfold deflate_stored in E. cbv zeta in E.
  pose proof Hg as (Gw & Gp).
  set (mb := zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) in E.
  assert (Hmb : 1 <= mb <= dg_w_size (d_cfg s)) by (unfold mb; rewrite zmin_min'; lia).
  assert (Emb : mb = Z.min (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s)))
    by (unfold mb; apply zmin_min').
  assert (Hfuel : av s < 5 * Z.of_nat (Z.to_nat (zs_availout (d_strm s) / 5) + 3)).
  { pose proof Hs as (_ & _ & _ & _ & _ & _ & Ha & _). unfold av.
    rewrite Nat2Z.inj_add, Z2Nat.id by (apply Z.div_pos; lia). change (Z.of_nat 3) with 3.
    pose proof (Z.div_mod (zs_availout (d_strm s)) 5 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (zs_availout (d_strm s)) 5 ltac:(lia)) as Hm5. lia. }
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f mb s) as [last0 s1] eqn:El.
  cbn [fst snd] in E.
  destruct (dst_loop_q _ _ _ _ _ _ _ Hg Hmb Hs Hfuel El) as (S1 & Ss1 & Wr1 & N1 & U1 & Z1 & HR & Av1).
  set (used := zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) in E.
  assert (Hu : 0 <= used) by (unfold used; unfold nin in N1; lia).
  assert (Hul : 0 < used -> lft s1 = 0) by (intros P; apply U1; unfold used in P; unfold nin; lia).
  destruct (wu_q (d_cfg s) used s1 Hg S1 Hu Hul) as (S3 & L3 & A3 & N3 & H3 & _).
  destruct HR as [(L0 & B1) | (L1 & Ff & Nz)].
  - subst last0. change (negb (0 =? 0)) with false in E. cbv iota in E.
    assert (B3 : BKp f mb (dst_highwater (dst_win_update (d_cfg s) used s1))).
    { unfold BKp in *. rewrite L3, A3, N3, H3. exact B1. }
    destruct (tail_q f (d_cfg s) mb _ bs s' Hg (conj Hmb Emb) S3 B3 E) as (F & K).
    split; [|exact K]. refine (fnfr_le f _ _ bs s' _ F). rewrite A3. exact Av1.
  - destruct (negb (last0 =? 0)) eqn:En; [|apply negb_false_iff, Z.eqb_eq in En; exfalso; exact (L1 En)].
    injection E as <- <-. split; [|exact (sq_sk _ _ S3)].
    split; [intros D; discriminate D|]. split; [intros D; discriminate D|]. split; [intros _; left; reflexivity|].
    intros _. split; [exact Ff|]. split.
    + apply zlen_nil'. unfold nin in N3, Nz. lia.
    + destruct S3 as (_ & _ & _ & _ & _ & _ & _ & L). exact L.
Qed.

(** The match-length bound at a geometry: the slow one always, the fast one where the fast function runs *)
Definition MLc (g : DeflGeom) (ml la : Z) : Prop := MLs ml la /\ (cfg_func (dg_level g) = DfFast -> MLf ml la).

Lemma pgood_mlc : forall g, PGood (MLc g).
Proof.
  intros g. split.
  - intros ml la Hla Hml. unfold MLc, MLs, MLf. split; [lia | intros _; lia].
  - intros ml la la' Hle (A & B). unfold MLc, MLs, MLf in *. split; [lia | intros X; specialize (B X); lia].
Qed.

Theorem dispatch_f : forall f s bs s', LW s -> GS (d_cfg s) -> (dg_level (d_cfg s) = 0 -> SQ (d_cfg s) s) ->
  (dg_level (d_cfg s) <> 0 -> MLc (d_cfg s) (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s))) ->
  dispatch f s = (bs, s') ->
  FnFr f (zs_availout (d_strm s)) bs s' /\ LW s'
  /\ (dg_level (d_cfg s) <> 0 -> MLc (d_cfg s) (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')))
  /\ (dg_level (d_cfg s) = 0 -> SK (d_cfg s) s').
Proof.
  intros f s bs s' L G Q M' E. pose proof L as (Gk & _). unfold dispatch in E. cbv zeta in E.
  destruct (Z.eqb_spec (dg_level (d_cfg s)) 0) as [L0|L0]; [|pose proof (M' L0) as M].
  - destruct (deflate_stored_f f s bs s' G (Q L0) E) as (F & K).
    split; [exact F|]. split; [|split; [intros N; exfalso; exact (N L0) | intros _; exact K]].
    apply sk_lw; [rewrite (proj1 K); exact Gk | rewrite (proj1 K); exact K].
  - assert (Hk : FnF f bs s' /\ LW s' /\ MLc (d_cfg s) (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')) ->
                 FnFr f (zs_availout (d_strm s)) bs s' /\ LW s'
                 /\ (dg_level (d_cfg s) <> 0 -> MLc (d_cfg s) (ls_matchlen (d_ls s')) (ls_lookahead (d_ls s')))
                 /\ (dg_level (d_cfg s) = 0 -> SK (d_cfg s) s'))
      by (intros (F & Lw & Pm); split; [exact (fnfr_of _ _ _ _ F)|]; split; [exact Lw|];
          split; [intros _; exact Pm | intros X; exfalso; exact (L0 X)]).
    destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY).
    { exact (Hk (deflate_huff_f (MLc (d_cfg s)) f s bs s' (pgood_mlc _) L M E)). }
    destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE).
    { exact (Hk (deflate_rle_f (MLc (d_cfg s)) f s bs s' (pgood_mlc _) L M E)). }
    destruct (cfg_func (dg_level (d_cfg s))) eqn:Ef.
    + exfalso. unfold cfg_func in Ef. destruct (Z.eqb_spec (dg_level (d_cfg s)) 0) as [E0|E0]; [exact (L0 E0)|].
      destruct (Z.leb _ 3); discriminate Ef.
    + destruct M as (_ & Mf). destruct (deflate_fast_f f s bs s' L (Mf Ef) E) as (F & Lw & Pf).
      apply Hk. split; [exact F|]. split; [exact Lw|]. unfold MLc, MLs. split; [unfold MLf in Pf; lia | intros _; exact Pf].
    + destruct M as (Ms & _). destruct (deflate_slow_f f s bs s' L Ms E) as (F & Lw & Ps).
      apply Hk. split; [exact F|]. split; [exact Lw|]. unfold MLc. split; [exact Ps | intros X; rewrite Ef in X; discriminate X].
Qed.
