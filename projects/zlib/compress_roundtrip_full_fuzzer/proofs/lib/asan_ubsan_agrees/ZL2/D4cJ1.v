(** * ZL2.D4cJ1 —        D4c, part 4: every marker break is a J1 flush point (erratum 1), and a whole harness
      marker step ends on one.

    OWNER: g-residue (          ; mmap-port        /       , D4c and the step composition). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [dec_n_until]: D4cFold's in-place [dec_n] gives pc-inflate's erratum's [dec_until] (ZL2/J1FrameE1 draft r1,
      53c3f717): the remainder only reaches T's length at the last block, since every block takes at least one bit.
    - [marker_call_j1e1]: at a marker call's break, [J1FlushPoint1] (partial, sync and full).
    - [MStep] / [marker_step]: a harness marker step at RT's own calls (M2RunS's form): the step's input with the
      first call, then calls with no new input while the room fills, ending at the first call that leaves room.
      From M2's open state it ends in M2's open state with the data so far, on a J1FlushPoint1, and, at sync and
      full, on the frozen J1FlushPoint. The duplicate-flush exit never fires inside a step: the first call brings
      input, and a call that fills the room leaves last_flush at -1 ([D4cCall.marker_call_full]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Inv M2Open M2CallS M2Walk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark D4cCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame J1FrameE1.
(* J1FrameE2 (pc-inflate         ;           s4): a marker break's flush point is J1FlushPoint2 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1FrameE2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. dec_n gives the erratum's dec_until *)

Lemma dec_n_until_fuel : forall n bits acc r a fuel,
  dec_n n bits acc = Some (r, a) -> (n < fuel)%nat -> J1FrameE1.dec_until_fuel fuel (length r) bits acc = Some a.
Proof.
  induction n as [|n IH]; intros bits acc r a fuel H Hf; destruct fuel as [|f]; try lia; cbn [dec_n] in H.
  - injection H as -> ->. cbn [J1FrameE1.dec_until_fuel]. rewrite Nat.eqb_refl. reflexivity.
  - cbn [J1FrameE1.dec_until_fuel].
    destruct (dec_blk bits acc) as [[[[|] acc'] rem]|] eqn:E; try discriminate H.
    pose proof (dec_blk_shorter _ _ _ _ _ E) as L1. pose proof (dec_n_len _ _ _ _ _ H) as L2.
    replace (Nat.eqb (length bits) (length r)) with false by (symmetry; apply Nat.eqb_neq; lia).
    exact (IH rem acc' r a f H ltac:(lia)).
Qed.

Lemma dec_n_until : forall n bits r a, dec_n n bits [] = Some (r, a) -> J1FrameE1.dec_until (length r) bits [] = Some a.
Proof.
  intros n bits r a H. unfold J1FrameE1.dec_until. pose proof (dec_n_len _ _ _ _ _ H) as L.
  exact (dec_n_until_fuel n bits [] r a (S (length bits)) H ltac:(lia)).
Qed.

(** ** 2. A marker call's break is a J1FlushPoint2 (J1FrameE2; erratum 1's J1FlushPoint1 was too wide) *)

(** J1FrameE2's remainder walk is D4cFold's dec_n, constant for constant *)
Lemma dec_n_nb : forall n bits acc r a, dec_n n bits acc = Some (r, a) -> J1FrameE2.dec_nb n bits acc = Some (r, a).
Proof.
  induction n as [|n IH]; intros bits acc r a H; cbn [dec_n J1FrameE2.dec_nb] in *; [exact H|].
  destruct (dec_blk bits acc) as [[[fin acc1] rem]|]; [|exact H].
  destruct fin; [exact H|]. exact (IH _ _ _ _ H).
Qed.

(** _tr_align's 10 bits are J1FrameE2's marker *)
Lemma align_bits_mark : zwrite 3 2 ++ zwrite 7 0 = J1FrameE2.mark.
Proof. vm_compute. reflexivity. Qed.

(** J1FlushPoint2 from a marker point's parts (D4cMark / D4cCall / D4cChain's conclusions) *)
Lemma point_j1e2 : forall wbits hdr outT done body B T n,
  m1_hdr_ok wbits hdr -> outT = hdr ++ body -> bytes_bits body = B ++ T ->
  dec_n n (B ++ T) [] = Some (T, done) ->
  (exists j, (j <= 10)%nat /\ T = firstn j (zwrite 3 2 ++ zwrite 7 0)) ->
  J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) outT (length outT) done.
Proof.
  intros wbits hdr outT done body B T n Hh Eo Eb Hdn (j & Hj & ET).
  unfold J1FrameE2.J1FlushPoint2. rewrite (m1_hdr_hlen _ _ Hh), Eo.
  split; [rewrite length_app; lia|].
  exists B, T, n.
  rewrite skipn_app, Nat.sub_diag, skipn_all, app_nil_l, length_app.
  replace (length hdr + length body - length hdr)%nat with (length body) by lia.
  rewrite firstn_all.
  split; [exact Eb|].
  split; [exact (dec_n_nb n (B ++ T) [] T done Hdn)|].
  exists j. split; [exact Hj|]. rewrite ET, align_bits_mark. reflexivity.
Qed.

(** The name is kept (citers do not move); the flush point is J1FrameE2's. *)
Theorem marker_call_j1e1 : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 ->
  J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) (fed ++ extra).
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk.
  pose proof Ho as (Hh & _).
  destruct (marker_call_point wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk)
    as (body & B & T & n & Eo & Eb & Hdn & _ & _ & Hj).
  exact (point_j1e2 wbits hdr _ (fed ++ extra) body B T n Hh Eo Eb Hdn Hj).
Qed.

(** ** 3. A harness marker step *)

Inductive MStep (f : Z) : DSt -> list Z -> DSt -> Prop :=
| MS_break : forall t extra ao c t1,
    0 < ao ->
    deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    zs_availout (d_strm t1) <> 0 ->
    MStep f t extra t1
| MS_more : forall t extra ao c t1 t2,
    0 < ao ->
    deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    zs_availout (d_strm t1) = 0 ->
    MStep f t1 [] t2 ->
    MStep f t extra t2.

(** one marker call keeps M2's open state (M2Walk's two call lemmas, by the walk's speed) *)
Lemma marker_call_open : forall wbits t fed extra ao f c t1,
  m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_open wbits t1 (fed ++ extra).
Proof.
  intros wbits t fed extra ao f c t1 Ho Hex Hao Hf Hd.
  assert (Hm : mk_flush2 f) by (destruct Hf as [-> | [-> | ->]]; unfold mk_flush2; tauto).
  pose proof Ho as (hdr & its & slid & Ins & toks & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcfg & _).
  destruct Hcfg as (Hg & Hlv & _ & _).
  destruct (cfg_func (dg_level (d_cfg t))) eqn:Ecf.
  - exfalso. exact (cfg_not_stored (dg_level (d_cfg t)) ltac:(lia) Ecf).
  - exact (proj1 (m2_marker_call_fast_ok wbits t fed extra ao f c t1 Ho Hex Hao Hm Ecf Hd)).
  - exact (proj1 (m2_marker_call_slow_ok wbits t fed extra ao f c t1 Ho Hex Hao Hm Ecf Hd)).
Qed.

Lemma rank_neg1 : forall f, is_mark f -> RANK (-1) < RANK f.
Proof.
  intros f Hf. unfold RANK. destruct Hf as [-> | [-> | ->]]; cbv; reflexivity.
Qed.

Theorem marker_step : forall f t extra t', MStep f t extra t' ->
  forall wbits fed,
    m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> is_mark f ->
    (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
    m2_open wbits t' (fed ++ extra)
    /\ J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t')) (length (zs_out (d_strm t')))
         (fed ++ extra)
    /\ ((f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH) ->
        J1Frame.J1FlushPoint (j1f_of_wbits wbits) (zs_out (d_strm t')) (length (zs_out (d_strm t')))
          (fed ++ extra)).
Proof.
  intros f t extra t' H. induction H as [t extra ao c t1 Hao Hd Hbrk | t extra ao c t1 t2 Hao Hd Hz Hrest IH];
    intros wbits fed Ho Hex Hf Hnd.
  - destruct (m2_open_w_of _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
    split.
    { destruct (marker_call_break wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hf Hnd Hd Hbrk)
        as (its0 & m & slid' & Ins' & Hw' & _).
      exact (m2_open_of_w _ _ _ _ _ _ _ _ Hw'). }
    split; [exact (marker_call_j1e1 wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hf Hnd Hd Hbrk)|].
    intros Hsf. exact (marker_call_j1_aligned wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hsf Hnd Hd Hbrk).
  - destruct (m2_open_w_of _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
    pose proof (marker_call_open wbits t fed extra ao f c t1 Ho Hex Hao Hf Hd) as Ho1.
    pose proof (marker_call_full wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hf Hd Hz) as Hlf.
    destruct (IH wbits (fed ++ extra) Ho1 (Forall_nil _) Hf ltac:(right; rewrite Hlf; exact (rank_neg1 f Hf)))
      as (A & B & C).
    rewrite app_nil_r in A, B, C.
    exact (conj A (conj B C)).
Qed.
