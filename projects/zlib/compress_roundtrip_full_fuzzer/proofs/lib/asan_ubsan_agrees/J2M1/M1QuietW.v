(** * J2M1.M1QuietW — from a live state (not FINISH_STATE), a Z_FINISH call with room writes at least one byte
      (       ,           ;        's        FIN1, for gz_comp's first Z_FINISH call, whose write-out waits)

    Part A, class-free ([deflate_w]): a Z_FINISH call that returns Z_STREAM_END from a state not at FINISH_STATE with
    a positive wrap left less room than it found, or none.  Its one class fact is [DispMono]: the compression
    function never grows the room and keeps the wrap.  The trailer always writes when there is room
    ([trailer_w]: it queues 4 or 8 bytes, then drains).
    Part B ([fin1_inv]): with M1Quiet's quiet call (Z_STREAM_END, or no room left), any invariant of M1's shape whose
    init and open states give [MonoOk] has [fin1_at]: the room shrinks and [zs_out] grows ([deflate_cons]: every
    byte written is paid from the room).  Instances SF0 ([m1_fin1]), huff, rle; the session form [rt_sess_fin1_cls];
    every configuration given level 0's piece. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6RawLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Frame M1Calls M1Run M1Hdr M1Keep M1Keep3 M1Start M1ClsHR M1Kit M1HuffCalls M1RleCalls M1FaceHR
  M1Quiet M1QuietHR.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Part A, class-free *)

Lemma ok_ne_end : Z_OK <> Z_STREAM_END.
Proof. unfold Z_OK, Z_STREAM_END. discriminate. Qed.

Lemma flush_pending_le : forall s, 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm (flush_pending s)) <= zs_availout (d_strm s) /\ 0 <= zs_availout (d_strm (flush_pending s)).
Proof. intros s Ha. destruct (flush_pending_avail s Ha) as (E1 & E2 & E3). split; lia. Qed.

Lemma flush_pending_dec : forall s, 0 < zs_availout (d_strm s) ->
  bw_out (ts_bw (tr_flush_bits (d_ts s))) <> [] ->
  zs_availout (d_strm (flush_pending s)) < zs_availout (d_strm s).
Proof.
  intros s Ha Hne.
  assert (Hpd : 0 < zlen (bw_out (ts_bw (tr_flush_bits (d_ts s))))).
  { destruct (bw_out (ts_bw (tr_flush_bits (d_ts s)))) as [|x l]; [exfalso; exact (Hne eq_refl)|].
    unfold zlen. cbn [length]. lia. }
  unfold flush_pending. cbv zeta.
  set (pd := bw_out (ts_bw (tr_flush_bits (d_ts s)))) in *.
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen pd)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (zs_availout (d_strm s)) 0) as [E0|E0]; [lia|].
    cbn [d_strm setD_strm setD_ts setZ_out setZ_availout setZ_totalout zs_availout]. lia.
  - destruct (Z.eqb_spec (zlen pd) 0) as [E0|E0]; [lia|].
    cbn [d_strm setD_strm setD_ts setZ_out setZ_availout setZ_totalout zs_availout]. lia.
Qed.

Lemma flush_bits_nonempty : forall ts, bw_out (ts_bw ts) <> [] -> bw_out (ts_bw (tr_flush_bits ts)) <> [].
Proof.
  intros ts H. unfold tr_flush_bits. cbn [ts_bw set_bw]. destruct (bw_flush_out_pre (ts_bw ts)) as (x & Ex).
  rewrite Ex. intros N. apply app_eq_nil in N. exact (H (proj1 N)).
Qed.

Lemma put_byte_nonempty : forall v ts, bw_out (ts_bw (put_byte v ts)) <> [].
Proof.
  intros v ts. unfold put_byte. cbn [ts_bw set_bw]. rewrite bw_put_byte_out.
  intros N. apply app_eq_nil in N. destruct N as [_ N]. discriminate N.
Qed.

Lemma putShortMSB_nonempty : forall b ts, bw_out (ts_bw (putShortMSB b ts)) <> [].
Proof.
  intros b ts. unfold putShortMSB. cbn [ts_bw set_bw]. rewrite bw_put_byte_out.
  intros N. apply app_eq_nil in N. destruct N as [_ N]. discriminate N.
Qed.

(** The trailer queues 4 or 8 bytes, then drains: with room, it writes. *)
Lemma trailer_w : forall s c t1, 0 <= zs_availout (d_strm s) -> deflate_trailer s = DfRet c t1 ->
  zs_availout (d_strm t1) <= zs_availout (d_strm s) /\ 0 <= zs_availout (d_strm t1)
  /\ (0 < zs_availout (d_strm s) -> zs_availout (d_strm t1) < zs_availout (d_strm s)).
Proof.
  intros s c t1 Ha E. unfold deflate_trailer in E. cbv zeta in E.
  match type of E with context [flush_pending (setD_ts ?T s)] =>
    assert (Hne : bw_out (ts_bw (tr_flush_bits (d_ts (setD_ts T s)))) <> []);
    [ cbn [d_ts setD_ts]; apply flush_bits_nonempty; destruct (Z.eqb (d_wrap s) 2);
      [apply put_byte_nonempty | apply putShortMSB_nonempty]
    | assert (Ha1 : 0 <= zs_availout (d_strm (setD_ts T s))) by exact Ha;
      destruct (flush_pending_le _ Ha1) as (Hle & Hnn);
      pose proof (fun H => flush_pending_dec (setD_ts T s) H Hne) as Hdec;
      set (s1 := flush_pending (setD_ts T s)) in E, Hle, Hnn, Hdec ] end.
  assert (Ht : zs_availout (d_strm t1) = zs_availout (d_strm s1))
    by (destruct (Z.ltb 0 (d_wrap s1)); injection E as _ <-; reflexivity).
  rewrite Ht. split; [exact Hle|]. split; [exact Hnn|]. exact Hdec.
Qed.

(** What the compression function promises (every RT walk does): no new room, the same wrap, and every byte it
    writes is paid from the room. *)
Definition DispMono (s : DSt) : Prop :=
  forall bs sa, dispatch Z_FINISH s = (bs, sa) ->
    zs_availout (d_strm sa) <= zs_availout (d_strm s) /\ 0 <= zs_availout (d_strm sa) /\ d_wrap sa = d_wrap s
    /\ zlen (zs_out (d_strm sa)) + zs_availout (d_strm sa) = zlen (zs_out (d_strm s)) + zs_availout (d_strm s).

Definition MonoOk (x : DSt) : Prop := d_status x <> FINISH_STATE /\ 0 < d_wrap x /\ DispMono x.

Lemma run_w : forall s c t1, 0 <= zs_availout (d_strm s) -> MonoOk s ->
  deflate_run Z_FINISH s = DfRet c t1 -> c = Z_STREAM_END ->
  zs_availout (d_strm t1) < zs_availout (d_strm s) \/ zs_availout (d_strm t1) = 0.
Proof.
  intros s c t1 Ha (Hs & Hw & HD) E Ec. unfold deflate_run in E. cbv zeta in E.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in E. cbn [negb andb] in E.
  change (Z.eqb Z_FINISH Z_FINISH) with true in E. cbn [negb] in E.
  change (Z.eqb Z_FINISH Z_PARTIAL_FLUSH) with false in E. change (Z.eqb Z_FINISH Z_BLOCK) with false in E.
  change (Z.eqb Z_FINISH Z_FULL_FLUSH) with false in E. cbn [negb] in E.
  destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)
            || negb (Z.eqb (d_status s) FINISH_STATE)) eqn:Ecd; cbv iota in E.
  - destruct (dispatch Z_FINISH s) as [bs sa] eqn:Ed.
    destruct (HD bs sa Ed) as (Hle & Hnn & Hwr & _).
    destruct bs; cbv iota zeta in E.
    + injection E as <- _. exfalso. exact (ok_ne_end Ec).
    + set (sc := setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa) in E.
      assert (Hsc : zs_availout (d_strm sc) = zs_availout (d_strm sa)) by reflexivity.
      assert (Hac : 0 <= zs_availout (d_strm sc)) by (rewrite Hsc; exact Hnn).
      destruct (flush_pending_le sc Hac) as (Hle2 & Hnn2).
      destruct (Z.eqb (zs_availout (d_strm (flush_pending sc))) 0) eqn:Ez.
      * injection E as <- <-. right. cbn [d_strm setD_lastflush]. apply Z.eqb_eq. exact Ez.
      * destruct (Z.leb (d_wrap (flush_pending sc)) 0) eqn:Ew.
        -- exfalso. destruct (flush_pending_frame sc) as (_ & _ & Ewr & _).
           apply Z.leb_le in Ew. rewrite Ewr in Ew. change (d_wrap sc) with (d_wrap sa) in Ew. lia.
        -- destruct (trailer_w _ c t1 Hnn2 E) as (T1 & T2 & T3).
           destruct (Z.eq_dec (zs_availout (d_strm (flush_pending sc))) 0) as [E0|E0].
           ++ right. lia.
           ++ left. assert (H3 : zs_availout (d_strm t1) < zs_availout (d_strm (flush_pending sc))) by (apply T3; lia).
              lia.
    + injection E as <- _. exfalso. exact (ok_ne_end Ec).
    + destruct (Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0) eqn:Ew.
      * exfalso. apply Z.leb_le in Ew. change (d_wrap (setD_status FINISH_STATE sa)) with (d_wrap sa) in Ew. lia.
      * assert (Hsf : zs_availout (d_strm (setD_status FINISH_STATE sa)) = zs_availout (d_strm sa)) by reflexivity.
        assert (Haf : 0 <= zs_availout (d_strm (setD_status FINISH_STATE sa))) by (rewrite Hsf; exact Hnn).
        destruct (trailer_w _ c t1 Haf E) as (T1 & T2 & T3).
        destruct (Z.eq_dec (zs_availout (d_strm sa)) 0) as [E0|E0].
        -- right. lia.
        -- left. assert (H3 : zs_availout (d_strm t1) < zs_availout (d_strm (setD_status FINISH_STATE sa)))
             by (apply T3; lia).
           lia.
  - exfalso. apply Hs.
    apply orb_false_elim in Ecd. destruct Ecd as [_ Ecd]. apply negb_false_iff in Ecd. apply Z.eqb_eq in Ecd.
    exact Ecd.
Qed.

Lemma body_w : forall s c t1, 0 <= zs_availout (d_strm s) -> d_status s <> FINISH_STATE ->
  MonoOk (body_run_state s) ->
  deflate_body Z_FINISH s = DfRet c t1 -> c = Z_STREAM_END ->
  zs_availout (d_strm t1) < zs_availout (d_strm s) \/ zs_availout (d_strm t1) = 0.
Proof.
  intros s c t1 Ha Hs HM E Ec. unfold deflate_body in E. unfold body_run_state in HM. cbv zeta in E, HM.
  rewrite (proj2 (Z.eqb_neq _ _) Hs) in E. cbn [andb] in E. cbv iota in E.
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s)
    in E, HM.
  assert (Hz0 : zs_availout (d_strm s0) = zs_availout (d_strm s)) by (unfold s0; destruct (_ && _); reflexivity).
  assert (Ha0 : 0 <= zs_availout (d_strm s0)) by lia.
  destruct (Z.eqb (d_status s0) INIT_STATE).
  - assert (Hz : zs_availout (d_strm (zlib_header s0)) = zs_availout (d_strm s0)) by reflexivity.
    assert (Ha1 : 0 <= zs_availout (d_strm (zlib_header s0))) by lia.
    destruct (flush_pending_le _ Ha1) as (Hle & Hnn).
    destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (zlib_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
    + destruct (run_w _ c t1 Hnn HM E Ec) as [H|H]; [left; lia | right; exact H].
    + injection E as <- _. exfalso. exact (ok_ne_end Ec).
  - destruct (Z.eqb (d_status s0) GZIP_STATE).
    + assert (Hz : zs_availout (d_strm (gzip_header s0)) = zs_availout (d_strm s0)) by reflexivity.
      assert (Ha1 : 0 <= zs_availout (d_strm (gzip_header s0))) by lia.
      destruct (flush_pending_le _ Ha1) as (Hle & Hnn).
      destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (gzip_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
      * destruct (run_w _ c t1 Hnn HM E Ec) as [H|H]; [left; lia | right; exact H].
      * injection E as <- _. exfalso. exact (ok_ne_end Ec).
    + destruct (run_w s0 c t1 Ha0 HM E Ec) as [H|H]; [left; lia | right; exact H].
Qed.

Theorem deflate_w : forall t0 c t1, 0 < zs_availout (d_strm t0) -> d_status t0 <> FINISH_STATE ->
  (bw_out (ts_bw (d_ts t0)) = [] -> MonoOk (body_run_state (setD_lastflush Z_FINISH t0))) ->
  (bw_out (ts_bw (d_ts t0)) <> [] -> MonoOk (body_run_state (flush_pending (setD_lastflush Z_FINISH t0)))) ->
  deflate Z_FINISH t0 = DfRet c t1 -> c = Z_STREAM_END ->
  zs_availout (d_strm t1) < zs_availout (d_strm t0) \/ zs_availout (d_strm t1) = 0.
Proof.
  intros t0 c t1 Hao Hs HM0 HM1 E Ec. unfold deflate in E.
  change (Z.ltb Z_BLOCK Z_FINISH || Z.ltb Z_FINISH 0) with false in E. cbv iota in E.
  change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in E. rewrite andb_false_r in E. cbv iota in E.
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in E.
  set (s0 := setD_lastflush Z_FINISH t0) in E, HM0, HM1.
  assert (Hav0 : zs_availout (d_strm s0) = zs_availout (d_strm t0)) by reflexivity.
  assert (Ha0 : 0 <= zs_availout (d_strm s0)) by lia.
  assert (Hs0 : d_status s0 <> FINISH_STATE) by exact Hs.
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0) eqn:Ez; cbn [negb] in E; cbv iota in E.
  - assert (Hnil : bw_out (ts_bw (d_ts t0)) = []).
    { apply Z.eqb_eq in Ez. unfold zlen in Ez. change (d_ts s0) with (d_ts t0) in Ez.
      apply length_zero_iff_nil. lia. }
    rewrite andb_false_r in E. cbv iota in E.
    destruct (body_w s0 c t1 Ha0 Hs0 (HM0 Hnil) E Ec) as [H|H]; [left; lia | right; exact H].
  - assert (Hne : bw_out (ts_bw (d_ts t0)) <> []).
    { intros N. change (d_ts s0) with (d_ts t0) in Ez. rewrite N in Ez. cbn in Ez. discriminate Ez. }
    destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0) eqn:Ea.
    + injection E as <- <-. right. cbn [d_strm setD_lastflush]. apply Z.eqb_eq. exact Ea.
    + destruct (flush_pending_frame s0) as (_ & _ & _ & Est & _).
      destruct (flush_pending_le s0 Ha0) as (Hle & Hnn).
      assert (Hs1 : d_status (flush_pending s0) <> FINISH_STATE) by (rewrite Est; exact Hs0).
      destruct (body_w (flush_pending s0) c t1 Hnn Hs1 (HM1 Hne) E Ec) as [H|H]; [left; lia | right; exact H].
Qed.

(** Conservation: every byte the call writes is paid from the room. *)
Lemma fp_cons : forall s, 0 <= zs_availout (d_strm s) ->
  zlen (zs_out (d_strm (flush_pending s))) + zs_availout (d_strm (flush_pending s))
  = zlen (zs_out (d_strm s)) + zs_availout (d_strm s).
Proof. intros s Ha. destruct (flush_pending_avail s Ha) as (E1 & _ & _). lia. Qed.

Lemma trailer_cons : forall s c t1, 0 <= zs_availout (d_strm s) -> deflate_trailer s = DfRet c t1 ->
  zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm s)) + zs_availout (d_strm s).
Proof.
  intros s c t1 Ha E. unfold deflate_trailer in E. cbv zeta in E.
  match type of E with context [flush_pending (setD_ts ?T s)] =>
    assert (Ha1 : 0 <= zs_availout (d_strm (setD_ts T s))) by exact Ha;
    pose proof (fp_cons _ Ha1) as Hc;
    set (s1 := flush_pending (setD_ts T s)) in E, Hc end.
  assert (Ht : zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1)
               = zlen (zs_out (d_strm s1)) + zs_availout (d_strm s1))
    by (destruct (Z.ltb 0 (d_wrap s1)); injection E as _ <-; reflexivity).
  rewrite Ht. exact Hc.
Qed.

Lemma run_cons : forall s c t1, 0 <= zs_availout (d_strm s) -> DispMono s ->
  deflate_run Z_FINISH s = DfRet c t1 ->
  zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm s)) + zs_availout (d_strm s).
Proof.
  intros s c t1 Ha HD E. unfold deflate_run in E. cbv zeta in E.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in E. cbn [negb andb] in E.
  change (Z.eqb Z_FINISH Z_FINISH) with true in E. cbn [negb] in E.
  change (Z.eqb Z_FINISH Z_PARTIAL_FLUSH) with false in E. change (Z.eqb Z_FINISH Z_BLOCK) with false in E.
  change (Z.eqb Z_FINISH Z_FULL_FLUSH) with false in E. cbn [negb] in E.
  destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)
            || negb (Z.eqb (d_status s) FINISH_STATE)) eqn:Ecd; cbv iota in E.
  - destruct (dispatch Z_FINISH s) as [bs sa] eqn:Ed.
    destruct (HD bs sa Ed) as (Hle & Hnn & Hwr & Hc).
    destruct bs; cbv iota zeta in E.
    + injection E as _ <-. rewrite <- Hc.
      destruct (Z.eqb (zs_availout (d_strm sa)) 0); reflexivity.
    + set (sc := setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa) in E.
      assert (Hsc : zlen (zs_out (d_strm sc)) + zs_availout (d_strm sc)
                    = zlen (zs_out (d_strm sa)) + zs_availout (d_strm sa)) by reflexivity.
      assert (Hac : 0 <= zs_availout (d_strm sc)) by exact Hnn.
      pose proof (fp_cons sc Hac) as Hf.
      destruct (flush_pending_le sc Hac) as (_ & Hnn2).
      destruct (Z.eqb (zs_availout (d_strm (flush_pending sc))) 0) eqn:Ez.
      * injection E as _ <-. cbn [d_strm setD_lastflush]. lia.
      * destruct (Z.leb (d_wrap (flush_pending sc)) 0).
        -- injection E as _ <-. cbn [d_strm setD_lastflush setD_status setD_wrap]. lia.
        -- pose proof (trailer_cons _ c t1 Hnn2 E) as T. lia.
    + injection E as _ <-. rewrite <- Hc.
      destruct (Z.eqb (zs_availout (d_strm sa)) 0); reflexivity.
    + destruct (Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0).
      * injection E as _ <-. cbn [d_strm setD_lastflush setD_status setD_wrap]. lia.
      * assert (Haf : 0 <= zs_availout (d_strm (setD_status FINISH_STATE sa))) by exact Hnn.
        pose proof (trailer_cons _ c t1 Haf E) as T.
        change (zs_out (d_strm (setD_status FINISH_STATE sa))) with (zs_out (d_strm sa)) in T.
        change (zs_availout (d_strm (setD_status FINISH_STATE sa))) with (zs_availout (d_strm sa)) in T. lia.
  - destruct (Z.leb (d_wrap s) 0).
    + injection E as _ <-. cbn [d_strm setD_lastflush setD_status setD_wrap]. reflexivity.
    + exact (trailer_cons _ c t1 Ha E).
Qed.

Lemma body_cons : forall s c t1, 0 <= zs_availout (d_strm s) -> d_status s <> FINISH_STATE ->
  DispMono (body_run_state s) -> deflate_body Z_FINISH s = DfRet c t1 ->
  zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm s)) + zs_availout (d_strm s).
Proof.
  intros s c t1 Ha Hs HD E. unfold deflate_body in E. unfold body_run_state in HD. cbv zeta in E, HD.
  rewrite (proj2 (Z.eqb_neq _ _) Hs) in E. cbn [andb] in E. cbv iota in E.
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s)
    in E, HD.
  assert (Hz0 : zlen (zs_out (d_strm s0)) + zs_availout (d_strm s0) = zlen (zs_out (d_strm s)) + zs_availout (d_strm s))
    by (unfold s0; destruct (_ && _); reflexivity).
  assert (Ha0 : 0 <= zs_availout (d_strm s0)) by (unfold s0; destruct (_ && _); exact Ha).
  destruct (Z.eqb (d_status s0) INIT_STATE).
  - assert (Hz : zlen (zs_out (d_strm (zlib_header s0))) + zs_availout (d_strm (zlib_header s0))
                 = zlen (zs_out (d_strm s0)) + zs_availout (d_strm s0)) by reflexivity.
    assert (Ha1 : 0 <= zs_availout (d_strm (zlib_header s0))) by exact Ha0.
    pose proof (fp_cons _ Ha1) as Hf.
    destruct (flush_pending_le _ Ha1) as (_ & Hnn).
    destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (zlib_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
    + pose proof (run_cons _ c t1 Hnn HD E) as R. lia.
    + injection E as _ <-. cbn [d_strm setD_lastflush]. lia.
  - destruct (Z.eqb (d_status s0) GZIP_STATE).
    + assert (Hz : zlen (zs_out (d_strm (gzip_header s0))) + zs_availout (d_strm (gzip_header s0))
                   = zlen (zs_out (d_strm s0)) + zs_availout (d_strm s0)) by reflexivity.
      assert (Ha1 : 0 <= zs_availout (d_strm (gzip_header s0))) by exact Ha0.
      pose proof (fp_cons _ Ha1) as Hf.
      destruct (flush_pending_le _ Ha1) as (_ & Hnn).
      destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (gzip_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
      * pose proof (run_cons _ c t1 Hnn HD E) as R. lia.
      * injection E as _ <-. cbn [d_strm setD_lastflush]. lia.
    + pose proof (run_cons s0 c t1 Ha0 HD E) as R. lia.
Qed.

Theorem deflate_cons : forall t0 c t1, 0 < zs_availout (d_strm t0) -> d_status t0 <> FINISH_STATE ->
  (bw_out (ts_bw (d_ts t0)) = [] -> DispMono (body_run_state (setD_lastflush Z_FINISH t0))) ->
  (bw_out (ts_bw (d_ts t0)) <> [] -> DispMono (body_run_state (flush_pending (setD_lastflush Z_FINISH t0)))) ->
  deflate Z_FINISH t0 = DfRet c t1 ->
  zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm t0)) + zs_availout (d_strm t0).
Proof.
  intros t0 c t1 Hao Hs HD0 HD1 E. unfold deflate in E.
  change (Z.ltb Z_BLOCK Z_FINISH || Z.ltb Z_FINISH 0) with false in E. cbv iota in E.
  change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in E. rewrite andb_false_r in E. cbv iota in E.
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in E.
  set (s0 := setD_lastflush Z_FINISH t0) in E, HD0, HD1.
  assert (Hc0 : zlen (zs_out (d_strm s0)) + zs_availout (d_strm s0) = zlen (zs_out (d_strm t0)) + zs_availout (d_strm t0))
    by reflexivity.
  assert (Ha0 : 0 <= zs_availout (d_strm s0)) by (unfold s0; cbn [d_strm setD_lastflush]; lia).
  assert (Hs0 : d_status s0 <> FINISH_STATE) by exact Hs.
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0) eqn:Ez; cbn [negb] in E; cbv iota in E.
  - assert (Hnil : bw_out (ts_bw (d_ts t0)) = []).
    { apply Z.eqb_eq in Ez. unfold zlen in Ez. change (d_ts s0) with (d_ts t0) in Ez.
      apply length_zero_iff_nil. lia. }
    rewrite andb_false_r in E. cbv iota in E.
    pose proof (body_cons s0 c t1 Ha0 Hs0 (HD0 Hnil) E) as B. lia.
  - assert (Hne : bw_out (ts_bw (d_ts t0)) <> []).
    { intros N. change (d_ts s0) with (d_ts t0) in Ez. rewrite N in Ez. cbn in Ez. discriminate Ez. }
    pose proof (fp_cons s0 Ha0) as Hf.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0) eqn:Ea.
    + injection E as _ <-. cbn [d_strm setD_lastflush]. lia.
    + destruct (flush_pending_frame s0) as (_ & _ & _ & Est & _).
      destruct (flush_pending_le s0 Ha0) as (_ & Hnn).
      assert (Hs1 : d_status (flush_pending s0) <> FINISH_STATE) by (rewrite Est; exact Hs0).
      pose proof (body_cons (flush_pending s0) c t1 Hnn Hs1 (HD1 Hne) E) as B. lia.
Qed.

(** ** 2. Part B: with the quiet call, any invariant of M1's shape *)

Definition fin1_at (inv : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed extra ao c t1, 0 <= wbits -> inv wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
    d_status t <> FINISH_STATE -> 0 < ao ->
    deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    zs_availout (d_strm t1) < ao /\ zlen (zs_out (d_strm t)) < zlen (zs_out (d_strm t1)).

Theorem fin1_inv : forall (ini opn : Z -> DSt -> list Z -> Prop),
  (forall wbits t fed extra ao, m1_wb_ok wbits -> 0 <= wbits -> ini wbits t fed ->
     Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
     bw_out (ts_bw (d_ts t)) = []
     /\ MonoOk (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))) ->
  (forall wbits t fed extra ao, 0 <= wbits -> opn wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
     MonoOk (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
     /\ MonoOk (body_run_state (flush_pending (setD_lastflush Z_FINISH
                                                (next_call_rt t (zs_in (d_strm t) ++ extra) ao))))) ->
  forall inv, inv = (fun wbits t fed => m1_wb_ok wbits
                               /\ (ini wbits t fed \/ opn wbits t fed \/ m1_closing wbits t fed \/ m1_fin wbits t fed
                                   \/ m1_dead wbits t fed)) ->
  quiet_at inv -> fin1_at inv.
Proof.
  intros ini opn Hini Hopn inv -> Hq wbits t fed extra ao c t1 Hnn Hinv Hx Hs Hao E.
  assert (Hnd : d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) by (intros H; exfalso; exact (Hs H)).
  pose proof (Hq wbits t fed extra ao c t1 Hinv Hx Hnd Hao E) as HQ.
  destruct Hinv as (Hw & Hst).
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in E.
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  assert (Hao0 : 0 < zs_availout (d_strm t0)) by lia.
  assert (Hs0 : d_status t0 <> FINISH_STATE) by exact Hs.
  assert (Hout0 : zs_out (d_strm t0) = zs_out (d_strm t)) by reflexivity.
  destruct Hst as [Hi | [Ho | [Hc | [Hf | Hd]]]].
  - destruct (Hini wbits t fed extra ao Hw Hnn Hi Hx Hao) as (Hbw & HM).
    assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by exact Hbw.
    pose proof (deflate_cons t0 c t1 Hao0 Hs0 (fun _ => proj2 (proj2 HM)) (fun Hne => False_ind _ (Hne Hbw0)) E)
      as Hc0.
    rewrite Hout0 in Hc0.
    assert (Hlt : zs_availout (d_strm t1) < ao).
    { destruct HQ as [Ec | Ea]; [|lia].
      destruct (deflate_w t0 c t1 Hao0 Hs0 (fun _ => HM) (fun Hne => False_ind _ (Hne Hbw0)) E Ec) as [H|H]; lia. }
    split; lia.
  - destruct (Hopn wbits t fed extra ao Hnn Ho Hx Hao) as (HM0 & HM1).
    pose proof (deflate_cons t0 c t1 Hao0 Hs0 (fun _ => proj2 (proj2 HM0)) (fun _ => proj2 (proj2 HM1)) E) as Hc0.
    rewrite Hout0 in Hc0.
    assert (Hlt : zs_availout (d_strm t1) < ao).
    { destruct HQ as [Ec | Ea]; [|lia].
      destruct (deflate_w t0 c t1 Hao0 Hs0 (fun _ => HM0) (fun _ => HM1) E Ec) as [H|H]; lia. }
    split; lia.
  - exfalso. pose proof Hc as (_ & _ & _ & _ & Hs' & _). exact (Hs Hs').
  - exfalso. pose proof Hf as (_ & _ & _ & Hs' & _). exact (Hs Hs').
  - exfalso. destruct Hd as (Hs' & _). exact (Hs Hs').
Qed.

(** ** 3. Class SF0 *)

(** SwStep's EvChain pays every byte from the room ([evchain_avail]'s third clause, as an equality). *)
Lemma evchain_cons : forall evs bw out avo bw' out' avo',
  EvChain evs bw out avo bw' out' avo' -> 0 <= avo -> zlen out' + avo' = zlen out + avo.
Proof.
  induction evs as [|ev r IH]; intros bw out avo bw' out' avo' HCh Ha; cbn [EvChain] in HCh.
  - destruct HCh as (Eb & Eo & Ea). subst. reflexivity.
  - destruct HCh as (Hbw & Hout & Havo & HCh').
    destruct (fbo_avail (fe_last ev) (fe_s ev) ltac:(rewrite Havo; exact Ha)) as (E1 & E2 & E3).
    pose proof (IH _ _ _ _ _ _ HCh' E2) as I.
    rewrite Hout, Havo in E1. lia.
Qed.

Lemma m1_wrap_pos : forall wbits, 0 <= wbits -> 0 < m1_wrap wbits.
Proof. exact m1_wrap_pos0. Qed.

Lemma dispmono_sf0 : forall g wrap slid Ins toks x, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> DsInv g wrap slid Ins toks x ->
  m1_cfg_ok (d_cfg x) -> m1_side g toks x -> 0 <= zs_availout (d_strm x) -> DispMono x.
Proof.
  intros g wrap slid Ins toks x Hg HI Hcfg Hside Ha bs sa E.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  rewrite (dispatch_sf Z_FINISH x Hcfg) in E.
  destruct (cfg_func (dg_level (d_cfg x))) eqn:Ecf.
  - destruct (slow_call_fin g _ _ wrap slid Ins toks x Hg HI Ha)
      as (bs' & s' & evs & Efn & _ & HC & _ & _ & Hwr & _ & _).
    rewrite Efn in E. injection E as <- <-.
    destruct (evchain_avail _ _ _ _ _ _ _ HC Ha) as (A1 & A2 & A3).
    split; [lia | split; [exact A1 | split; [exact Hwr | exact (evchain_cons _ _ _ _ _ _ _ HC Ha)]]].
  - destruct (proj1 (proj2 Hside) ltac:(rewrite <- Ecfg; exact Ecf)) as (HB & HD & _).
    destruct (fast_call_fin g _ _ wrap slid Ins toks x Hg HI HB HD Ha)
      as (bs' & s' & evs & Efn & _ & HC & _ & _ & Hwr & _ & _).
    rewrite Efn in E. injection E as <- <-.
    destruct (evchain_avail _ _ _ _ _ _ _ HC Ha) as (A1 & A2 & A3).
    split; [lia | split; [exact A1 | split; [exact Hwr | exact (evchain_cons _ _ _ _ _ _ _ HC Ha)]]].
  - destruct (slow_call_fin g _ _ wrap slid Ins toks x Hg HI Ha)
      as (bs' & s' & evs & Efn & _ & HC & _ & _ & Hwr & _ & _).
    rewrite Efn in E. injection E as <- <-.
    destruct (evchain_avail _ _ _ _ _ _ _ HC Ha) as (A1 & A2 & A3).
    split; [lia | split; [exact A1 | split; [exact Hwr | exact (evchain_cons _ _ _ _ _ _ _ HC Ha)]]].
Qed.

Lemma open_mono : forall wbits t fed extra ao, 0 <= wbits -> m1_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  0 < ao ->
  MonoOk (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
  /\ MonoOk (body_run_state (flush_pending (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))).
Proof.
  intros wbits t fed extra ao Hnn
         (hdr & evs & slid & Ins & toks & Hh & Hs & Hw & Hev & Hl & HC & HT & HI & Hfed & Hcfg & Hside) Hx Hao.
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  pose proof Hcfg as (Hg & _).
  assert (HI0 : DsInv (d_cfg t) (m1_wrap wbits) slid Ins toks x0)
    by exact (dsinv_lastflush _ _ _ _ _ _ Z_FINISH (dsinv_ncr _ _ _ _ _ t extra ao HI Hx)).
  assert (HS0 : m1_side (d_cfg t) toks x0)
    by exact (side_lastflush _ _ _ Z_FINISH (side_ncr _ _ _ (zs_in (d_strm t) ++ extra) ao Hside)).
  assert (Hst0 : d_status x0 = BUSY_STATE) by exact Hs.
  assert (Hw0 : d_wrap x0 = m1_wrap wbits) by exact Hw.
  assert (Ha0 : 0 <= zs_availout (d_strm x0)) by (unfold x0; cbn; lia).
  destruct (flush_pending_frame x0) as (Els & Ecf1 & Ewr1 & Est1 & _).
  split.
  - rewrite body_run_state_id by (rewrite Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate).
    split; [rewrite Hst0; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Hw0; exact (m1_wrap_pos wbits Hnn)|].
    exact (dispmono_sf0 _ _ _ _ _ x0 Hg HI0 Hcfg HS0 Ha0).
  - rewrite body_run_state_id by (rewrite Est1, Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate).
    split; [rewrite Est1, Hst0; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Ewr1, Hw0; exact (m1_wrap_pos wbits Hnn)|].
    apply (dispmono_sf0 _ _ _ _ _ _ Hg (dsinv_flush_pending _ _ _ _ _ _ HI0)).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_flush_pending _ _ _ HS0).
    + exact (flush_pending_avo _ Ha0).
Qed.

Lemma init_mono : forall wbits t fed extra ao, m1_wb_ok wbits -> 0 <= wbits -> m1_init wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  bw_out (ts_bw (d_ts t)) = []
  /\ MonoOk (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao))).
Proof.
  intros wbits t fed extra ao Hw Hnn (Hst & Hwr & Hfed & Hin & Hdn & Hout & Hbw & HI & Hcfg & Hwb & Hside) Hx Hao.
  split; [rewrite Hbw; reflexivity|].
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  pose proof Hcfg as (Hg & _).
  pose proof (init_ss _ _ _ _ _ HI Hdn) as Hss.
  assert (HI0 : DsInv (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) [] x0)
    by exact (dsinv_lastflush _ _ _ _ _ _ Z_FINISH (dsinv_ncr _ _ _ _ _ t extra ao HI Hx)).
  assert (HS0 : m1_side (d_cfg t) [] x0)
    by exact (side_lastflush _ _ _ Z_FINISH (side_ncr _ _ _ (zs_in (d_strm t) ++ extra) ao Hside)).
  assert (Hdn0 : zs_done (d_strm x0) = []) by exact Hdn.
  assert (Ha0 : 0 <= zs_availout (d_strm x0)) by (unfold x0; cbn; lia).
  assert (Hw0 : d_wrap x0 = m1_wrap wbits) by exact Hwr.
  pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]]; [| lia |].
  - assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, HI0, Hw0.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = flush_pending (zlib_header x0)).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with false by reflexivity end.
      cbv iota. change (d_status x0) with (d_status t). rewrite Hst. reflexivity. }
    rewrite E.
    destruct (flush_pending_frame (zlib_header x0)) as (_ & Ecf1 & Ewr1 & Est1 & _).
    assert (Ezh : zlib_header x0 = _) by exact (zlib_header_eqw x0 Hss).
    split; [rewrite Est1, Ezh; cbn [d_status setD_status]; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Ewr1, Ezh; cbn [d_wrap setD_status setD_strm setD_ts]; rewrite Hw0; lia|].
    apply (dispmono_sf0 _ _ _ _ _ _ Hg (dsinv_flush_pending _ _ _ _ _ _ (dsinv_zlib_headerw _ _ _ _ _ HI0 Hdn0 Hss))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_flush_pending _ _ _ (side_zlib_headerw _ _ _ HS0 Hss)).
    + exact (flush_pending_avo (zlib_header x0) Ha0).
  - assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, HI0, Hw0.
    replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = flush_pending (gzip_header x0)).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with false by reflexivity end.
      cbv iota. change (d_status x0) with (d_status t). rewrite Hst. reflexivity. }
    rewrite E.
    destruct (flush_pending_frame (gzip_header x0)) as (_ & Ecf1 & Ewr1 & Est1 & _).
    assert (Egh : gzip_header x0 = _) by exact (gzip_header_eq x0).
    split; [rewrite Est1, Egh; cbn [d_status setD_status]; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Ewr1, Egh; cbn [d_wrap setD_status setD_strm setD_ts]; rewrite Hw0; lia|].
    apply (dispmono_sf0 _ _ _ _ _ _ Hg (dsinv_flush_pending _ _ _ _ _ _ (dsinv_gzip_header _ _ _ _ _ HI0 Hdn0))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_flush_pending _ _ _ (side_gzip_header _ _ _ HS0)).
    + exact (flush_pending_avo (gzip_header x0) Ha0).
Qed.

Theorem m1_fin1 : fin1_at m1_inv.
Proof. exact (fin1_inv m1_init m1_open init_mono open_mono m1_inv eq_refl m1_quiet). Qed.

(** ** 4. huff and rle, over M1Kit's kit *)

Section WK.
Variable DI : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable fn : Z -> DSt -> BlockState * DSt.

Hypothesis K_disp : forall flush s, m1_cfg_x X (d_cfg s) -> dispatch flush s = fn flush s.
(* D3 (a) (mmap-port): at the empty queue, as its uses read it (the init state's) *)
Hypothesis K_of : forall g wrap slid Ins s, DsInv g wrap slid Ins [] s -> DI g wrap slid Ins [] s.
Hypothesis K_ncr : forall g wrap slid Ins toks t extra ao,
  DI g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DI g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Hypothesis K_lf : forall g wrap slid Ins toks t f,
  DI g wrap slid Ins toks t -> DI g wrap slid Ins toks (setD_lastflush f t).
Hypothesis K_fp : forall g wrap slid Ins toks s,
  DI g wrap slid Ins toks s -> DI g wrap slid Ins toks (flush_pending s).
Hypothesis K_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DI g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    fn Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ d_wrap s' = d_wrap s /\ d_cfg s' = d_cfg s
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0 /\ fe_last evf = 1
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0
            /\ CkInv wrap (d_strm s') /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s'))
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s')) )
            /\ (0 < dg_level g -> DfSnap (d_ts s) -> Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs))
       \/ (exists slid' Ins' toks',
            bs = NeedMore /\ zs_availout (d_strm s') = 0
            /\ Forall (fun e => fe_last e = 0) evs
            /\ DI g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).

Lemma dispmono_k : forall g wrap slid Ins toks x, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> DI g wrap slid Ins toks x ->
  m1_cfg_x X (d_cfg x) -> m1_side_x g x -> 0 <= zs_availout (d_strm x) -> DispMono x.
Proof.
  intros g wrap slid Ins toks x Hg HI Hcfg (HB & HD & _) Ha bs sa E.
  rewrite (K_disp Z_FINISH x Hcfg) in E.
  destruct (K_fin g _ _ wrap slid Ins toks x Hg HI HB HD Ha)
    as (bs' & s' & evs & Efn & _ & HC & _ & _ & Hwr & _ & _).
  rewrite Efn in E. injection E as <- <-.
  destruct (evchain_avail _ _ _ _ _ _ _ HC Ha) as (A1 & A2 & A3).
  split; [lia | split; [exact A1 | split; [exact Hwr | exact (evchain_cons _ _ _ _ _ _ _ HC Ha)]]].
Qed.

Lemma open_mono_k : forall wbits t fed extra ao, 0 <= wbits -> m1_open_k DI X wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  MonoOk (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
  /\ MonoOk (body_run_state (flush_pending (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))).
Proof.
  intros wbits t fed extra ao Hnn
         (hdr & evs & slid & Ins & toks & Hh & Hs & Hw & Hev & Hl & HC & HT & HI & Hfed & Hcfg & Hside) Hx Hao.
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  pose proof Hcfg as (Hg & _).
  assert (HI0 : DI (d_cfg t) (m1_wrap wbits) slid Ins toks x0)
    by exact (K_lf _ _ _ _ _ _ Z_FINISH (K_ncr _ _ _ _ _ t extra ao HI Hx)).
  assert (HS0 : m1_side_x (d_cfg t) x0) by exact (proj1 Hside).
  assert (Hst0 : d_status x0 = BUSY_STATE) by exact Hs.
  assert (Hw0 : d_wrap x0 = m1_wrap wbits) by exact Hw.
  assert (Ha0 : 0 <= zs_availout (d_strm x0)) by (unfold x0; cbn; lia).
  destruct (flush_pending_frame x0) as (Els & Ecf1 & Ewr1 & Est1 & _).
  split.
  - rewrite body_run_state_id by (rewrite Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate).
    split; [rewrite Hst0; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Hw0; exact (m1_wrap_pos wbits Hnn)|].
    exact (dispmono_k _ _ _ _ _ x0 Hg HI0 Hcfg HS0 Ha0).
  - rewrite body_run_state_id by (rewrite Est1, Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate).
    split; [rewrite Est1, Hst0; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Ewr1, Hw0; exact (m1_wrap_pos wbits Hnn)|].
    apply (dispmono_k _ _ _ _ _ _ Hg (K_fp _ _ _ _ _ _ HI0)).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_x_fp _ _ HS0).
    + exact (flush_pending_avo _ Ha0).
Qed.

Lemma init_mono_k : forall wbits t fed extra ao, m1_wb_ok wbits -> 0 <= wbits -> m1_init_k X wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  bw_out (ts_bw (d_ts t)) = []
  /\ MonoOk (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao))).
Proof.
  intros wbits t fed extra ao Hw Hnn (Hst & Hwr & Hfed & Hin & Hdn & Hout & Hbw & HI & Hcfg & Hwb & Hside) Hx Hao.
  split; [rewrite Hbw; reflexivity|].
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  pose proof Hcfg as (Hg & _).
  pose proof (init_ss _ _ _ _ _ HI Hdn) as Hss.
  assert (HI0 : DsInv (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) [] x0)
    by exact (dsinv_lastflush _ _ _ _ _ _ Z_FINISH (dsinv_ncr _ _ _ _ _ t extra ao HI Hx)).
  assert (HS0 : m1_side_x (d_cfg t) x0) by exact Hside.
  assert (Hdn0 : zs_done (d_strm x0) = []) by exact Hdn.
  assert (Ha0 : 0 <= zs_availout (d_strm x0)) by (unfold x0; cbn; lia).
  assert (Hw0 : d_wrap x0 = m1_wrap wbits) by exact Hwr.
  pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]]; [| lia |].
  - assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, HI0, Hw0.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = flush_pending (zlib_header x0)).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with false by reflexivity end.
      cbv iota. change (d_status x0) with (d_status t). rewrite Hst. reflexivity. }
    rewrite E.
    destruct (flush_pending_frame (zlib_header x0)) as (_ & Ecf1 & Ewr1 & Est1 & _).
    assert (Ezh : zlib_header x0 = _) by exact (zlib_header_eqw x0 Hss).
    split; [rewrite Est1, Ezh; cbn [d_status setD_status]; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Ewr1, Ezh; cbn [d_wrap setD_status setD_strm setD_ts]; rewrite Hw0; lia|].
    apply (dispmono_k _ _ _ _ _ _ Hg (K_fp _ _ _ _ _ _ (K_of _ _ _ _ _ (dsinv_zlib_headerw _ _ _ _ _ HI0 Hdn0 Hss)))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_x_fp _ _ (side_x_zlib_headerw _ _ HS0 Hss)).
    + exact (flush_pending_avo (zlib_header x0) Ha0).
  - assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, HI0, Hw0.
    replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = flush_pending (gzip_header x0)).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with false by reflexivity end.
      cbv iota. change (d_status x0) with (d_status t). rewrite Hst. reflexivity. }
    rewrite E.
    destruct (flush_pending_frame (gzip_header x0)) as (_ & Ecf1 & Ewr1 & Est1 & _).
    assert (Egh : gzip_header x0 = _) by exact (gzip_header_eq x0).
    split; [rewrite Est1, Egh; cbn [d_status setD_status]; unfold BUSY_STATE, FINISH_STATE; discriminate|].
    split; [rewrite Ewr1, Egh; cbn [d_wrap setD_status setD_strm setD_ts]; rewrite Hw0; lia|].
    apply (dispmono_k _ _ _ _ _ _ Hg (K_fp _ _ _ _ _ _ (K_of _ _ _ _ _ (dsinv_gzip_header _ _ _ _ _ HI0 Hdn0)))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_x_fp _ _ (side_x_gzip_header _ _ HS0)).
    + exact (flush_pending_avo (gzip_header x0) Ha0).
Qed.

Theorem m1_fin1_k : quiet_at (m1_inv_k DI X) -> fin1_at (m1_inv_k DI X).
Proof using DI X fn K_disp K_of K_ncr K_lf K_fp K_fin. exact (fin1_inv (m1_init_k X) (m1_open_k DI X) init_mono_k open_mono_k (m1_inv_k DI X) eq_refl). Qed.
End WK.

Theorem m1_fin1_h_at : fin1_at m1_inv_h.
Proof.
  apply (m1_fin1_k DIH Z_HUFFMAN_ONLY deflate_huff).
  all: first [ exact disp_h | exact dih_of_dsinv | exact dih_ncr | exact dih_lf | exact dih_fp
             | exact huff_fin_wk | exact m1_quiet_h_at ].
Qed.

Theorem m1_fin1_r_at : fin1_at m1_inv_r.
Proof.
  apply (m1_fin1_k DsInvR Z_RLE deflate_rle).
  all: first [ exact disp_r | exact dsinvr_of_dsinv0 | exact dsinvr_ncr | exact dsinvr_lf | exact dsinvr_fp
             | exact rle_fin_w | exact m1_quiet_r_at ].
Qed.

(** ** 5. The session form *)

(** After any run of M1 calls from deflateInit2 at a class, a Z_FINISH call (byte input, some room) from a state not
    at FINISH_STATE leaves less room than it was given: it wrote at least one byte. *)
Definition rt_sess_fin1_cls (cls : Z -> Z -> bool) (b : bool) : Prop :=
  forall (level wbits strategy : Z) (t0 : DSt) (ops : list rt_op) (codes : list Z) (t : DSt)
         (extra : list Z) (ao c : Z) (t1 : DSt),
    cls level strategy = b ->
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some t0 ->
    Forall m1_op ops ->
    rt_run ops t0 = Some (codes, t) ->
    m1_op (RtCall extra ao Z_FINISH) ->
    d_status t <> FINISH_STATE ->
    rt_op_step (RtCall extra ao Z_FINISH) t = DfRet c t1 ->
    zs_availout (d_strm t1) < ao /\ zlen (zs_out (d_strm t)) < zlen (zs_out (d_strm t1)).

Definition M1_fin1 : Prop := rt_sess_fin1_cls (fun _ _ => true) true.

Lemma rt_sess_fin1_split : forall cls, rt_sess_fin1_cls cls true -> rt_sess_fin1_cls cls false -> M1_fin1.
Proof.
  intros cls H1 H2 level wbits strategy t0 ops codes t extra ao c t1 _.
  destruct (cls level strategy) eqn:E.
  - exact (H1 level wbits strategy t0 ops codes t extra ao c t1 E).
  - exact (H2 level wbits strategy t0 ops codes t extra ao c t1 E).
Qed.

Theorem sess_fin1_cls : forall inv ended cls b, sess_start_cls inv cls b -> sess_keep m1_op inv ended ->
  fin1_at inv -> rt_sess_fin1_cls cls b.
Proof.
  intros inv ended cls b Hs Hk Hf level wbits strategy t0 ops codes t extra ao c t1 Hc Hw Hnew Hok Hrun Hop Hst E.
  pose proof (Hs level wbits strategy t0 Hc Hw Hnew) as I0.
  destruct (sess_run m1_op inv ended Hk wbits ops t0 [] codes t Hok I0 Hrun) as (It & _).
  destruct Hop as (Hx & Hao & _).
  exact (Hf wbits t ([] ++ rt_fed ops) extra ao c t1 ltac:(destruct Hw; lia) It Hx Hst Hao E).
Qed.

Theorem m1_fin1_sf0 : rt_sess_fin1_cls m1_sf0_b true.
Proof. exact (sess_fin1_cls m1_inv m1_ended m1_sf0_b true m1_start m1_keep m1_fin1). Qed.

Theorem m1_fin1_h : rt_sess_fin1_cls (m1_x_b Z_HUFFMAN_ONLY) true.
Proof.
  exact (sess_fin1_cls m1_inv_h m1_ended (m1_x_b Z_HUFFMAN_ONLY) true (m1_start_k DIH Z_HUFFMAN_ONLY) m1_keep_h
           m1_fin1_h_at).
Qed.

Theorem m1_fin1_r : rt_sess_fin1_cls (m1_x_b Z_RLE) true.
Proof.
  exact (sess_fin1_cls m1_inv_r m1_ended (m1_x_b Z_RLE) true (m1_start_k DsInvR Z_RLE) m1_keep_r m1_fin1_r_at).
Qed.

Theorem m1_fin1_rest_of : rt_sess_fin1_cls m1_l0_b true -> rt_sess_fin1_cls m1_sf0_b false.
Proof.
  intros HL level wbits strategy t0 ops codes t extra ao c t1 Hc Hw Hnew.
  assert (Hargs : 0 <= zdefl_level level <= 9 /\ 0 <= strategy <= 4).
  { pose proof Hnew as Hn. unfold defl_new in Hn.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hn].
    destruct (m1_init2 level wbits strategy g Hw Eg) as (_ & A & B). split; assumption. }
  destruct Hargs as [Hlv Hst].
  destruct (Z.eqb_spec (zdefl_level level) 0) as [E0|E0].
  - apply (HL level wbits strategy t0 ops codes t extra ao c t1); try assumption.
    unfold m1_l0_b. rewrite E0. reflexivity.
  - assert (Hl1 : (1 <=? zdefl_level level) = true) by (apply Z.leb_le; lia).
    unfold m1_sf0_b in Hc. rewrite Hl1 in Hc. cbn [andb] in Hc.
    destruct (Z.eqb_spec strategy Z_HUFFMAN_ONLY) as [E2|E2].
    + apply (m1_fin1_h level wbits strategy t0 ops codes t extra ao c t1); try assumption.
      unfold m1_x_b. rewrite Hl1, E2, Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec strategy Z_RLE) as [E3|E3].
      * apply (m1_fin1_r level wbits strategy t0 ops codes t extra ao c t1); try assumption.
        unfold m1_x_b. rewrite Hl1, E3, Z.eqb_refl. reflexivity.
      * exfalso. revert Hc. unfold Z_FILTERED, Z_FIXED in *. unfold Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec strategy 0); destruct (Z.eqb_spec strategy 1); destruct (Z.eqb_spec strategy 4);
          cbn [orb]; intros Hc; first [discriminate Hc | lia].
Qed.

Theorem m1_fin1_all : rt_sess_fin1_cls m1_l0_b true -> M1_fin1.
Proof.
  intros HL. exact (rt_sess_fin1_split m1_sf0_b m1_fin1_sf0 (m1_fin1_rest_of HL)).
Qed.
