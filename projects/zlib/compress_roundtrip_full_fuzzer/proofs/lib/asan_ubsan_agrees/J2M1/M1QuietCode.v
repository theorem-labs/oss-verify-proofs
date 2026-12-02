(** * J2M1.M1QuietCode — a Z_FINISH call with room answers only Z_OK or Z_STREAM_END, and its Z_OK fills the room
      (       ,           ;        's        FIN2, beside M1Quiet's quiet call)

    [deflate_fin_code], class-free: from a state that is not dead (no input at FINISH_STATE), a Z_FINISH call with
    room returns Z_OK or Z_STREAM_END (never Z_BUF_ERROR: the room is not 0, the flush is Z_FINISH, and the
    stream is not dead).  With M1Quiet's [quiet_at]: [fin2_of_quiet].  The session form [rt_sess_fin2_cls]: after any
    run of M1 calls, a Z_FINISH call returns Z_STREAM_END, or Z_OK with no room left; instances SF0 / huff / rle, and
    every configuration given level 0's piece. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Frame M1Calls M1Run M1Hdr M1Keep M1Keep3 M1Start M1ClsHR M1Kit M1HuffCalls M1RleCalls M1FaceHR
  M1Quiet M1QuietHR.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The codes of a Z_FINISH call, class-free *)

Definition FinCode (c : Z) : Prop := c = Z_OK \/ c = Z_STREAM_END.

Lemma trailer_code : forall s c t1, deflate_trailer s = DfRet c t1 -> FinCode c.
Proof.
  intros s c t1 E. unfold deflate_trailer in E. cbv zeta in E.
  match type of E with context [flush_pending (setD_ts ?T s)] => set (s1 := flush_pending (setD_ts T s)) in E end.
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s1)))) 0) eqn:Ez.
  - right. destruct (Z.ltb 0 (d_wrap s1)); cbn [d_ts setD_wrap] in E; rewrite Ez in E; cbn [negb] in E;
      injection E as <- _; reflexivity.
  - left. destruct (Z.ltb 0 (d_wrap s1)); cbn [d_ts setD_wrap] in E; rewrite Ez in E; cbn [negb] in E;
      injection E as <- _; reflexivity.
Qed.

Lemma run_code : forall s c t1, deflate_run Z_FINISH s = DfRet c t1 -> FinCode c.
Proof.
  intros s c t1 E. unfold deflate_run in E. cbv zeta in E.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in E. cbn [negb andb] in E.
  change (Z.eqb Z_FINISH Z_FINISH) with true in E. cbn [negb] in E.
  change (Z.eqb Z_FINISH Z_PARTIAL_FLUSH) with false in E. change (Z.eqb Z_FINISH Z_BLOCK) with false in E.
  change (Z.eqb Z_FINISH Z_FULL_FLUSH) with false in E. cbn [negb] in E.
  destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)
            || negb (Z.eqb (d_status s) FINISH_STATE)) eqn:Ec; cbv iota in E.
  - destruct (dispatch Z_FINISH s) as [bs sa] eqn:Ed.
    destruct bs; cbv iota zeta in E.
    + injection E as <- _. left. reflexivity.
    + set (sc := setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa) in E.
      destruct (Z.eqb (zs_availout (d_strm (flush_pending sc))) 0) eqn:Ez.
      * injection E as <- _. left. reflexivity.
      * destruct (Z.leb (d_wrap (flush_pending sc)) 0).
        -- injection E as <- _. right. reflexivity.
        -- exact (trailer_code _ c t1 E).
    + injection E as <- _. left. reflexivity.
    + destruct (Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0).
      * injection E as <- _. right. reflexivity.
      * exact (trailer_code _ c t1 E).
  - destruct (Z.leb (d_wrap s) 0).
    + injection E as <- _. right. reflexivity.
    + exact (trailer_code _ c t1 E).
Qed.

Lemma body_code : forall s c t1, (d_status s = FINISH_STATE -> zs_in (d_strm s) = []) ->
  deflate_body Z_FINISH s = DfRet c t1 -> FinCode c.
Proof.
  intros s c t1 Hfin E. unfold deflate_body in E. cbv zeta in E.
  destruct (Z.eqb (d_status s) FINISH_STATE && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) eqn:Eb.
  { exfalso. apply andb_prop in Eb. destruct Eb as [E1 E2]. apply Z.eqb_eq in E1. rewrite (Hfin E1) in E2.
    cbn in E2. discriminate E2. }
  cbv iota in E.
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s)
    in E.
  destruct (Z.eqb (d_status s0) INIT_STATE).
  - destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (zlib_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
    + exact (run_code _ c t1 E).
    + injection E as <- _. left. reflexivity.
  - destruct (Z.eqb (d_status s0) GZIP_STATE).
    + destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (gzip_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
      * exact (run_code _ c t1 E).
      * injection E as <- _. left. reflexivity.
    + exact (run_code _ c t1 E).
Qed.

Theorem deflate_fin_code : forall t0 c t1, 0 < zs_availout (d_strm t0) ->
  (d_status t0 = FINISH_STATE -> zs_in (d_strm t0) = []) ->
  deflate Z_FINISH t0 = DfRet c t1 -> FinCode c.
Proof.
  intros t0 c t1 Hao Hfin E. unfold deflate in E.
  change (Z.ltb Z_BLOCK Z_FINISH || Z.ltb Z_FINISH 0) with false in E. cbv iota in E.
  change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in E. rewrite andb_false_r in E. cbv iota in E.
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in E.
  set (s0 := setD_lastflush Z_FINISH t0) in E.
  assert (Hfin0 : d_status s0 = FINISH_STATE -> zs_in (d_strm s0) = []) by exact Hfin.
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0) eqn:Ez; cbn [negb] in E; cbv iota in E.
  - rewrite andb_false_r in E. cbv iota in E.
    exact (body_code s0 c t1 Hfin0 E).
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0) eqn:Ea.
    + injection E as <- _. left. reflexivity.
    + destruct (flush_pending_frame s0) as (_ & _ & _ & Est & Ein & _).
      apply (body_code (flush_pending s0) c t1).
      * rewrite Est, Ein. exact Hfin0.
      * exact E.
Qed.

(** ** 2. With the quiet call *)

Definition fin2_at (inv : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed extra ao c t1, inv wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
    (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) -> 0 < ao ->
    deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    c = Z_STREAM_END \/ (c = Z_OK /\ zs_availout (d_strm t1) = 0).

Theorem fin2_of_quiet : forall inv, quiet_at inv -> fin2_at inv.
Proof.
  intros inv Hq wbits t fed extra ao c t1 Hinv Hx Hnd Hao E.
  destruct (Hq wbits t fed extra ao c t1 Hinv Hx Hnd Hao E) as [Ec | Ea]; [left; exact Ec|].
  destruct (deflate_fin_code (next_call_rt t (zs_in (d_strm t) ++ extra) ao) c t1 Hao Hnd E) as [Ec | Ec].
  - right. exact (conj Ec Ea).
  - left. exact Ec.
Qed.

(** ** 3. The session form *)

Definition rt_sess_fin2_cls (cls : Z -> Z -> bool) (b : bool) : Prop :=
  forall (level wbits strategy : Z) (t0 : DSt) (ops : list rt_op) (codes : list Z) (t : DSt)
         (extra : list Z) (ao c : Z) (t1 : DSt),
    cls level strategy = b ->
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some t0 ->
    Forall m1_op ops ->
    rt_run ops t0 = Some (codes, t) ->
    m1_op (RtCall extra ao Z_FINISH) ->
    (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) ->
    rt_op_step (RtCall extra ao Z_FINISH) t = DfRet c t1 ->
    c = Z_STREAM_END \/ (c = Z_OK /\ zs_availout (d_strm t1) = 0).

Definition M1_fin2 : Prop := rt_sess_fin2_cls (fun _ _ => true) true.

Lemma rt_sess_fin2_split : forall cls, rt_sess_fin2_cls cls true -> rt_sess_fin2_cls cls false -> M1_fin2.
Proof.
  intros cls H1 H2 level wbits strategy t0 ops codes t extra ao c t1 _.
  destruct (cls level strategy) eqn:E.
  - exact (H1 level wbits strategy t0 ops codes t extra ao c t1 E).
  - exact (H2 level wbits strategy t0 ops codes t extra ao c t1 E).
Qed.

Theorem sess_fin2_cls : forall inv ended cls b, sess_start_cls inv cls b -> sess_keep m1_op inv ended ->
  quiet_at inv -> rt_sess_fin2_cls cls b.
Proof.
  intros inv ended cls b Hs Hk Hq level wbits strategy t0 ops codes t extra ao c t1 Hc Hw Hnew Hok Hrun Hop Hnd E.
  pose proof (Hs level wbits strategy t0 Hc Hw Hnew) as I0.
  destruct (sess_run m1_op inv ended Hk wbits ops t0 [] codes t Hok I0 Hrun) as (It & _).
  destruct Hop as (Hx & Hao & _).
  exact (fin2_of_quiet inv Hq wbits t ([] ++ rt_fed ops) extra ao c t1 It Hx Hnd Hao E).
Qed.

Theorem m1_fin2_sf0 : rt_sess_fin2_cls m1_sf0_b true.
Proof. exact (sess_fin2_cls m1_inv m1_ended m1_sf0_b true m1_start m1_keep m1_quiet). Qed.

Theorem m1_fin2_h : rt_sess_fin2_cls (m1_x_b Z_HUFFMAN_ONLY) true.
Proof.
  exact (sess_fin2_cls m1_inv_h m1_ended (m1_x_b Z_HUFFMAN_ONLY) true (m1_start_k DIH Z_HUFFMAN_ONLY (* D3 (a) *)) m1_keep_h
           m1_quiet_h_at).
Qed.

Theorem m1_fin2_r : rt_sess_fin2_cls (m1_x_b Z_RLE) true.
Proof.
  exact (sess_fin2_cls m1_inv_r m1_ended (m1_x_b Z_RLE) true (m1_start_k DsInvR Z_RLE) m1_keep_r m1_quiet_r_at).
Qed.

Theorem m1_fin2_rest_of : rt_sess_fin2_cls m1_l0_b true -> rt_sess_fin2_cls m1_sf0_b false.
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
    + apply (m1_fin2_h level wbits strategy t0 ops codes t extra ao c t1); try assumption.
      unfold m1_x_b. rewrite Hl1, E2, Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec strategy Z_RLE) as [E3|E3].
      * apply (m1_fin2_r level wbits strategy t0 ops codes t extra ao c t1); try assumption.
        unfold m1_x_b. rewrite Hl1, E3, Z.eqb_refl. reflexivity.
      * exfalso. revert Hc. unfold Z_FILTERED, Z_FIXED in *. unfold Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec strategy 0); destruct (Z.eqb_spec strategy 1); destruct (Z.eqb_spec strategy 4);
          cbn [orb]; intros Hc; first [discriminate Hc | lia].
Qed.

Theorem m1_fin2_all : rt_sess_fin2_cls m1_l0_b true -> M1_fin2.
Proof.
  intros HL. exact (rt_sess_fin2_split m1_sf0_b m1_fin2_sf0 (m1_fin2_rest_of HL)).
Qed.
