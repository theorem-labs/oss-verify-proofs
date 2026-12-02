(** * ZL2.D4cL0 —        D4c at level 0: a marker step ends on a J1 flush point.

    OWNER: g-residue (          ;           s3). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Over M2's level-0 open state [m2_open0] (J2M2/M2L0Session):
    - [l0_marker_break]: from deflate_stored's BlockDone (no input, a block boundary), the marker's writes and a drain
      that leaves room end with the marker as the last item and every byte fed in a block, so D4cChain gives J1's flush
      point; the open state after them is live's [m2_l0_marker];
    - [run_break0]: deflate_run at a marker from the open state, ending with room, went through BlockDone, since
      deflate_stored's NeedMore at a marker leaves no room (D4cL0Fill.stored_mk2);
    - [run_full0] / [run_open0m]: a call that fills the room leaves last_flush at -1; every marker run keeps the open
      state;
    - [marker_call_break0] / [marker_call_full0] / [marker_call_open0]: the same for one deflate() call (the entry
      drain and the duplicate-flush exit);
    - [marker_step0]: a whole harness marker step ([D4cJ1.MStep]) from the open state ends in the open state on a
      J1FlushPoint1 (erratum 1), and at sync / full on the frozen J1FlushPoint. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Status M1Run M1Init M1Hdr M1Keep M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require M1Entry M1L0Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Bits M2Side M2Inv M2Frame M2L0Session M2L0View M2L0Loop M2L0Mark M2L0Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require M2L0Frame M2L0Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark D4cCall D4cJ1 D4cChain D4cL0Fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame J1FrameE1.
(* J1FrameE2 (pc-inflate         ;           s4): the break's flush point is J1FlushPoint2 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1FrameE2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Small facts *)

Lemma l0_zlen_nil : forall (l : list Z), zlen l = 0 -> l = [].
Proof. intros [|a r] H; [reflexivity | unfold zlen in H; cbn [length] in H; lia]. Qed.

Lemma mark_m2f : forall f, is_mark f -> m2_flush f.
Proof.
  intros f Hf. unfold m2_flush.
  destruct Hf as [-> | [-> | ->]]; [right; left | right; right; left | right; right; right; left]; reflexivity.
Qed.

Lemma mark_mf : forall f, is_mark f -> m2_marker_flush f.
Proof.
  intros f Hf. unfold m2_marker_flush.
  destruct Hf as [-> | [-> | ->]]; [left | right; left | right; right; left]; reflexivity.
Qed.

Lemma mark_nf : forall f, is_mark f -> f <> Z_NO_FLUSH /\ f <> Z_FINISH.
Proof. intros f Hf. destruct Hf as [-> | [-> | ->]]; split; discriminate. Qed.

(** ** 2. The marker's writes, with the item named *)

Lemma post_chain : forall f sa hdr its, is_mark f -> bw_wf (ts_bw (d_ts sa)) ->
  EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts sa)) (zs_out (d_strm sa)) ->
  exists m, (m = SAlign \/ m = SStored0) /\ (f <> Z_PARTIAL_FLUSH -> m = SStored0)
    /\ EvChainI (its ++ [m]) (mkBW hdr 0 0) [] (ts_bw (d_ts (m2_marker_post f sa))) (zs_out (d_strm (m2_marker_post f sa)))
    /\ bw_wf (ts_bw (d_ts (m2_marker_post f sa)))
    /\ d_strm (m2_marker_post f sa) = d_strm sa.
Proof.
  intros f sa hdr its Hf Hwf HC. destruct Hf as [-> | [-> | ->]].
  - exists SAlign. split; [left; reflexivity|]. split; [intros N; exfalso; apply N; reflexivity|].
    change (m2_marker_post Z_PARTIAL_FLUSH sa) with (setD_ts (tr_align (d_ts sa)) sa).
    split; [exact (chain_align its _ _ sa HC)|].
    split; [exact (proj2 (tr_align_stream (d_ts sa) Hwf)) | reflexivity].
  - exists SStored0. split; [right; reflexivity|]. split; [intros _; reflexivity|].
    change (m2_marker_post Z_SYNC_FLUSH sa) with (setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa).
    split; [exact (chain_stored0 its _ _ sa HC)|].
    split; [exact (proj1 (proj2 (tr_stored_empty_stream (d_ts sa) Hwf))) | reflexivity].
  - exists SStored0. split; [right; reflexivity|]. split; [intros _; reflexivity|].
    change (d_ts (m2_marker_post Z_FULL_FLUSH sa)) with (d_ts (setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa)).
    change (d_strm (m2_marker_post Z_FULL_FLUSH sa)) with (d_strm (setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa)).
    split; [exact (chain_stored0 its _ _ sa HC)|].
    split; [exact (proj1 (proj2 (tr_stored_empty_stream (d_ts sa) Hwf))) | reflexivity].
Qed.

(** ** 3. At a break: J1's flush point, from D4cChain *)

Definition XBreak0 (wbits : Z) (t1 : DSt) (fed : list Z) (f : Z) : Prop :=
  m2_open0 wbits t1 fed
  /\ J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) fed
  /\ ((f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH) ->
      J1Frame.J1FlushPoint (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) fed).

Lemma l0_marker_break : forall wbits sa fed f, m1_wb_ok wbits -> m2_open0 wbits sa fed -> is_mark f ->
  zs_in (d_strm sa) = [] -> ls_strstart (d_ls sa) = ls_blockstart (d_ls sa) ->
  zs_availout (d_strm (flush_pending (m2_marker_post f sa))) <> 0 ->
  XBreak0 wbits (flush_pending (m2_marker_post f sa)) fed f.
Proof.
  intros wbits sa fed f Hw Ho Hf Hin Hss Hbrk.
  pose proof (m2_l0_marker wbits sa fed f Hw Ho (mark_mf f Hf) Hin Hss) as Ho1.
  pose proof Ho as (hdr & its & slid & Ins & Hh & Hst & Hwr & Hev & H0 & HC & HT & HI & HP & Hbs & Hla & Hfed & Hcfg
                    & Hwf0 & Hsn & Hao & Hm & _).
  pose proof (open0_wf wbits sa hdr its slid Ins Hev H0 HC HI) as Hwf.
  destruct (dsv_parts _ _ _ _ _ (cfg0_level _ Hcfg) HI) as (_ & _ & HW & _).
  pose proof (wi_done _ _ _ _ HW) as Wd. pose proof (wi_bytes _ _ _ _ HW) as Wb.
  rewrite Hla, Z.add_0_r in Wd.
  assert (Edone : zs_done (d_strm sa) = fed) by (rewrite <- Hfed, Hin, app_nil_r; reflexivity).
  destruct (post_chain f sa hdr its Hf Hwf HC) as (m & Hm2 & Hsy & HCm & Hwfm & Estr).
  set (sm := m2_marker_post f sa) in *.
  destruct (fp_drained sm Hwfm Hbrk) as (Hob & Hvb).
  pose proof (EvChainI_post _ _ _ _ _ _ _ HCm (flush_pending_bwo sm Hwfm)) as HC1.
  assert (Em : item_evs [m] = []) by (destruct Hm2 as [-> | ->]; reflexivity).
  assert (Hev' : m1_evs_ok wbits (d_cfg sa) fed (item_evs (its ++ [m]))).
  { rewrite item_evs_app, Em, app_nil_r, <- Edone. exact Hev. }
  assert (H0' : Forall (fun ev => fe_last ev = 0) (item_evs (its ++ [m]))).
  { rewrite item_evs_app, Em, app_nil_r. exact H0. }
  assert (HT' : ItTile fed (its ++ [m]) 0 (slid + ls_blockstart (d_ls sa))).
  { rewrite <- Edone. destruct Hm2 as [-> | ->]; [apply ittile_align | apply ittile_stored0]; exact HT. }
  assert (Hp : slid + ls_blockstart (d_ls sa) = zlen fed) by (rewrite <- Edone, Wd, Hss; reflexivity).
  rewrite Edone in Wb.
  destruct (chain_j1 (d_ts sa) wbits (d_cfg sa) fed hdr its m (ts_bw (d_ts (flush_pending sm)))
              (zs_out (d_strm (flush_pending sm))) (slid + ls_blockstart (d_ls sa)) Hh Hev' H0' HC1 HT' Hm2 Hob Hvb
              Hp Wb) as (J1 & J0).
  split; [exact Ho1|]. split; [exact J1|].
  intros Hsf. apply J0. apply Hsy. destruct Hsf as [-> | ->]; discriminate.
Qed.

(** ** 4. deflate_run at a marker from the open state *)

Lemma run_l0_entry : forall wbits s fed f c t1, m2_open0 wbits s fed -> is_mark f ->
  deflate_run f s = DfRet c t1 ->
  exists bs sa, deflate_stored f s = (bs, sa)
    /\ match bs with
       | NeedMore => DfRet Z_OK (if Z.eqb (zs_availout (d_strm sa)) 0 then setD_lastflush (-1) sa else sa)
                     = DfRet c t1
       | BlockDone =>
           (let se := flush_pending (m2_marker_post f sa) in
            if Z.eqb (zs_availout (d_strm se)) 0 then DfRet Z_OK (setD_lastflush (-1) se)
            else if negb (Z.eqb f Z_FINISH) then DfRet Z_OK se
            else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
            else deflate_trailer se) = DfRet c t1
       | _ => True
       end.
Proof.
  intros wbits s fed f c t1 Ho Hf Hrun.
  pose proof Ho as (hdr0 & its0 & slid0 & Ins0 & _ & Hst & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcfg & _).
  pose proof (cfg0_level _ Hcfg) as Hlv.
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (M1L0Run.dispatch_l0 f s Hlv) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  cbn [negb] in Hrun. rewrite andb_true_r in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH)) with true in Hrun by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  destruct (deflate_stored f s) as [bs sa] eqn:Eds.
  exists bs, sa. split; [reflexivity|].
  destruct bs; cbv iota in Hrun.
  - exact Hrun.
  - match type of Hrun with context [flush_pending ?X] => change X with (m2_marker_post f sa) in Hrun end.
    exact Hrun.
  - exact I.
  - exact I.
Qed.

Theorem run_break0 : forall wbits s fed f c t1, m1_wb_ok wbits -> m2_open0 wbits s fed ->
  bw_out (ts_bw (d_ts s)) = [] -> is_mark f ->
  deflate_run f s = DfRet c t1 -> zs_availout (d_strm t1) <> 0 -> XBreak0 wbits t1 fed f.
Proof.
  intros wbits s fed f c t1 Hw Ho Hq Hf Hrun Hbrk.
  destruct (mark_nf f Hf) as (Hf0 & Hf4).
  pose proof Ho as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hao & _).
  destruct (run_l0_entry wbits s fed f c t1 Ho Hf Hrun) as (bs & sa & Eds & Hr).
  pose proof (m2l0_stored wbits s fed f bs sa Hw Ho (mark_m2f f Hf) Hq Eds) as HS.
  destruct bs; cbn beta iota in HS, Hr.
  - (* NeedMore at a marker leaves no room *)
    exfalso. destruct (stored_mk2 wbits fed f s NeedMore sa Hf0 Hf4 Ho Hq Hao Eds) as [E | Hz]; [discriminate E|].
    exact (Hbrk (ret_nobreak sa c t1 Hz Hr)).
  - destruct HS as (Ho' & _ & Hin & Hss).
    pose proof (blockdone_break (m2_marker_post f sa) f c t1 Hf4 Hr Hbrk) as ->.
    exact (l0_marker_break wbits sa fed f Hw Ho' Hf Hin Hss Hbrk).
  - exfalso. destruct HS as (E & _). exact (Hf4 E).
  - exfalso. destruct HS as (E & _). exact (Hf4 E).
Qed.

Theorem run_full0 : forall wbits s fed f c t1, m1_wb_ok wbits -> m2_open0 wbits s fed ->
  bw_out (ts_bw (d_ts s)) = [] -> is_mark f ->
  deflate_run f s = DfRet c t1 -> zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof.
  intros wbits s fed f c t1 Hw Ho Hq Hf Hrun Hz.
  destruct (mark_nf f Hf) as (Hf0 & Hf4).
  destruct (run_l0_entry wbits s fed f c t1 Ho Hf Hrun) as (bs & sa & Eds & Hr).
  pose proof (m2l0_stored wbits s fed f bs sa Hw Ho (mark_m2f f Hf) Hq Eds) as HS.
  destruct bs; cbn beta iota in HS, Hr.
  - exact (ret_full sa c t1 Hr Hz).
  - exact (blockdone_full (m2_marker_post f sa) f c t1 Hf4 Hr Hz).
  - exfalso. destruct HS as (E & _). exact (Hf4 E).
  - exfalso. destruct HS as (E & _). exact (Hf4 E).
Qed.

Theorem run_open0m : forall wbits s fed f c t1, m1_wb_ok wbits -> m2_open0 wbits s fed ->
  bw_out (ts_bw (d_ts s)) = [] -> is_mark f ->
  deflate_run f s = DfRet c t1 -> m2_open0 wbits t1 fed.
Proof.
  intros wbits s fed f c t1 Hw Ho Hq Hf Hrun.
  destruct (mark_nf f Hf) as (Hf0 & Hf4).
  destruct (run_l0_entry wbits s fed f c t1 Ho Hf Hrun) as (bs & sa & Eds & Hr).
  pose proof (m2l0_stored wbits s fed f bs sa Hw Ho (mark_m2f f Hf) Hq Eds) as HS.
  destruct bs; cbn beta iota in HS, Hr.
  - injection Hr as _ <-.
    destruct (Z.eqb (zs_availout (d_strm sa)) 0); [apply M2L0Frame.open0_lastflush|]; exact HS.
  - destruct HS as (Ho' & _ & Hin & Hss).
    pose proof (m2_l0_marker wbits sa fed f Hw Ho' (mark_mf f Hf) Hin Hss) as Ho2.
    cbv zeta in Hr.
    replace (negb (Z.eqb f Z_FINISH)) with true in Hr by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hf4).
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (m2_marker_post f sa)))) 0); injection Hr as _ <-.
    + exact (M2L0Frame.open0_lastflush _ _ _ _ Ho2).
    + exact Ho2.
  - exfalso. destruct HS as (E & _). exact (Hf4 E).
  - exfalso. destruct HS as (E & _). exact (Hf4 E).
Qed.

(** ** 5. One deflate() call at a marker from the open state *)

Theorem marker_call_break0 : forall wbits t fed extra ao f c t1, m1_wb_ok wbits ->
  m2_open0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 ->
  XBreak0 wbits t1 (fed ++ extra) f.
Proof.
  intros wbits t fed extra ao f c t1 Hw Ho Hex Hao Hf Hnd Hd Hbrk.
  pose proof (M2L0Frame.open0_ncr wbits t fed extra ao Ho Hex (Z.lt_le_incl _ _ Hao)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & _ & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (M2L0Frame.open0_lastflush _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)) eqn:Ep; cbv iota in Hd.
  - pose proof (M2L0Frame.open0_fp _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + exfalso. injection Hd as _ <-. apply Hbrk. apply Z.eqb_eq in Ez. exact Ez.
    + apply Z.eqb_neq in Ez.
      assert (Hq2 : bw_out (ts_bw (d_ts (flush_pending (setD_lastflush f t0)))) = [])
        by (apply M2L0Keep.fp_drained_any; [change (0 <= ao); lia | exact Ez]).
      assert (Hst2 : d_status (flush_pending (setD_lastflush f t0)) = BUSY_STATE) by (rewrite fp_status; exact Hst).
      rewrite (M1Entry.body_busy f _ Hst2) in Hd.
      exact (run_break0 wbits _ (fed ++ extra) f c t1 Hw Ho2 Hq2 Hf Hd Hbrk).
  - apply negb_false_iff, Z.eqb_eq in Ep. pose proof (l0_zlen_nil _ Ep) as Hq1.
    destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)) eqn:Edup;
      cbv iota in Hd.
    + exfalso. apply andb_prop in Edup. destruct Edup as (Edup & _). apply andb_prop in Edup.
      destruct Edup as (E1 & E2). apply Z.eqb_eq in E1. apply Z.leb_le in E2.
      cbn [t0 next_call_rt setD_strm setD_lastflush d_strm d_lastflush setZ_availout setZ_in zs_in] in E1, E2.
      destruct Hnd as [Hne | Hlt].
      * apply Hne. destruct (zs_in (d_strm t) ++ extra) as [|x r]; [reflexivity|].
        unfold zlen in E1. cbn [length] in E1. lia.
      * lia.
    + rewrite (M1Entry.body_busy f (setD_lastflush f t0) Hst) in Hd.
      exact (run_break0 wbits _ (fed ++ extra) f c t1 Hw Ho1 Hq1 Hf Hd Hbrk).
Qed.

Theorem marker_call_full0 : forall wbits t fed extra ao f c t1, m1_wb_ok wbits ->
  m2_open0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof.
  intros wbits t fed extra ao f c t1 Hw Ho Hex Hao Hf Hd Hz.
  pose proof (M2L0Frame.open0_ncr wbits t fed extra ao Ho Hex (Z.lt_le_incl _ _ Hao)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & _ & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (M2L0Frame.open0_lastflush _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)) eqn:Ep; cbv iota in Hd.
  - pose proof (M2L0Frame.open0_fp _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + injection Hd as _ <-. reflexivity.
    + apply Z.eqb_neq in Ez.
      assert (Hq2 : bw_out (ts_bw (d_ts (flush_pending (setD_lastflush f t0)))) = [])
        by (apply M2L0Keep.fp_drained_any; [change (0 <= ao); lia | exact Ez]).
      assert (Hst2 : d_status (flush_pending (setD_lastflush f t0)) = BUSY_STATE) by (rewrite fp_status; exact Hst).
      rewrite (M1Entry.body_busy f _ Hst2) in Hd.
      exact (run_full0 wbits _ (fed ++ extra) f c t1 Hw Ho2 Hq2 Hf Hd Hz).
  - apply negb_false_iff, Z.eqb_eq in Ep. pose proof (l0_zlen_nil _ Ep) as Hq1.
    destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)) eqn:Edup;
      cbv iota in Hd.
    + exfalso. injection Hd as _ <-. revert Hz. cbn [setD_lastflush t0 next_call_rt setD_strm d_strm setZ_availout
                                                    zs_availout]. lia.
    + rewrite (M1Entry.body_busy f (setD_lastflush f t0) Hst) in Hd.
      exact (run_full0 wbits _ (fed ++ extra) f c t1 Hw Ho1 Hq1 Hf Hd Hz).
Qed.

Theorem marker_call_open0 : forall wbits t fed extra ao f c t1, m1_wb_ok wbits ->
  m2_open0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_open0 wbits t1 (fed ++ extra).
Proof.
  intros wbits t fed extra ao f c t1 Hw Ho Hex Hao Hf Hd.
  pose proof (M2L0Frame.open0_ncr wbits t fed extra ao Ho Hex (Z.lt_le_incl _ _ Hao)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & _ & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (M2L0Frame.open0_lastflush _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)) eqn:Ep; cbv iota in Hd.
  - pose proof (M2L0Frame.open0_fp _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + injection Hd as _ <-. exact (M2L0Frame.open0_lastflush _ _ _ _ Ho2).
    + apply Z.eqb_neq in Ez.
      assert (Hq2 : bw_out (ts_bw (d_ts (flush_pending (setD_lastflush f t0)))) = [])
        by (apply M2L0Keep.fp_drained_any; [change (0 <= ao); lia | exact Ez]).
      assert (Hst2 : d_status (flush_pending (setD_lastflush f t0)) = BUSY_STATE) by (rewrite fp_status; exact Hst).
      rewrite (M1Entry.body_busy f _ Hst2) in Hd.
      exact (run_open0m wbits _ (fed ++ extra) f c t1 Hw Ho2 Hq2 Hf Hd).
  - apply negb_false_iff, Z.eqb_eq in Ep. pose proof (l0_zlen_nil _ Ep) as Hq1.
    destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)); cbv iota in Hd.
    + injection Hd as _ <-. exact Ho1.
    + rewrite (M1Entry.body_busy f (setD_lastflush f t0) Hst) in Hd.
      exact (run_open0m wbits _ (fed ++ extra) f c t1 Hw Ho1 Hq1 Hf Hd).
Qed.

(** ** 6. A whole harness marker step *)

Theorem marker_step0 : forall f t extra t', MStep f t extra t' ->
  forall wbits fed, m1_wb_ok wbits ->
    m2_open0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> is_mark f ->
    (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
    XBreak0 wbits t' (fed ++ extra) f.
Proof.
  intros f t extra t' H. induction H as [t extra ao c t1 Hao Hd Hbrk | t extra ao c t1 t2 Hao Hd Hz Hrest IH];
    intros wbits fed Hw Ho Hex Hf Hnd.
  - exact (marker_call_break0 wbits t fed extra ao f c t1 Hw Ho Hex Hao Hf Hnd Hd Hbrk).
  - pose proof (marker_call_open0 wbits t fed extra ao f c t1 Hw Ho Hex Hao Hf Hd) as Ho1.
    pose proof (marker_call_full0 wbits t fed extra ao f c t1 Hw Ho Hex Hao Hf Hd Hz) as Hlf.
    pose proof (IH wbits (fed ++ extra) Hw Ho1 (Forall_nil _) Hf ltac:(right; rewrite Hlf; exact (rank_neg1 f Hf)))
      as R.
    rewrite app_nil_r in R. exact R.
Qed.
