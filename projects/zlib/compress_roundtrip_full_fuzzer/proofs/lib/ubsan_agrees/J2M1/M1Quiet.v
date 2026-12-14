(** * J2M1.M1Quiet — a quiet Z_FINISH call ends the session (       ,           ;        's        item 4(b),
      for minigzip's gzclose_w, whose Z_FINISH loop (gz_comp) stops at the first call that writes nothing)

    Part A, class-free: a Z_FINISH call with room either ends the session (Z_STREAM_END) or leaves no room
    ([deflate_quiet]).  The only class fact it reads is [DispOk]: at the state deflate_run hands to the compression
    function, a need_more or finish_started answer comes with no room (true of every RT walk at Z_FINISH).  The
    FINISH_STATE states never reach the function ([DispOk'], left disjunct).
    Part B: [quiet_inv], the same over any invariant of M1's shape (init / open / M1Session's closing, fin and dead),
    given the init and open states' DispOk; class SF0's instance [m1_quiet].  The call may carry new byte input
    (gz_comp's first Z_FINISH call carries what gzwrite buffered); the dead state is excluded by the hypothesis that
    a FINISH_STATE call has no input (else deflate answers Z_BUF_ERROR and writes nothing).
    Part C, the session form: [rt_sess_quiet_cls]: after any run of M1 calls from deflateInit2, a Z_FINISH call whose
    room is unchanged (gz_comp's [have] is 0) returned Z_STREAM_END.  Class SF0 here; huff / rle in M1QuietHR;
    level 0 is a premise of the whole form there. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.StreamPos plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwDrain plain_halts.ZRTreeState plain_halts.DfArm plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M1.M1Session ubsan_agrees.J2M1.M1Frame plain_halts.J2M1.M1Calls ubsan_agrees.J2M1.M1Run ubsan_agrees.J2M1.M1Hdr ubsan_agrees.J2M1.M1Keep ubsan_agrees.J2M1.M1Keep3 plain_halts.J2M1.M1Start.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Part A: the call, class-free *)

(** A drain that leaves bytes pending has filled the room. *)
Lemma flush_pending_full : forall s, 0 <= zs_availout (d_strm s) ->
  bw_out (ts_bw (d_ts (flush_pending s))) <> [] -> zs_availout (d_strm (flush_pending s)) = 0.
Proof.
  intros s Ha. unfold flush_pending. cbv zeta.
  set (pd := bw_out (ts_bw (tr_flush_bits (d_ts s)))).
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen pd)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (zs_availout (d_strm s)) 0) as [E0|E0]; intros Hne.
    + exact E0.
    + cbn [d_strm setD_strm setD_ts setZ_out setZ_availout setZ_totalout zs_availout]. lia.
  - destruct (Z.eqb_spec (zlen pd) 0) as [E0|E0]; intros Hne; exfalso; apply Hne.
    + cbn [d_ts setD_ts]. fold pd.
      assert (Hl : length pd = 0%nat) by (unfold zlen in E0; lia).
      apply length_zero_iff_nil in Hl. exact Hl.
    + cbn [d_ts setD_strm setD_ts set_bw ts_bw bw_out]. apply skipn_all2. unfold zlen in *. lia.
Qed.

Lemma flush_pending_avo : forall s, 0 <= zs_availout (d_strm s) -> 0 <= zs_availout (d_strm (flush_pending s)).
Proof.
  intros s Ha. destruct (flush_pending_frame s) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H).
  pose proof (H Ha) as H1. exact (flush_pending_avo_nonneg s Ha).
Qed.

(** The trailer: Z_STREAM_END, or bytes still pending and no room. *)
Lemma trailer_quiet : forall s c t1, 0 <= zs_availout (d_strm s) -> deflate_trailer s = DfRet c t1 ->
  c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros s c t1 Ha E. unfold deflate_trailer in E. cbv zeta in E.
  match type of E with context [flush_pending (setD_ts ?T s)] => set (s1 := flush_pending (setD_ts T s)) in E;
    assert (Hf : bw_out (ts_bw (d_ts s1)) <> [] -> zs_availout (d_strm s1) = 0)
      by (apply flush_pending_full; exact Ha) end.
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s1)))) 0) eqn:Ez.
  - left. destruct (Z.ltb 0 (d_wrap s1)); cbn [d_ts setD_wrap] in E; rewrite Ez in E; cbn [negb] in E;
      injection E as <- _; reflexivity.
  - right.
    assert (Hne : bw_out (ts_bw (d_ts s1)) <> []) by (intros N; rewrite N in Ez; cbn in Ez; discriminate Ez).
    pose proof (Hf Hne) as H0.
    destruct (Z.ltb 0 (d_wrap s1)); injection E as _ <-; cbn [d_strm setD_wrap]; exact H0.
Qed.

(** What the compression function promises at Z_FINISH (every RT walk does). *)
Definition DispOk (s : DSt) : Prop :=
  forall bs sa, dispatch Z_FINISH s = (bs, sa) ->
    0 <= zs_availout (d_strm sa) /\ ((bs = NeedMore \/ bs = FinishStarted) -> zs_availout (d_strm sa) = 0).

(** ... or the state is a FINISH_STATE one, which deflate_run never hands to it. *)
Definition DispOk' (s : DSt) : Prop :=
  (d_status s = FINISH_STATE /\ zs_in (d_strm s) = [] /\ ls_lookahead (d_ls s) = 0) \/ DispOk s.

Lemma run_quiet : forall s c t1, 0 <= zs_availout (d_strm s) -> DispOk' s ->
  deflate_run Z_FINISH s = DfRet c t1 -> c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros s c t1 Ha HD E. unfold deflate_run in E. cbv zeta in E.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in E. cbn [negb andb] in E.
  change (Z.eqb Z_FINISH Z_FINISH) with true in E. cbn [negb] in E.
  change (Z.eqb Z_FINISH Z_PARTIAL_FLUSH) with false in E. change (Z.eqb Z_FINISH Z_BLOCK) with false in E.
  change (Z.eqb Z_FINISH Z_FULL_FLUSH) with false in E. cbn [negb] in E.
  destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)
            || negb (Z.eqb (d_status s) FINISH_STATE)) eqn:Ec; cbv iota in E.
  - assert (HD' : DispOk s).
    { destruct HD as [(Es & Ei & El) | HD]; [|exact HD]. exfalso.
      rewrite Es, Ei, El in Ec. cbn in Ec. discriminate Ec. }
    destruct (dispatch Z_FINISH s) as [bs sa] eqn:Ed.
    destruct (HD' bs sa Ed) as (Ha' & Hna).
    destruct bs; cbv iota zeta in E.
    + injection E as <- <-. right.
      destruct (Z.eqb (zs_availout (d_strm sa)) 0); cbn [d_strm setD_lastflush];
        exact (Hna (or_introl eq_refl)).
    + (* BlockDone: the stored marker block, then the drain *)
      set (sc := setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa) in E.
      assert (Hac : 0 <= zs_availout (d_strm sc)) by exact Ha'.
      pose proof (flush_pending_avo sc Hac) as Hae.
      destruct (Z.eqb (zs_availout (d_strm (flush_pending sc))) 0) eqn:Ez.
      * injection E as <- <-. right. cbn [d_strm setD_lastflush]. apply Z.eqb_eq. exact Ez.
      * destruct (Z.leb (d_wrap (flush_pending sc)) 0).
        -- injection E as <- _. left. reflexivity.
        -- exact (trailer_quiet _ c t1 Hae E).
    + injection E as <- <-. right.
      destruct (Z.eqb (zs_availout (d_strm sa)) 0); cbn [d_strm setD_lastflush setD_status];
        exact (Hna (or_intror eq_refl)).
    + destruct (Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0).
      * injection E as <- _. left. reflexivity.
      * exact (trailer_quiet (setD_status FINISH_STATE sa) c t1 Ha' E).
  - destruct (Z.leb (d_wrap s) 0).
    + injection E as <- _. left. reflexivity.
    + exact (trailer_quiet _ c t1 Ha E).
Qed.

(** The state deflate_body hands to deflate_run (after the header, if one is due). *)
Definition body_run_state (s : DSt) : DSt :=
  let s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s in
  if Z.eqb (d_status s0) INIT_STATE then flush_pending (zlib_header s0)
  else if Z.eqb (d_status s0) GZIP_STATE then flush_pending (gzip_header s0)
  else s0.

Lemma body_run_state_id : forall s, d_status s <> INIT_STATE -> d_status s <> GZIP_STATE -> body_run_state s = s.
Proof.
  intros s H1 H2. unfold body_run_state. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H1). cbn [andb]. cbv iota.
  rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_neq _ _) H2). reflexivity.
Qed.

Lemma body_quiet : forall s c t1, 0 <= zs_availout (d_strm s) ->
  (d_status s = FINISH_STATE -> zs_in (d_strm s) = []) ->
  DispOk' (body_run_state s) ->
  deflate_body Z_FINISH s = DfRet c t1 -> c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros s c t1 Ha Hfin HD E. unfold deflate_body in E. unfold body_run_state in HD. cbv zeta in E, HD.
  destruct (Z.eqb (d_status s) FINISH_STATE && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) eqn:Eb.
  { exfalso. apply andb_prop in Eb. destruct Eb as [E1 E2]. apply Z.eqb_eq in E1. rewrite (Hfin E1) in E2.
    cbn in E2. discriminate E2. }
  cbv iota in E.
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s)
    in E, HD.
  assert (Ha0 : 0 <= zs_availout (d_strm s0)) by (unfold s0; destruct (_ && _); exact Ha).
  destruct (Z.eqb (d_status s0) INIT_STATE).
  - assert (Ha1 : 0 <= zs_availout (d_strm (zlib_header s0))) by exact Ha0.
    destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (zlib_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
    + exact (run_quiet _ c t1 (flush_pending_avo _ Ha1) HD E).
    + injection E as <- <-. right. cbn [d_strm setD_lastflush]. apply (flush_pending_full _ Ha1).
      intros N. rewrite N in Ez. cbn in Ez. discriminate Ez.
  - destruct (Z.eqb (d_status s0) GZIP_STATE).
    + assert (Ha1 : 0 <= zs_availout (d_strm (gzip_header s0))) by exact Ha0.
      destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (gzip_header s0)))))) 0) eqn:Ez; cbn [negb] in E.
      * exact (run_quiet _ c t1 (flush_pending_avo _ Ha1) HD E).
      * injection E as <- <-. right. cbn [d_strm setD_lastflush]. apply (flush_pending_full _ Ha1).
        intros N. rewrite N in Ez. cbn in Ez. discriminate Ez.
    + exact (run_quiet _ c t1 Ha0 HD E).
Qed.

(** The whole Z_FINISH call. *)
Theorem deflate_quiet : forall t0 c t1, 0 < zs_availout (d_strm t0) ->
  (d_status t0 = FINISH_STATE -> zs_in (d_strm t0) = []) ->
  (bw_out (ts_bw (d_ts t0)) = [] -> DispOk' (body_run_state (setD_lastflush Z_FINISH t0))) ->
  (bw_out (ts_bw (d_ts t0)) <> [] -> DispOk' (body_run_state (flush_pending (setD_lastflush Z_FINISH t0)))) ->
  deflate Z_FINISH t0 = DfRet c t1 -> c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros t0 c t1 Hao Hfin HD0 HD1 E. unfold deflate in E.
  change (Z.ltb Z_BLOCK Z_FINISH || Z.ltb Z_FINISH 0) with false in E. cbv iota in E.
  change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in E. rewrite andb_false_r in E. cbv iota in E.
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in E.
  set (s0 := setD_lastflush Z_FINISH t0) in E, HD0, HD1.
  assert (Ha0 : 0 <= zs_availout (d_strm s0)) by (unfold s0; cbn [d_strm setD_lastflush]; lia).
  assert (Hfin0 : d_status s0 = FINISH_STATE -> zs_in (d_strm s0) = []) by exact Hfin.
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0) eqn:Ez; cbn [negb] in E; cbv iota in E.
  - assert (Hnil : bw_out (ts_bw (d_ts t0)) = []).
    { apply Z.eqb_eq in Ez. unfold zlen in Ez. change (d_ts s0) with (d_ts t0) in Ez.
      apply length_zero_iff_nil. lia. }
    rewrite andb_false_r in E. cbv iota in E.
    exact (body_quiet s0 c t1 Ha0 Hfin0 (HD0 Hnil) E).
  - assert (Hne : bw_out (ts_bw (d_ts t0)) <> []).
    { intros N. change (d_ts s0) with (d_ts t0) in Ez. rewrite N in Ez. cbn in Ez. discriminate Ez. }
    destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0) eqn:Ea.
    + injection E as <- <-. right. cbn [d_strm setD_lastflush]. apply Z.eqb_eq. exact Ea.
    + destruct (flush_pending_frame s0) as (_ & _ & _ & Est & Ein & _).
      apply (body_quiet (flush_pending s0) c t1 (flush_pending_avo _ Ha0)).
      * rewrite Est, Ein. exact Hfin0.
      * exact (HD1 Hne).
      * exact E.
Qed.

(** ** 2. Part B: any invariant of M1's shape; class SF0 *)

(** The FINISH_STATE states, every class: deflate_run never calls the function. *)
Lemma fs_dispok : forall t extra ao, d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = [] ->
  ls_lookahead (d_ls t) = 0 ->
  DispOk' (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
  /\ DispOk' (body_run_state (flush_pending (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))).
Proof.
  intros t extra ao Hs Hin Hla.
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  destruct (flush_pending_frame x0) as (Els & _ & _ & Est1 & Ein1 & _).
  assert (Hst0 : d_status x0 = FINISH_STATE) by exact Hs.
  assert (Hin0 : zs_in (d_strm x0) = []) by exact Hin.
  assert (Hla0 : ls_lookahead (d_ls x0) = 0) by exact Hla.
  split.
  - rewrite body_run_state_id by (rewrite Hst0; unfold FINISH_STATE, INIT_STATE, GZIP_STATE; discriminate).
    left. exact (conj Hst0 (conj Hin0 Hla0)).
  - rewrite body_run_state_id by (rewrite Est1, Hst0; unfold FINISH_STATE, INIT_STATE, GZIP_STATE; discriminate).
    left. rewrite Est1, Ein1, Els. exact (conj Hst0 (conj Hin0 Hla0)).
Qed.

Lemma dead_absurd : forall wbits t fed extra, m1_dead wbits t fed ->
  (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) -> False.
Proof.
  intros wbits t fed extra (Hs & Hn) Hnd. apply Hn. exact (proj1 (app_eq_nil _ _ (Hnd Hs))).
Qed.

(** A quiet call from a state of an invariant: Z_STREAM_END, or no room left. *)
Definition quiet_at (inv : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed extra ao c t1, inv wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
    (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) -> 0 < ao ->
    deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.

(** Any invariant of M1's shape: the init and open states' DispOk give the quiet call. *)
Theorem quiet_inv : forall (ini opn : Z -> DSt -> list Z -> Prop),
  (forall wbits t fed extra ao, m1_wb_ok wbits -> ini wbits t fed ->
     Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
     bw_out (ts_bw (d_ts t)) = []
     /\ DispOk' (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))) ->
  (forall wbits t fed extra ao, opn wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
     DispOk' (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
     /\ DispOk' (body_run_state (flush_pending (setD_lastflush Z_FINISH
                                                 (next_call_rt t (zs_in (d_strm t) ++ extra) ao))))) ->
  quiet_at (fun wbits t fed => m1_wb_ok wbits
                               /\ (ini wbits t fed \/ opn wbits t fed \/ m1_closing wbits t fed \/ m1_fin wbits t fed
                                   \/ m1_dead wbits t fed)).
Proof.
  intros ini opn Hini Hopn wbits t fed extra ao c t1 (Hw & Hst) Hx Hnd Hao E.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in E.
  apply (deflate_quiet t0 c t1); [exact Hao | exact Hnd | | | exact E].
  - intros _. destruct Hst as [Hi | [Ho | [Hc | [Hf | Hd]]]].
    + exact (proj2 (Hini wbits t fed extra ao Hw Hi Hx Hao)).
    + exact (proj1 (Hopn wbits t fed extra ao Ho Hx Hao)).
    + pose proof Hc as (hdr & evs0 & evf & _ & Hs & _ & Hla & _).
      exact (proj1 (fs_dispok t extra ao Hs (Hnd Hs) Hla)).
    + pose proof Hf as (_ & _ & _ & Hs & _ & Hla & _).
      exact (proj1 (fs_dispok t extra ao Hs (Hnd Hs) Hla)).
    + exfalso. exact (dead_absurd wbits t fed extra Hd Hnd).
  - intros Hne. destruct Hst as [Hi | [Ho | [Hc | [Hf | Hd]]]].
    + exfalso. apply Hne. exact (proj1 (Hini wbits t fed extra ao Hw Hi Hx Hao)).
    + exact (proj2 (Hopn wbits t fed extra ao Ho Hx Hao)).
    + pose proof Hc as (hdr & evs0 & evf & _ & Hs & _ & Hla & _).
      exact (proj2 (fs_dispok t extra ao Hs (Hnd Hs) Hla)).
    + pose proof Hf as (_ & _ & _ & Hs & _ & Hla & _).
      exact (proj2 (fs_dispok t extra ao Hs (Hnd Hs) Hla)).
    + exfalso. exact (dead_absurd wbits t fed extra Hd Hnd).
Qed.

(** Class SF0. *)
Lemma dispok_sf0 : forall g wrap slid Ins toks x, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> DsInv g wrap slid Ins toks x ->
  m1_cfg_ok (d_cfg x) -> m1_side g toks x -> 0 <= zs_availout (d_strm x) -> DispOk x.
Proof.
  intros g wrap slid Ins toks x Hg HI Hcfg Hside Ha bs sa E.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  rewrite (dispatch_sf Z_FINISH x Hcfg) in E.
  assert (Hfin : forall bs' s', (bs', s') = (bs, sa) ->
            (( (bs' = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs' = FinishDone /\ 1 <= zs_availout (d_strm s')) )
             \/ (bs' = NeedMore /\ zs_availout (d_strm s') = 0)) ->
            0 <= zs_availout (d_strm sa)
            /\ ((bs = NeedMore \/ bs = FinishStarted) -> zs_availout (d_strm sa) = 0)).
  { intros bs' s' Eq H. injection Eq as <- <-.
    destruct H as [[(-> & H0) | (-> & H1)] | (-> & H0)].
    - split; [lia | intros _; exact H0].
    - split; [lia | intros [N|N]; discriminate N].
    - split; [lia | intros _; exact H0]. }
  destruct (cfg_func (dg_level (d_cfg x))) eqn:Ecf.
  - destruct (slow_call_fin g _ _ wrap slid Ins toks x Hg HI Ha)
      as (bs' & s' & evs & Efn & _ & _ & _ & _ & _ & _ & _ (* D3 (a): span *) & Hout).
    rewrite Efn in E. apply (Hfin bs' s' E).
    destruct Hout as [(evs0 & evf & _ & _ & _ & _ & _ & _ & _ & _ & Hbs & _) | (slid' & Ins' & toks' & Hn & Ha0 & _)];
      [left; exact Hbs | right; exact (conj Hn Ha0)].
  - destruct (proj1 (proj2 Hside) ltac:(rewrite <- Ecfg; exact Ecf)) as (HB & HD & _).
    destruct (fast_call_fin g _ _ wrap slid Ins toks x Hg HI HB HD Ha)
      as (bs' & s' & evs & Efn & _ & _ & _ & _ & _ & _ & _ (* D3 (a): span *) & Hout).
    rewrite Efn in E. apply (Hfin bs' s' E).
    destruct Hout as [(evs0 & evf & _ & _ & _ & _ & _ & _ & _ & _ & Hbs & _) | (slid' & Ins' & toks' & Hn & Ha0 & _)];
      [left; exact Hbs | right; exact (conj Hn Ha0)].
  - destruct (slow_call_fin g _ _ wrap slid Ins toks x Hg HI Ha)
      as (bs' & s' & evs & Efn & _ & _ & _ & _ & _ & _ & _ (* D3 (a): span *) & Hout).
    rewrite Efn in E. apply (Hfin bs' s' E).
    destruct Hout as [(evs0 & evf & _ & _ & _ & _ & _ & _ & _ & _ & Hbs & _) | (slid' & Ins' & toks' & Hn & Ha0 & _)];
      [left; exact Hbs | right; exact (conj Hn Ha0)].
Qed.

Lemma open_dispok : forall wbits t fed extra ao, m1_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  0 < ao ->
  DispOk' (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
  /\ DispOk' (body_run_state (flush_pending (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))).
Proof.
  intros wbits t fed extra ao
         (hdr & evs & slid & Ins & toks & Hh & Hs & Hw & Hev & Hl & HC & HT & HI & Hfed & Hcfg & Hside) Hx Hao.
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  pose proof Hcfg as (Hg & _).
  assert (HI0 : DsInv (d_cfg t) (m1_wrap wbits) slid Ins toks x0)
    by exact (dsinv_lastflush _ _ _ _ _ _ Z_FINISH (dsinv_ncr _ _ _ _ _ t extra ao HI Hx)).
  assert (HS0 : m1_side (d_cfg t) toks x0)
    by exact (side_lastflush _ _ _ Z_FINISH (side_ncr _ _ _ (zs_in (d_strm t) ++ extra) ao Hside)).
  assert (Hst0 : d_status x0 = BUSY_STATE) by exact Hs.
  assert (Ha0 : 0 <= zs_availout (d_strm x0)) by (unfold x0; cbn; lia).
  destruct (flush_pending_frame x0) as (Els & Ecf1 & Ewr1 & Est1 & _).
  split.
  - rewrite body_run_state_id by (rewrite Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate). right.
    exact (dispok_sf0 _ _ _ _ _ x0 Hg HI0 Hcfg HS0 Ha0).
  - rewrite body_run_state_id by (rewrite Est1, Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate).
    right.
    apply (dispok_sf0 _ _ _ _ _ _ Hg (dsinv_flush_pending _ _ _ _ _ _ HI0)).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_flush_pending _ _ _ HS0).
    + exact (flush_pending_avo _ Ha0).
Qed.

Lemma init_dispok : forall wbits t fed extra ao, m1_wb_ok wbits -> m1_init wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  bw_out (ts_bw (d_ts t)) = []
  /\ DispOk' (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao))).
Proof.
  intros wbits t fed extra ao Hw (Hst & Hwr & Hfed & Hin & Hdn & Hout & Hbw & HI & Hcfg & Hwb & Hside) Hx Hao.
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
  right.
  pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]].
  - assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, HI0.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = flush_pending (zlib_header x0)).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with false by reflexivity end.
      cbv iota. change (d_status x0) with (d_status t). rewrite Hst. reflexivity. }
    rewrite E.
    destruct (flush_pending_frame (zlib_header x0)) as (_ & Ecf1 & _).
    apply (dispok_sf0 _ _ _ _ _ _ Hg (dsinv_flush_pending _ _ _ _ _ _ (dsinv_zlib_headerw _ _ _ _ _ HI0 Hdn0 Hss))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_flush_pending _ _ _ (side_zlib_headerw _ _ _ HS0 Hss)).
    + exact (flush_pending_avo (zlib_header x0) Ha0).
  - assert (Ew1 : m1_wrap wbits = 0) by (apply m1_wrap_r; lia). rewrite Ew1 in Hwr, HI0.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = setD_status BUSY_STATE x0).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with true by reflexivity end.
      cbv iota. reflexivity. }
    rewrite E.
    apply (dispok_sf0 _ _ _ _ _ _ Hg (dsinv_setstatus _ _ _ _ _ _ BUSY_STATE HI0)).
    + exact Hcfg.
    + exact (side_setstatus _ _ _ BUSY_STATE HS0).
    + exact Ha0.
  - assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, HI0.
    replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
    assert (E : body_run_state x0 = flush_pending (gzip_header x0)).
    { unfold body_run_state. cbv zeta. change (d_status x0) with (d_status t). change (d_wrap x0) with (d_wrap t).
      rewrite Hst, Hwr.
      match goal with |- context [if ?b then setD_status BUSY_STATE x0 else x0] =>
        replace b with false by reflexivity end.
      cbv iota. change (d_status x0) with (d_status t). rewrite Hst. reflexivity. }
    rewrite E.
    destruct (flush_pending_frame (gzip_header x0)) as (_ & Ecf1 & _).
    apply (dispok_sf0 _ _ _ _ _ _ Hg (dsinv_flush_pending _ _ _ _ _ _ (dsinv_gzip_header _ _ _ _ _ HI0 Hdn0))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_flush_pending _ _ _ (side_gzip_header _ _ _ HS0)).
    + exact (flush_pending_avo (gzip_header x0) Ha0).
Qed.

Theorem m1_quiet : quiet_at m1_inv.
Proof. exact (quiet_inv m1_init m1_open init_dispok open_dispok). Qed.

(** ** 3. Part C: the session form *)

(** A quiet call that left the room as it found it ended the session: M1's keep gives the ended state. *)
Theorem quiet_end_of : forall inv ended, sess_keep m1_op inv ended -> quiet_at inv ->
  forall wbits t fed extra ao c t1, inv wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
    (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) -> 0 < ao ->
    deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    zs_availout (d_strm t1) = ao -> c = Z_STREAM_END /\ ended wbits t1 (fed ++ extra).
Proof.
  intros inv ended Hk Hq wbits t fed extra ao c t1 Hinv Hx Hnd Hao E Eav.
  destruct (Hq wbits t fed extra ao c t1 Hinv Hx Hnd Hao E) as [Ec | Ea]; [|lia].
  split; [exact Ec|].
  assert (Hok : m1_op (RtCall extra ao Z_FINISH))
    by (unfold m1_op, rt_call_ok; split; [exact Hx | split; [lia | right; reflexivity]]).
  destruct (Hk wbits t fed (RtCall extra ao Z_FINISH) c t1 Hinv Hok E) as (_ & Hend).
  exact (Hend Ec).
Qed.

Theorem m1_quiet_end : forall wbits t fed extra ao c t1, m1_inv wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) = ao -> c = Z_STREAM_END /\ m1_ended wbits t1 (fed ++ extra).
Proof. exact (quiet_end_of m1_inv m1_ended m1_keep m1_quiet). Qed.

(** After any run of M1 calls from deflateInit2 at a class [cls level strategy = b], a Z_FINISH call (byte input,
    some room, and no input if the stream is already at FINISH_STATE) that leaves the room unchanged returned
    Z_STREAM_END.  gz_comp's Z_FINISH loop ends on exactly that ([have] is 0). *)
Definition rt_sess_quiet_cls (cls : Z -> Z -> bool) (b : bool) : Prop :=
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
    zs_availout (d_strm t1) = ao ->
    c = Z_STREAM_END.

(** Every configuration. *)
Definition M1_quiet : Prop := rt_sess_quiet_cls (fun _ _ => true) true.

Lemma rt_sess_quiet_split : forall cls, rt_sess_quiet_cls cls true -> rt_sess_quiet_cls cls false -> M1_quiet.
Proof.
  intros cls H1 H2 level wbits strategy t0 ops codes t extra ao c t1 _.
  destruct (cls level strategy) eqn:E.
  - exact (H1 level wbits strategy t0 ops codes t extra ao c t1 E).
  - exact (H2 level wbits strategy t0 ops codes t extra ao c t1 E).
Qed.

Theorem sess_quiet_cls : forall inv ended cls b, sess_start_cls inv cls b -> sess_keep m1_op inv ended ->
  quiet_at inv -> rt_sess_quiet_cls cls b.
Proof.
  intros inv ended cls b Hs Hk Hq level wbits strategy t0 ops codes t extra ao c t1 Hc Hw Hnew Hok Hrun Hop Hnd E Eav.
  pose proof (Hs level wbits strategy t0 Hc Hw Hnew) as I0.
  destruct (sess_run m1_op inv ended Hk wbits ops t0 [] codes t Hok I0 Hrun) as (It & _).
  destruct Hop as (Hx & Hao & _).
  destruct (Hq wbits t ([] ++ rt_fed ops) extra ao c t1 It Hx Hnd Hao E) as [Ec | Ea]; [exact Ec | lia].
Qed.

Theorem m1_quiet_sf0 : rt_sess_quiet_cls m1_sf0_b true.
Proof. exact (sess_quiet_cls m1_inv m1_ended m1_sf0_b true m1_start m1_keep m1_quiet). Qed.

(** The run with the quiet call appended, for M1's face ([last] of its codes is the call's). *)
Lemma rt_run_snoc : forall ops t0 codes t o c t1, rt_run ops t0 = Some (codes, t) -> rt_op_step o t = DfRet c t1 ->
  rt_run (ops ++ [o]) t0 = Some (codes ++ [c], t1).
Proof.
  induction ops as [|o' os IH]; intros t0 codes t o c t1 Hr Ho.
  - cbn [rt_run] in Hr. injection Hr as <- <-. cbn [app rt_run]. rewrite Ho. reflexivity.
  - cbn [rt_run app] in Hr |- *.
    destruct (rt_op_step o' t0) as [c' t'|]; [|discriminate Hr].
    destruct (rt_run os t') as [[cs t2]|] eqn:E2; [|discriminate Hr].
    injection Hr as <- <-.
    rewrite (IH t' cs _ o c t1 E2 Ho). reflexivity.
Qed.

Lemma rt_fed_snoc : forall ops o, rt_fed (ops ++ [o]) = rt_fed ops ++ op_fed o.
Proof.
  induction ops as [|o' os IH]; intros o.
  - cbn [app]. rewrite rt_fed_cons. cbn [rt_fed]. rewrite !app_nil_r. reflexivity.
  - cbn [app]. rewrite !rt_fed_cons, IH, app_assoc. reflexivity.
Qed.
