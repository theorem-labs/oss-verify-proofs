(** * J2M2.M2NoFl — a Z_NO_FLUSH call from M2's open state (J2-M2, RT side;             ,           )

    M1's Z_NO_FLUSH op from [m2_open] (inserts possibly parked):
    - [fill_open]: the call's first fill, alone, leaves an open state with no new event;
    - [m2_slow_nf] / [m2_fast_nf]: the loop at Z_NO_FLUSH always answers need_more. When the first fill drains the
      parked inserts the walk is        's [ds_loop_nf] / [df_loop_nf] from the fill (M1SlowNF / M1Calls); when it
      does not, the input is spent with lookahead below MIN_MATCH (M2Small) and the loop answers need_more at that
      fill, with no trip;
    - [run_nf] / [body_nf] / [m2_nf_call]: deflate_run, deflate_body and deflate at Z_NO_FLUSH, open to open, never
      Z_STREAM_END.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After M1SlowNF M1Calls
  M1Status2 M1Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Small M2KeepS M2CallS M2RunS M2Short
  M2ShortW.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The first fill alone *)

Lemma fill_open : forall wbits s fed hdr its slid Ins toks,
  m2_open_w wbits s fed hdr its slid Ins toks ->
  exists slid1 Ins1,
    m2_open_w wbits (ds_fill s) fed hdr (its ++ map SEv []) slid1 Ins1 toks /\ d_cfg (ds_fill s) = d_cfg s.
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  set (g := d_cfg s) in *.
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
  fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
  assert (Hsmf : ins_ok (ds_fill s)).
  { destruct (fill_ok (ds_need s) s ltac:(destruct HPv as ((Hi & _) & _); exact Hi)
                ltac:(pose proof (go_maxd _ (g2_geom _ _ _ Hg)); pose proof (go_ws_lo _ (g2_geom _ _ _ Hg));
                      unfold g in *; lia) Hsm)
      as (Hs1 & _). exact Hs1. }
  exists slid1, Ins1. split; [|exact Ecfg1].
  apply (m2_open_w_after wbits s fed hdr its slid Ins toks (ds_fill s) [] slid1 Ins1 toks Hopen).
  - exact (conj HI1v HP1).
  - constructor.
  - constructor.
  - cbn [EvChain]. split; [rewrite Ets; reflexivity|].
    split; [exact (sp_out _ _ _ _ _ _ _ HSP) | exact (sp_avout _ _ _ _ _ _ _ HSP)].
  - exact (sp_donex _ _ _ _ _ _ _ HSP).
  - exact (sp_cons _ _ _ _ _ _ _ HSP).
  - cbn [EvTile]. exact (sp_bs _ _ _ _ _ _ _ HSP).
  - constructor.
  - constructor.
  - constructor.
  - exact (m1_side_fill g toks s (ds_fill s) slid slid1 HSP Ets Hside).
  - exact Estat.
  - exact Ecfg1.
  - exact Ewr1.
  - rewrite (sp_avout _ _ _ _ _ _ _ HSP). exact Havo.
  - exact Hsmf.
Qed.

(** In the short case the loop answers need_more at its first fill. *)
Lemma loop_nf_short : forall wbits s fed hdr its slid Ins toks,
  m2_open_w wbits s fed hdr its slid Ins toks -> ls_insert (d_ls (ds_fill s)) <> 0 ->
  ds_step Z_NO_FLUSH s = DsRet NeedMore (ds_fill s) /\ df_step Z_NO_FLUSH s = DsRet NeedMore (ds_fill s).
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen Hins.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  set (g := d_cfg s) in *.
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  pose proof (g2_geom _ _ _ Hg) as HG.
  assert (Hmd : 0 <= dg_max_dist g) by (pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  assert (Hi0 : 0 <= ls_insert (d_ls s)) by (destruct HPv as ((Hi & _) & _); exact Hi).
  destruct (fill_short_ok g slid s HG eq_refl HW HK Hi0 Hmd Hsm Hins) as (Hin & Hsmall).
  destruct (fill_ok (ds_need s) s Hi0 Hmd Hsm) as (_ & Hi1). fold (ds_fill s) in Hi1.
  assert (Hla : ls_lookahead (d_ls (ds_fill s)) < MIN_LOOKAHEAD) by (unfold MIN_MATCH, MIN_LOOKAHEAD in *; lia).
  destruct (fill_drained g slid s HG eq_refl HW HK Hla) as (Hneed & _).
  assert (Hneedf : ds_need (ds_fill s) = true) by (unfold ds_need; apply Z.ltb_lt; exact Hla).
  split.
  - unfold ds_step. rewrite Hneed, Hneedf. reflexivity.
  - unfold df_step. rewrite Hneed, Hneedf. reflexivity.
Qed.

(** ** 2. The loops at Z_NO_FLUSH *)

Theorem m2_slow_nf : forall wbits s fed hdr its slid Ins toks,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfSlow ->
  exists s' evs slid' Ins' toks',
    ds_loop (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s.
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen Hslow.
  assert (Efuel : ds_fuel s = S (pred (ds_fuel s))) by (unfold ds_fuel; lia).
  destruct (Z.eq_dec (ls_insert (d_ls (ds_fill s))) 0) as [H0f|H0f].
  - pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
    set (g := d_cfg s) in *.
    destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
    pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
    assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
    assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
    pose proof (ds_fill_idem g slid s (g2_geom _ _ _ Hg) eq_refl HW HK) as Hid.
    destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
      as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
    fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
    rewrite (ins_view_id _ H0f) in HI1v.
    assert (Havof : 0 <= zs_availout (d_strm (ds_fill s))) by (rewrite (sp_avout _ _ _ _ _ _ _ HSP); exact Havo).
    destruct (ds_loop_nf (ds_fuel s) g _ _ (m1_wrap wbits) slid1 Ins1 toks (ds_fill s) Hg HI1v Havof)
      as (s' & evs & slid' & Ins' & toks' & Eloop & HI' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT' & Havo' & Hzr & HSpN).
    assert (Eloop' : ds_loop (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')).
    { rewrite Efuel, (ds_loop_fill _ Z_NO_FLUSH s Hid), <- Efuel. exact Eloop. }
    pose proof (ds_loop_status _ _ _ _ _ Eloop) as Est'.
    pose proof (di_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (di_wrap _ _ _ _ _ _ HI') as Ewr'.
    assert (HSf : ZRSideInv g toks (ds_fill s)) by exact (side_fill g toks s (ds_fill s) slid slid1 HSP Ets
                                                            (proj1 Hside Hslow)).
    destruct (Hzr ltac:(lia) HSf) as (HS' & Hsnap).
    exists s', evs, slid', Ins', toks'.
    split; [exact Eloop'|]. split; [|exact Ecfg'].
    apply (m2_open_w_after wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hopen).
    + exact (pend_of_dsinv _ _ _ _ _ _ HI').
    + exact HO'.
    + exact H0'.
    + rewrite <- Ets, <- (sp_out _ _ _ _ _ _ _ HSP), <- (sp_avout _ _ _ _ _ _ _ HSP). exact HCh'.
    + destruct (sp_donex _ _ _ _ _ _ _ HSP) as (nd1 & E1). destruct Hdnx' as (nd2 & E2).
      exists (nd1 ++ nd2). rewrite E2, E1, app_assoc. reflexivity.
    + rewrite Hcons'. exact (sp_cons _ _ _ _ _ _ _ HSP).
    + rewrite <- (sp_bs _ _ _ _ _ _ _ HSP). exact HT'.
    + exact (evsnap_dfsnap _ _ Hsnap).
    + exact (evsnap_win _ _ Hsnap).
    + exact HSpN.
    + split; [intros _; exact HS'|].
      split; [intros E; unfold g in Hslow; rewrite Hslow in E; discriminate E|].
      destruct HS' as (_ & _ & _ & _ & _ & _ & Hw'). exact Hw'.
    + rewrite Est', Estat. reflexivity.
    + exact Ecfg'.
    + rewrite Ewr', Hw. reflexivity.
    + exact Havo'.
    + left. intros F. exfalso. exact (F (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ HI'))).
  - destruct (fill_open wbits s fed hdr its slid Ins toks Hopen) as (slid1 & Ins1 & Hw1 & Ecfg1).
    exists (ds_fill s), [], slid1, Ins1, toks.
    split; [rewrite Efuel, ds_loop_S, (proj1 (loop_nf_short wbits s fed hdr its slid Ins toks Hopen H0f));
            reflexivity|].
    split; [exact Hw1 | exact Ecfg1].
Qed.

Lemma df_loop_S' : forall n f s, df_loop (S n) f s
  = match df_step f s with DsCont s' => df_loop n f s' | DsRet bs s' => (Some bs, s') | DsBreak s' => (None, s') end.
Proof. reflexivity. Qed.

Theorem m2_fast_nf : forall wbits s fed hdr its slid Ins toks,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfFast ->
  exists s' evs slid' Ins' toks',
    df_loop (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s.
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen Hfast.
  assert (Efuel : ds_fuel s = S (pred (ds_fuel s))) by (unfold ds_fuel; lia).
  destruct (Z.eq_dec (ls_insert (d_ls (ds_fill s))) 0) as [H0f|H0f].
  - pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
    set (g := d_cfg s) in *.
    destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
    pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
    assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
    assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
    pose proof (ds_fill_idem g slid s (g2_geom _ _ _ Hg) eq_refl HW HK) as Hid.
    destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
      as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
    fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
    rewrite (ins_view_id _ H0f) in HI1v.
    assert (Havof : 0 <= zs_availout (d_strm (ds_fill s))) by (rewrite (sp_avout _ _ _ _ _ _ _ HSP); exact Havo).
    assert (Hsidef : m1_side g toks (ds_fill s)) by exact (m1_side_fill g toks s (ds_fill s) slid slid1 HSP Ets Hside).
    destruct (proj1 (proj2 Hsidef) Hfast) as (HBf & HDf & HSf).
    destruct (df_loop_nf (ds_fuel s) g _ _ (m1_wrap wbits) slid1 Ins1 toks (ds_fill s) Hg HI1v HBf HDf
                Havof)
      as (s' & evs & slid' & Ins' & toks' & Eloop & HI' & HD' & HB' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT'
          & Havo' & Hsn & HWl & HSpN).
    assert (Eloop' : df_loop (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')).
    { rewrite Efuel, (df_loop_fill _ Z_NO_FLUSH s Hid), <- Efuel. exact Eloop. }
    pose proof (df_loop_status _ _ _ _ _ Eloop) as Est'.
    pose proof (di_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (di_wrap _ _ _ _ _ _ HI') as Ewr'.
    destruct (Hsn ltac:(lia) HSf) as (HS' & Hsnap).
    exists s', evs, slid', Ins', toks'.
    split; [exact Eloop'|]. split; [|exact Ecfg'].
    apply (m2_open_w_after wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hopen).
    + exact (pend_of_dsinv _ _ _ _ _ _ HI').
    + exact HO'.
    + exact H0'.
    + rewrite <- Ets, <- (sp_out _ _ _ _ _ _ _ HSP), <- (sp_avout _ _ _ _ _ _ _ HSP). exact HCh'.
    + destruct (sp_donex _ _ _ _ _ _ _ HSP) as (nd1 & E1). destruct Hdnx' as (nd2 & E2).
      exists (nd1 ++ nd2). rewrite E2, E1, app_assoc. reflexivity.
    + rewrite Hcons'. exact (sp_cons _ _ _ _ _ _ _ HSP).
    + rewrite <- (sp_bs _ _ _ _ _ _ _ HSP). exact HT'.
    + exact Hsnap.
    + exact (proj2 (HWl (proj2 (proj2 Hsidef)))).
    + exact (HSpN ltac:(lia)).
    + split; [intros E; unfold g in Hfast; rewrite Hfast in E; discriminate E|].
      split; [intros _; exact (conj HB' (conj HD' HS')) | exact (proj1 (HWl (proj2 (proj2 Hsidef))))].
    + rewrite Est', Estat. reflexivity.
    + exact Ecfg'.
    + rewrite Ewr', Hw. reflexivity.
    + exact Havo'.
    + left. intros F. exfalso. exact (F (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ HI'))).
  - destruct (fill_open wbits s fed hdr its slid Ins toks Hopen) as (slid1 & Ins1 & Hw1 & Ecfg1).
    exists (ds_fill s), [], slid1, Ins1, toks.
    split; [rewrite Efuel, df_loop_S', (proj2 (loop_nf_short wbits s fed hdr its slid Ins toks Hopen H0f));
            reflexivity|].
    split; [exact Hw1 | exact Ecfg1].
Qed.

(** ** 3. deflate_run / deflate_body / deflate at Z_NO_FLUSH *)

Theorem run_nf : forall wbits s fed c t1,
  m2_open wbits s fed -> deflate_run Z_NO_FLUSH s = DfRet c t1 -> m2_open wbits t1 fed /\ c = Z_OK.
Proof.
  intros wbits s fed c t1 Ho Hrun.
  destruct (m2_open_w_of _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
  pose proof Hw as (Hh & Hst & Hwr & _ & _ & _ & _ & _ & _ & Hcfg & _ & Havo & _).
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true in Hrun. cbn [negb andb] in Hrun.
  rewrite orb_false_r in Hrun. revert Hrun.
  destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)) eqn:Ecnd;
    intros Hrun; cbv iota in Hrun.
  - rewrite (dispatch_sf Z_NO_FLUSH s Hcfg) in Hrun.
    revert Hrun. destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf; intros Hrun; cbv iota in Hrun.
    + exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
    + unfold deflate_fast in Hrun.
      destruct (m2_fast_nf wbits s fed hdr its slid Ins toks Hw Ecf)
        as (s' & evs & slid' & Ins' & toks' & Eloop & Hw' & _).
      rewrite Eloop in Hrun. cbv beta iota zeta in Hrun.
      exact (ret_open wbits s' fed c t1 (m2_open_of_w _ _ _ _ _ _ _ _ Hw') Hrun).
    + unfold deflate_slow in Hrun.
      destruct (m2_slow_nf wbits s fed hdr its slid Ins toks Hw Ecf)
        as (s' & evs & slid' & Ins' & toks' & Eloop & Hw' & _).
      rewrite Eloop in Hrun. cbv beta iota zeta in Hrun.
      exact (ret_open wbits s' fed c t1 (m2_open_of_w _ _ _ _ _ _ _ _ Hw') Hrun).
  - change (Z.eqb Z_NO_FLUSH Z_FINISH) with false in Hrun. cbn [negb] in Hrun. cbv iota in Hrun.
    injection Hrun as <- <-. split; [exact Ho | reflexivity].
Qed.

Theorem body_nf : forall wbits s fed c t1,
  m2_open wbits s fed -> deflate_body Z_NO_FLUSH s = DfRet c t1 -> m2_open wbits t1 fed /\ c = Z_OK.
Proof.
  intros wbits s fed c t1 Ho Hb.
  pose proof Ho as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Eb : deflate_body Z_NO_FLUSH s = deflate_run Z_NO_FLUSH s).
  { unfold deflate_body. cbv zeta. rewrite Hst.
    replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    cbn [andb]. cbv iota. rewrite Hst.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
    reflexivity. }
  rewrite Eb in Hb.
  exact (run_nf wbits s fed c t1 Ho Hb).
Qed.

Theorem m2_nf_call : forall wbits t fed extra ao c t1,
  m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  deflate Z_NO_FLUSH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_open wbits t1 (fed ++ extra) /\ c <> Z_STREAM_END.
Proof.
  intros wbits t fed extra ao c t1 Ho Hex Hao Hd.
  pose proof (m2_open_ncr _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  change (Z.ltb Z_BLOCK Z_NO_FLUSH || Z.ltb Z_NO_FLUSH 0) with false in Hd.
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (m2_open_lastflush _ _ _ Z_NO_FLUSH Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush Z_NO_FLUSH t0))))) 0)); cbv iota in Hd.
  - pose proof (m2_open_flush_pending _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush Z_NO_FLUSH t0)))) 0); cbv iota in Hd.
    + injection Hd as <- <-. split; [exact (m2_open_lastflush _ _ _ _ Ho2) | discriminate].
    + destruct (body_nf wbits _ _ c t1 Ho2 Hd) as (Ho' & ->). split; [exact Ho' | discriminate].
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush Z_NO_FLUSH t0)))) 0)
              && (Z.leb (RANK Z_NO_FLUSH) (RANK (d_lastflush t0))) && negb (Z.eqb Z_NO_FLUSH Z_FINISH));
      cbv iota in Hd.
    + injection Hd as <- <-. split; [exact Ho1 | discriminate].
    + destruct (body_nf wbits _ _ c t1 Ho1 Hd) as (Ho' & ->). split; [exact Ho' | discriminate].
Qed.
