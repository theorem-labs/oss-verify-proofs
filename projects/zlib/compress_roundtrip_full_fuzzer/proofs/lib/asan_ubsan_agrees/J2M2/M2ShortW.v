(** * J2M2.M2ShortW — the short walk, assembled (J2-M2, RT side;             ,           )

    - [view_step_open]: after the first fill and one trip run at the view (SwStep's / DfStep's step lemma), the
      real state is open again, with the inserted set re-chosen as what the chains reach (M2Reach);
    - [short_break]: a first fill that comes back with no lookahead leaves an open state with no new event;
    - [short_step_slow]: with one byte of lookahead, ONE slow trip;
    - [slow_short_walk]: SlowShortSpec's conclusion, from [ins_small].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require SwEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwArmPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Small M2Reach M2Short.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** A trip that keeps insert and spends one byte of lookahead keeps [ins_small]. *)
Lemma small_step : forall a x, ins_small a -> ls_insert (d_ls x) = ls_insert (d_ls a) ->
  ls_lookahead (d_ls x) = ls_lookahead (d_ls a) - 1 -> ins_small x.
Proof. unfold ins_small, ins_small_l. intros a x H Ei El N. rewrite Ei, El in *. specialize (H N). lia. Qed.

Local Ltac vsimp :=
  cbn [ins_view d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ls
       ls_prev ls_head ls_strstart ls_insert ls_lookahead ls_blockstart ls_matchlen setL_insert] in *.

(** ** 1. One trip at the view, back to the open state *)

Lemma view_step_open : forall wbits s fed hdr its slid Ins toks slid1 Ins1 x evs slid' Ins' toks',
  m2_open_w wbits s fed hdr its slid Ins toks ->
  DsInv (d_cfg s) (m1_wrap wbits) slid1 Ins1 toks (ins_view (ds_fill s)) -> pend_ok Ins1 (ds_fill s) ->
  StepPres (d_cfg s) slid slid1 (d_ls s) (d_ls (ds_fill s)) (d_strm s) (d_strm (ds_fill s)) ->
  d_ts (ds_fill s) = d_ts s -> d_status (ds_fill s) = d_status s ->
  ls_head (d_ls x) = ls_head (d_ls (ds_fill s)) -> ls_prev (d_ls x) = ls_prev (d_ls (ds_fill s)) ->
  ls_insert (d_ls x) = ls_insert (d_ls (ds_fill s)) ->
  ls_strstart (d_ls x) = ls_strstart (d_ls (ds_fill s)) + 1 ->
  d_status x = d_status (ds_fill s) ->
  DsInv (d_cfg s) (m1_wrap wbits) slid' Ins' toks' (ins_view x) ->
  Forall (EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm (ins_view x)))) evs ->
  Forall (fun ev => fe_last ev = 0) evs ->
  EvChain evs (ts_bw (d_ts (ins_view (ds_fill s)))) (zs_out (d_strm (ins_view (ds_fill s))))
              (zs_availout (d_strm (ins_view (ds_fill s))))
              (ts_bw (d_ts (ins_view x))) (zs_out (d_strm (ins_view x))) (zs_availout (d_strm (ins_view x))) ->
  (exists nd, zs_done (d_strm (ins_view x)) = zs_done (d_strm (ins_view (ds_fill s))) ++ nd) ->
  zs_done (d_strm (ins_view x)) ++ zs_in (d_strm (ins_view x))
  = zs_done (d_strm (ins_view (ds_fill s))) ++ zs_in (d_strm (ins_view (ds_fill s))) ->
  EvTile evs (slid1 + ls_blockstart (d_ls (ins_view (ds_fill s)))) (slid' + ls_blockstart (d_ls (ins_view x))) ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks ev)) evs ->
  Forall SpanOk evs ->
  m1_side (d_cfg s) toks' (ins_view x) ->
  0 <= zs_availout (d_strm (ins_view x)) -> ins_ok x ->
  m2_open_w wbits x fed hdr (its ++ map SEv evs) slid' (reach_of (d_cfg s) (d_ls x)) toks'.
Proof.
  intros wbits s fed hdr its slid Ins toks slid1 Ins1 x evs slid' Ins' toks'
         Hopen HI1v HP1 HSP Ets Estat Ehd Epv Eins Ess Est HI' HO' H0' HCh' Hdnx' Hcons' HT' HS' HW' HSp' Hside' Havo'
         Hsmx.
  pose proof Hopen as (Hh & Hst & Hw & _).
  apply (m2_open_w_after wbits s fed hdr its slid Ins toks x evs slid' (reach_of (d_cfg s) (d_ls x)) toks' Hopen).
  - split.
    + exact (dsinv_reach _ _ _ _ _ _ HI').
    + destruct HP1 as (Hi0 & Hlt). split; [rewrite Eins, Ess; lia|].
      intros p R.
      assert (HIp : Ins1 p).
      { apply (reach_of_step (d_cfg s) Ins1 (d_ls (ins_view (ds_fill s))) (d_ls x) (di_chain _ _ _ _ _ _ HI1v));
          [exact Epv | exact Ehd | vsimp; lia | exact R]. }
      pose proof (Hlt p HIp) as Hp. rewrite Eins, Ess. lia.
  - exact HO'.
  - exact H0'.
  - rewrite <- Ets, <- (sp_out _ _ _ _ _ _ _ HSP), <- (sp_avout _ _ _ _ _ _ _ HSP). exact HCh'.
  - destruct (sp_donex _ _ _ _ _ _ _ HSP) as (nd1 & E1). destruct Hdnx' as (nd2 & E2). vsimp.
    exists (nd1 ++ nd2). rewrite E2, E1, app_assoc. reflexivity.
  - vsimp. rewrite Hcons'. exact (sp_cons _ _ _ _ _ _ _ HSP).
  - rewrite <- (sp_bs _ _ _ _ _ _ _ HSP). exact HT'.
  - exact HS'.
  - exact HW'.
  - exact HSp'.
  - exact Hside'.
  - rewrite Est. exact Estat.
  - exact (di_cfg _ _ _ _ _ _ HI').
  - exact (eq_trans (di_wrap _ _ _ _ _ _ HI') (eq_sym Hw)).
  - exact Havo'.
  - exact Hsmx.
Qed.

(** ** 2. The first fill comes back empty: nothing to walk *)

Lemma short_break : forall wbits s fed hdr its slid Ins toks,
  m2_open_w wbits s fed hdr its slid Ins toks ->
  ls_lookahead (d_ls (ds_fill s)) = 0 ->
  exists slid1 Ins1,
    ds_need s = true
    /\ m2_open_w wbits (ds_fill s) fed hdr (its ++ map SEv []) slid1 Ins1 toks
    /\ d_cfg (ds_fill s) = d_cfg s /\ zs_in (d_strm (ds_fill s)) = []
    (* D3 (a) (mmap-port): the empty first fill is a fill *)
    /\ ls_strstart (d_ls (ds_fill s)) < 2 * dg_w_size (d_cfg s).
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen Hla.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  set (g := d_cfg s) in *.
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  destruct (fill_drained g slid s (g2_geom _ _ _ Hg) eq_refl HW HK ltac:(rewrite Hla; unfold MIN_LOOKAHEAD; lia))
    as (Hneed & Hin).
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
  fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
  (* r1: the fill came back with no lookahead, so the widened insert fact holds whatever insert is *)
  assert (Hsmf : ins_ok (ds_fill s)) by (right; exact Hla).
  exists slid1, Ins1.
  split; [exact Hneed|].
  split; [|split; [exact Ecfg1 | split; [exact Hin |
    pose proof (SwEntry.ds_fill_entry g slid s (g2_geom _ _ _ Hg) eq_refl HW) as Hent;
    unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hent; lia]]].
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

Lemma ds_loop_S : forall n f s, ds_loop (S n) f s
  = match ds_step f s with DsCont s' => ds_loop n f s' | DsRet bs s' => (Some bs, s') | DsBreak s' => (None, s') end.
Proof. reflexivity. Qed.

Lemma ds_loop_break : forall n f s, f <> Z_NO_FLUSH -> ds_need s = true ->
  ls_lookahead (d_ls (ds_fill s)) = 0 -> ds_loop (S n) f s = (None, ds_fill s).
Proof.
  intros n f s Hf Hneed Hla. rewrite ds_loop_S. unfold ds_step. rewrite Hneed.
  replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  rewrite andb_false_r. rewrite Hla. reflexivity.
Qed.

(** ** 3. One byte of lookahead: one slow trip *)

Lemma short_step_slow : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfSlow -> f <> Z_NO_FLUSH ->
  ls_lookahead (d_ls (ds_fill s)) = 1 ->
  exists x evs slid' toks',
    (ds_step f s = DsCont x \/ (ds_step f s = DsRet NeedMore x /\ zs_availout (d_strm x) = 0))
    /\ m2_open_w wbits x fed hdr (its ++ map SEv evs) slid' (reach_of (d_cfg s) (d_ls x)) toks'
    /\ d_cfg x = d_cfg s /\ ls_lookahead (d_ls x) = 0 /\ zs_in (d_strm x) = []
    /\ ls_insert (d_ls x) = ls_insert (d_ls (ds_fill s)).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hslow Hf Hla1.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  set (g := d_cfg s) in *.
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  assert (Hshort : ls_lookahead (d_ls (ds_fill s)) < MIN_LOOKAHEAD) by (rewrite Hla1; unfold MIN_LOOKAHEAD; lia).
  destruct (fill_drained g slid s (g2_geom _ _ _ Hg) eq_refl HW HK Hshort) as (Hneed & Hin).
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
  fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
  assert (Hsmf : ins_small (ds_fill s)).
  { destruct (fill_ok (ds_need s) s ltac:(destruct HPv as ((Hi & _) & _); exact Hi)
                ltac:(pose proof (go_maxd _ (g2_geom _ _ _ Hg)); pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)); unfold g in *; lia) Hsm)
      as ([Hs1 | Hs1] & _); [exact Hs1|].
    exfalso. unfold ds_fill in Hla1. lia. }
  assert (Havof : 0 <= zs_availout (d_strm (ins_view (ds_fill s))))
    by (vsimp; rewrite (sp_avout _ _ _ _ _ _ _ HSP); exact Havo).
  (* no pending match can be emitted with one byte of lookahead *)
  assert (Hml : ls_matchlen (d_ls (ds_fill s)) < MIN_MATCH).
  { destruct (Z_lt_le_dec (ls_matchlen (d_ls (ds_fill s))) MIN_MATCH) as [L|L]; [exact L|]. exfalso.
    destruct (di_cand _ _ _ _ _ _ HI1v L) as (_ & _ & _ & _ & Hle & _).
    vsimp. rewrite Hla1 in Hle. unfold MIN_MATCH in L. lia. }
  assert (Hla3 : ls_lookahead (d_ls (ds_fill s)) < MIN_MATCH) by (rewrite Hla1; unfold MIN_MATCH; lia).
  (* the real trip and the trip at the view *)
  assert (Estep : ds_step f s = ds_body Z_FINISH (ds_fill s)).
  { unfold ds_step. rewrite Hneed.
    replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
    rewrite andb_false_r. rewrite Hla1. reflexivity. }
  assert (Hfv : ds_fill (ins_view (ds_fill s)) = ins_view (ds_fill s)).
  { unfold ds_fill at 1. exact (fill_view_noop g slid s (g2_geom _ _ _ Hg) eq_refl HW HK Hneed Hshort _). }
  assert (Eview : ds_step Z_FINISH (ins_view (ds_fill s)) = ds_body Z_FINISH (ins_view (ds_fill s))).
  { unfold ds_step. rewrite Hfv.
    change (Z.eqb Z_FINISH Z_NO_FLUSH) with false. rewrite andb_false_r.
    replace (Z.eqb (ls_lookahead (d_ls (ins_view (ds_fill s)))) 0) with false
      by (symmetry; apply Z.eqb_neq; vsimp; rewrite Hla1; discriminate).
    rewrite andb_false_r. reflexivity. }
  pose proof (ds_body_view_short Z_FINISH (ds_fill s) Hla3 Hml) as Herase.
  pose proof (ds_body_short_frame Z_FINISH (ds_fill s) Hla3 Hml) as (Hnb & Ehd & Epv & Eins & Ess & Ela & Ein' & Est').
  (* the side invariant at the view of the fill *)
  assert (HZf : ZRSideInv g toks (ins_view (ds_fill s)))
    by exact (side_fill g toks s (ds_fill s) slid slid1 HSP Ets (proj1 Hside Hslow)).
  pose proof (ds_step_finish_s g _ _ (m1_wrap wbits) slid1 Ins1 toks (ins_view (ds_fill s)) Hg HI1v Havof)
    as Hfin.
  revert Herase Hnb Ehd Epv Eins Ess Ela Ein' Est' Estep.
  destruct (ds_body Z_FINISH (ds_fill s)) as [x|bs x|x]; intros Herase Hnb Ehd Epv Eins Ess Ela Ein' Est' Estep;
    cbn [stp] in Ehd, Epv, Eins, Ess, Ela, Ein', Est'.
  - (* a trip that continues *)
    revert Herase Eview.
    destruct (ds_body Z_FINISH (ins_view (ds_fill s))) as [a|b a|a]; intros Herase Eview;
      cbn [step_erase] in Herase; try contradiction.
    subst a.
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [Hcont | (s' & _ & _ & _ & _ & Eret & _)]];
      [rewrite Eview in Ebrk; discriminate Ebrk | | rewrite Eview in Eret; discriminate Eret].
    destruct Hcont as (s' & evs & slid' & Ins' & toks' & Econt & HI' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT'
                       & Havo' & _ & Hzr & _ & HSpS).
    rewrite Eview in Econt. injection Econt as <-.
    destruct (Hzr ltac:(lia) HZf) as (HZ' & Hsnap).
    exists x, evs, slid', toks'.
    split; [left; exact Estep|].
    split.
    + apply (view_step_open wbits s fed hdr its slid Ins toks slid1 Ins1 x evs slid' Ins' toks' Hopen
               HI1v HP1 HSP Ets Estat Ehd Epv Eins Ess Est' HI' HO' H0' HCh' Hdnx' Hcons' HT'
               (evsnap_dfsnap _ _ Hsnap) (evsnap_win _ _ Hsnap) (spanok_all _ _ _ _ Hg HSpS)).
      * split; [intros _; exact HZ'|].
        split; [intros E; unfold g in Hslow; rewrite Hslow in E; discriminate E|].
        exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HZ')))))).
      * exact Havo'.
      * left. exact (small_step _ _ Hsmf Eins Ela).
    + split; [exact (di_cfg _ _ _ _ _ _ HI')|]. split; [rewrite Ela, Hla1; reflexivity|].
      split; [rewrite Ein'; exact Hin | exact Eins].
  - (* a trip that returns NeedMore (the output ran out at its flush) *)
    revert Herase Eview.
    destruct (ds_body Z_FINISH (ins_view (ds_fill s))) as [a|b a|a]; intros Herase Eview;
      cbn [step_erase] in Herase; try contradiction.
    destruct Herase as (<- & ->).
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [(s' & _ & _ & _ & _ & Econt & _) | Hret]];
      [rewrite Eview in Ebrk; discriminate Ebrk | rewrite Eview in Econt; discriminate Econt |].
    destruct Hret as (s' & evs & slid' & Ins' & toks' & Eret & HI' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT'
                      & Hav0 & Hzr & _ & HSpS).
    rewrite Eview in Eret. injection Eret as -> <-.
    destruct (Hzr ltac:(lia) HZf) as (HZ' & Hsnap).
    exists x, evs, slid', toks'.
    split; [right; split; [exact Estep | exact Hav0]|].
    split.
    + apply (view_step_open wbits s fed hdr its slid Ins toks slid1 Ins1 x evs slid' Ins' toks' Hopen
               HI1v HP1 HSP Ets Estat Ehd Epv Eins Ess Est' HI' HO' H0' HCh' Hdnx' Hcons' HT'
               (evsnap_dfsnap _ _ Hsnap) (evsnap_win _ _ Hsnap) (spanok_all _ _ _ _ Hg HSpS)).
      * split; [intros _; exact HZ'|].
        split; [intros E; unfold g in Hslow; rewrite Hslow in E; discriminate E|].
        exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HZ')))))).
      * rewrite Hav0. lia.
      * left. exact (small_step _ _ Hsmf Eins Ela).
    + split; [exact (di_cfg _ _ _ _ _ _ HI')|]. split; [rewrite Ela, Hla1; reflexivity|].
      split; [rewrite Ein'; exact Hin | exact Eins].
  - exfalso. exact (Hnb x eq_refl).
Qed.

(** ** 4. The short slow walk *)

Theorem slow_short_walk : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> ins_ok s ->
  cfg_func (dg_level (d_cfg s)) = DfSlow -> f <> Z_NO_FLUSH ->
  ls_insert (d_ls (ds_fill s)) <> 0 ->
  exists s' evs slid' Ins' toks' ob,
    ds_loop (ds_fuel s) f s = (ob, s')
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
    /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
       \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hsm Hslow Hf Hins.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & _).
  set (g := d_cfg s) in *.
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  pose proof (g2_geom _ _ _ Hg) as HG.
  assert (Hmd : 0 <= dg_max_dist g) by (pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  assert (Hi0 : 0 <= ls_insert (d_ls s)) by (destruct HPv as ((Hi & _) & _); exact Hi).
  destruct (fill_short_ok g slid s HG eq_refl HW HK Hi0 Hmd Hsm Hins) as (Hin & Hsmall).
  destruct (fill_ok (ds_need s) s Hi0 Hmd Hsm) as (_ & Hi1). fold (ds_fill s) in Hi1.
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & _ & _ & HSP & _ & _ & _ & _).
  fold (ds_fill s) in HSP.
  pose proof (sp_lagrow _ _ _ _ _ _ _ HSP) as Hlag. pose proof (wi_la _ _ _ _ HW) as Hla0.
  assert (Hfuel : ds_fuel s = S (S (Z.to_nat (zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s)))))
    by (unfold ds_fuel; lia).
  unfold MIN_MATCH in Hsmall.
  destruct (Z.eq_dec (ls_lookahead (d_ls (ds_fill s))) 0) as [L0|L0].
  - destruct (short_break wbits s fed hdr its slid Ins toks Hopen L0)
      as (slid2 & Ins2 & Hneed & Hw2 & Ecfg2 & Hin2 & Hss2).
    exists (ds_fill s), [], slid2, Ins2, toks, None.
    split; [rewrite Hfuel; exact (ds_loop_break _ f s Hf Hneed L0)|].
    split; [exact Hw2|]. split; [exact Ecfg2|]. left. split; [reflexivity|]. split; [exact L0|]. split; [exact Hin2 | rewrite Ecfg2; exact Hss2].
  - assert (L1 : ls_lookahead (d_ls (ds_fill s)) = 1) by lia.
    destruct (short_step_slow wbits s fed hdr its slid Ins toks f Hopen Hslow Hf L1)
      as (x & evs & slid' & toks' & Hstep & Hwx & Ecfgx & Hlax & Hinx & Einsx).
    destruct Hstep as [Ecnt | (Eret & Hav0)].
    + assert (Hlafx : ls_lookahead (d_ls (ds_fill x)) = 0).
      { unfold ds_fill. rewrite (proj1 (fill_nil (ds_need x) x Hinx ltac:(rewrite Einsx; lia)
                                         ltac:(rewrite Ecfgx; exact Hmd))).
        exact Hlax. }
      destruct (short_break wbits x fed hdr (its ++ map SEv evs) slid' (reach_of g (d_ls x)) toks' Hwx Hlafx)
        as (slid2 & Ins2 & Hneedx & Hw2 & Ecfg2 & Hin2 & Hss2).
      exists (ds_fill x), evs, slid2, Ins2, toks', None.
      split; [rewrite Hfuel; rewrite ds_loop_S, Ecnt; exact (ds_loop_break _ f x Hf Hneedx Hlafx)|].
      split; [cbn [map] in Hw2; rewrite app_nil_r in Hw2; exact Hw2|].
      split; [rewrite Ecfg2; exact Ecfgx|]. left. split; [reflexivity|]. split; [exact Hlafx|]. split; [exact Hin2 | rewrite Ecfg2; exact Hss2].
    + exists x, evs, slid', (reach_of g (d_ls x)), toks', (Some NeedMore).
      split; [rewrite Hfuel; rewrite ds_loop_S, Eret; reflexivity|].
      split; [exact Hwx|]. split; [exact Ecfgx|]. right. split; [reflexivity | exact Hav0].
Qed.
