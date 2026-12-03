(** * J2M2.M2CallF — a flush-marker call from M2's open state, fast walk (J2-M2, RT side;             ,           )

    M2CallS / M2WalkS for deflate_fast:
    - [tail_open_fast]: at the loop's break, deflate_fast's tail ([ds_tail _ false true]) is the slow tail
      (DfFast's [ds_tail_epl_irrelevant]: no pending literal, DfSide's [matchavail = 0]), run at the view
      (M2CallS.[ds_tail_ins_view]); the fast side invariant survives it (prevlen / matchlen unchanged, the block
      starting at strstart);
    - [FastWalkSpec] / [FastShortSpec] / [fast_walk_spec]: the walk, split by what the first fill does; the drained
      case is M2KeepF.[m2_fast_walk].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Tail M2CallS M2KeepF M2Small.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The fast side invariant after the tail *)

Lemma side_after_tail_fast : forall g s s0, cfg_func (dg_level g) = DfFast ->
  DfSide (d_ls s0) -> ls_matchavail (d_ls s) = 0 ->
  ls_prevlen (d_ls s) = ls_prevlen (d_ls s0) -> ls_matchlen (d_ls s) = ls_matchlen (d_ls s0) ->
  0 <= ls_blockstart (d_ls s) -> DfSnap (d_ts s) -> m1_side g [] (ins_view s).
Proof.
  intros g s s0 Hfast HD Hma Hpl Hml Hbs HS. split; [|split; [|constructor]].
  - intros E. rewrite Hfast in E. discriminate E.
  - intros _. split; [unfold BsFloor; cbn [d_ls ins_view setD_ls ls_blockstart setL_insert]; intros Hb; lia|].
    split; [|exact HS].
    unfold DfSide in *. destruct HD as (_ & Hpl0 & Hml0).
    cbn [d_ls ins_view setD_ls ls_matchavail ls_prevlen ls_matchlen setL_insert].
    rewrite Hpl, Hml. exact (conj Hma (conj Hpl0 Hml0)).
Qed.

(** ** 2. The tail at the break *)

Lemma tail_open_fast : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfFast ->
  ls_lookahead (d_ls s) = 0 -> ls_strstart (d_ls s) < 2 * dg_w_size (d_cfg s) -> f <> Z_FINISH ->
  exists evs bs s',
    ds_tail f false true s = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid Ins []
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ ls_matchlen (d_ls s') < MIN_MATCH /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s').
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hfast Hla Hssw Hf.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  destruct (proj1 (proj2 Hside) Hfast) as (HB0 & HD0 & HS0).
  assert (Hma0 : ls_matchavail (d_ls s) = 0) by exact (proj1 HD0).
  rewrite (ds_tail_epl_irrelevant f true s Hma0).
  rewrite <- (ds_tail_ins_view f true s).
  destruct (ds_tail_marker_w (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks (ins_view s) f Hg HIv Hla Havo Hf)
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst' & Hsnap & Epl' & Eml' & HWe).
  destruct (Hsnap ltac:(lia) HS0) as (Hsnap' & Hsnaps).
  pose proof (di_cfg _ _ _ _ _ _ (proj1 Hinv)) as Ecfg'. pose proof (di_wrap _ _ _ _ _ _ (proj1 Hinv)) as Ewr'.
  pose proof (matchlen_break _ _ _ _ _ _ (proj1 Hinv) Hla') as Hml'.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HIv)) as Hss0.
  exists evs, bs, s'.
  split; [exact E|]. split; [exact Hbs|].
  split.
  - apply (m2_open_w_after wbits s fed hdr its slid Ins toks s' evs slid Ins [] Hopen Hinv).
    + eapply Forall_impl; [|exact Hevs]. intros ev (He & _). exact He.
    + eapply Forall_impl; [|exact Hevs]. intros ev (_ & Hl & _). exact Hl.
    + exact Hch.
    + exists []. rewrite app_nil_r. exact Hdn.
    + rewrite Hdn, Hin. reflexivity.
    + rewrite Hbs'. exact Htile.
    + exact Hsnaps.
    + exact (HWe (proj2 (proj2 Hside))).
    + apply (spanok_tail _ _ _ _ _ Hevs (g2_u16 _ _ _ Hg)). rewrite sw_tail_s2_ss. exact Hssw.
    + exact (side_after_tail_fast _ s' (ins_view s) Hfast HD0 Hma' Epl' Eml'
               ltac:(rewrite Hbs'; exact Hss0) Hsnap').
    + exact Hst'.
    + exact Ecfg'.
    + exact (eq_trans Ewr' (eq_sym Hw)).
    + exact Havo'.
    + pose proof (ds_tail_small f true (ins_view s) Hla) as Hts. rewrite E in Hts. left. exact Hts.
  - split; [exact Hla'|]. split; [exact Hma'|]. split; [exact Hml'|]. rewrite Hbs', Hss'. reflexivity.
Qed.

(** ** 3. The walk, as a statement, and its reduction to the short case *)

Definition FastWalkSpec : Prop :=
  forall wbits s fed hdr its slid Ins toks f,
    m2_open_w wbits s fed hdr its slid Ins toks ->
    cfg_func (dg_level (d_cfg s)) = DfFast -> f <> Z_NO_FLUSH ->
    exists s' evs slid' Ins' toks' ob,
      df_loop (ds_fuel s) f s = (ob, s')
      /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
      /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
         \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).

Definition FastShortSpec : Prop :=
  forall wbits s fed hdr its slid Ins toks f,
    m2_open_w wbits s fed hdr its slid Ins toks ->
    cfg_func (dg_level (d_cfg s)) = DfFast -> f <> Z_NO_FLUSH ->
    ls_insert (d_ls (ds_fill s)) <> 0 ->
    exists s' evs slid' Ins' toks' ob,
      df_loop (ds_fuel s) f s = (ob, s')
      /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
      /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
         \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).

Theorem fast_walk_spec : FastShortSpec -> FastWalkSpec.
Proof.
  intros Hshort wbits s fed hdr its slid Ins toks f Hw Hfast Hf.
  destruct (Z.eq_dec (ls_insert (d_ls (ds_fill s))) 0) as [H0|H0];
    [|exact (Hshort wbits s fed hdr its slid Ins toks f Hw Hfast Hf H0)].
  pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Havo & _).
  destruct (m2_fast_walk wbits s fed hdr its slid Ins toks f Hw Hfast Hf Havo H0)
    as (s' & evs & slid' & Ins' & toks' & ob & E & Hw' & Ecfg & Hend).
  exists s', evs, slid', Ins', toks', ob.
  split; [exact E|]. split; [exact Hw'|]. split; [exact Ecfg|].
  destruct Hend as [(Eob & Hla & Hin & _ & _ & Hss) | (Eob & Ha)]; [left | right]; auto.
Qed.
