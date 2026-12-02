(** * J2M2.M2KeepF — the fast walk of a call made from M2's open state (J2-M2, RT side;             ,           )

    M2KeepS's [m2_slow_walk] for deflate_fast (levels 1-3): from [m2_open_w] at any flush other than Z_NO_FLUSH,
    when the call's first fill drains the parked inserts, the fast loop runs from the fill (M2Fill) at Z_FINISH's
    trips (DfLoop's [df_loop_finish]), with the fast side invariant carried through the fill (M2Side).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After M1Status2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2KeepS.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem m2_fast_walk : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks ->
  cfg_func (dg_level (d_cfg s)) = DfFast -> f <> Z_NO_FLUSH ->
  0 <= zs_availout (d_strm s) ->
  ls_insert (d_ls (ds_fill s)) = 0 ->
  exists s' evs slid' Ins' toks' ob,
    df_loop (ds_fuel s) f s = (ob, s')
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
    /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = [] /\ 0 <= zs_availout (d_strm s')
          /\ DsInv (d_cfg s) (m1_wrap wbits) slid' Ins' toks' s'
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
       \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hfast Hf Havo Hins0.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & _).
  set (g := d_cfg s) in *.
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  pose proof (ds_fill_idem g slid s (g2_geom _ _ _ Hg) eq_refl HW HK) as Hid.
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
  fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
  set (sf := ds_fill s) in *.
  rewrite (ins_view_id _ Hins0) in HI1v.
  assert (Efuel : ds_fuel s = S (Z.to_nat (zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s)) + 1))
    by (unfold ds_fuel; lia).
  pose proof (fill_measure g slid slid1 s sf HSP HW) as Hmeas.
  pose proof (zlen_nonneg (zs_in (d_strm s))) as Hin0. pose proof (wi_la _ _ _ _ HW) as Hla0.
  assert (Havof : 0 <= zs_availout (d_strm sf)) by (rewrite (sp_avout _ _ _ _ _ _ _ HSP); exact Havo).
  (* the fast side invariant at the fill *)
  assert (Hsidef : m1_side g toks sf) by exact (m1_side_fill g toks s sf slid slid1 HSP Ets Hside).
  destruct (proj1 (proj2 Hsidef) Hfast) as (HBf & HDf & HSf).
  destruct (df_loop_finish (S (Z.to_nat (zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s)) + 1))
              g _ _ (m1_wrap wbits) slid1 Ins1 toks sf Hg HI1v HBf HDf Havof
              ltac:(rewrite Hmeas; lia))
    as (s' & evs & slid' & Ins' & toks' & ob & Eloop & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT' & Hend
        & Hsnap & HEvX & HB' & HWl).
  destruct (HWl (proj2 (proj2 Hsidef))) as (HWt' & HWe').
  exists s', evs, slid', Ins', toks', ob.
  assert (Eloop' : df_loop (ds_fuel s) f s = (ob, s')).
  { rewrite (df_loop_flush _ f s Hf), Efuel, (df_loop_fill _ Z_FINISH s Hid). fold sf. exact Eloop. }
  pose proof (df_loop_status _ _ _ _ _ Eloop) as Est'.
  pose proof (di_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (di_wrap _ _ _ _ _ _ HI') as Ewr'.
  destruct (Hsnap ltac:(lia) HSf) as (HS' & Hsnaps).
  split; [exact Eloop'|].
  split.
  - apply (m2_open_w_after wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hopen).
    + exact (pend_of_dsinv _ _ _ _ _ _ HI').
    + exact HO'.
    + exact H0'.
    + rewrite <- Ets, <- (sp_out _ _ _ _ _ _ _ HSP), <- (sp_avout _ _ _ _ _ _ _ HSP). exact HCh'.
    + destruct (sp_donex _ _ _ _ _ _ _ HSP) as (nd1 & E1). destruct Hdnx' as (nd2 & E2).
      exists (nd1 ++ nd2). rewrite E2, E1, app_assoc. reflexivity.
    + rewrite Hcons'. exact (sp_cons _ _ _ _ _ _ _ HSP).
    + rewrite <- (sp_bs _ _ _ _ _ _ _ HSP). exact HT'.
    + exact Hsnaps.
    + exact HWe'.
    + apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX ltac:(lia))].
      intros e He. exact (proj2 (proj2 He)).
    + split; [intros E; unfold g in Hfast; rewrite Hfast in E; discriminate E|].
      split; [intros _; exact (conj HB' (conj HD' HS')) | exact HWt'].
    + rewrite Est', Estat. reflexivity.
    + exact Ecfg'.
    + rewrite Ewr', Hw. reflexivity.
    + destruct Hend as [(_ & _ & _ & Ha & _) | (_ & Ha)]; lia.
    + left. intros F. exfalso. exact (F (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ HI'))).
  - split; [exact Ecfg'|]. destruct Hend as [(Eob & Hla' & Hin' & Havo' & Hent') | (Eob & Havo')].
    + left. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hent'.
      split; [exact Eob|]. split; [exact Hla'|]. split; [exact Hin'|]. split; [exact Havo'|].
      split; [exact HI'|]. rewrite Ecfg'. lia.
    + right. exact (conj Eob Havo').
Qed.
