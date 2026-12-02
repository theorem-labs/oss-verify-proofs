(** * J2M2.M2Open — M2's open state with its witnesses, and the moves a marker call makes on it
      (J2-M2, RT side;             ,           )

    [m2_open_w wbits t fed hdr its slid Ins toks] is the body of [m2_open] with the witnesses explicit, so a call's
    pieces can append to a KNOWN item list:
    - [m2_open_w_after]: a walk's run (events, ledgers, DsInvP, side invariant) appends its events
      ([its ++ map SEv evs']);        's M1After.[m1_open_after] on items;
    - [m2_open_w_align] / [m2_open_w_stored0]: Z_PARTIAL_FLUSH's [tr_align] / Z_SYNC_FLUSH's and Z_FULL_FLUSH's
      empty stored block append [SAlign] / [SStored0];
    - [m2_open_w_clear_hash] / [m2_open_w_full_reset]: Z_FULL_FLUSH's history reset (M2Pend), with no token queued.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side
  M2Small.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The witness form *)

Definition m2_open_w (wbits : Z) (t : DSt) (fed hdr : list Z) (its : list SItem) (slid : Z) (Ins : Z -> Prop)
  (toks : list Tok) : Prop :=
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ DsInvP (d_cfg t) (m1_wrap wbits) slid Ins toks t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg_ok (d_cfg t) /\ m1_side (d_cfg t) toks (ins_view t)
    /\ 0 <= zs_availout (d_strm t)
    /\ ins_ok t.

Lemma m2_open_of_w : forall wbits t fed hdr its slid Ins toks,
  m2_open_w wbits t fed hdr its slid Ins toks -> m2_open wbits t fed.
Proof. intros wbits t fed hdr its slid Ins toks H. exists hdr, its, slid, Ins, toks. exact H. Qed.

Lemma m2_open_w_of : forall wbits t fed, m2_open wbits t fed ->
  exists hdr its slid Ins toks, m2_open_w wbits t fed hdr its slid Ins toks.
Proof. intros wbits t fed H. exact H. Qed.

(** ** 2. A walk's run appends its events *)

Lemma m2_open_w_after : forall wbits s fed hdr its slid Ins toks s' evs' slid' Ins' toks',
  m2_open_w wbits s fed hdr its slid Ins toks ->
  DsInvP (d_cfg s) (m1_wrap wbits) slid' Ins' toks' s' ->
  Forall (EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s'))) evs' ->
  Forall (fun ev => fe_last ev = 0) evs' ->
  EvChain evs' (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
               (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd) ->
  zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s) ->
  EvTile evs' (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s')) ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs' ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks ev)) evs' ->
  (* D3 (a) (mmap-port) *)
  Forall SpanOk evs' ->
  m1_side (d_cfg s) toks' (ins_view s') ->
  d_status s' = d_status s -> d_cfg s' = d_cfg s -> d_wrap s' = d_wrap s ->
  0 <= zs_availout (d_strm s') -> ins_ok s' ->
  m2_open_w wbits s' fed hdr (its ++ map SEv evs') slid' Ins' toks'.
Proof.
  intros wbits s fed hdr its slid Ins toks s' evs' slid' Ins' toks'
         (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Havo & Hsm)
         HI' HO' H0' HCh' Hdnx Hcons HT' HS' HW' HSp' Hside' Hst' Ecfg' Ewr' Havo' Hsm'.
  destruct Hdnx as (nd & Ednx).
  split; [exact Hh|]. split; [rewrite Hst'; exact Hst|]. split; [rewrite Ewr'; exact Hw|].
  split.
  { rewrite Ecfg', item_evs_app, item_evs_map. apply m1_evs_app.
    - rewrite Ednx. exact (m1_evs_ok_append _ _ _ _ _ Hev).
    - exact (m1_evs_new _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev) HO' HS' HW' HSp'). }
  split; [rewrite item_evs_app, item_evs_map; apply Forall_app; split; assumption|].
  split; [exact (EvChainI_app _ _ _ _ _ _ _ _ HC (chainS_items _ _ _ _ _ (evchain_S _ _ _ _ _ _ _ HCh')))|].
  split; [rewrite Ednx; exact (ittile_app _ _ _ _ _ _ (ittile_ext _ _ _ _ _ HT) (ittile_map _ _ _ _ HT'))|].
  split; [rewrite Ecfg'; exact HI'|].
  split; [rewrite Hcons; exact Hfed|].
  split; [rewrite Ecfg'; exact Hcfg|]. split; [rewrite Ecfg'; exact Hside'|]. exact (conj Havo' Hsm').
Qed.

(** ** 3. The markers' own writes *)

Lemma m2_open_w_align : forall wbits t fed hdr its slid Ins toks,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  m2_open_w wbits (setD_ts (tr_align (d_ts t)) t) fed hdr (its ++ [SAlign]) slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Havo & Hsm).
  rewrite (tr_align_set_bw (d_ts t)).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact Hev|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact H0|].
  split; [rewrite <- (tr_align_set_bw (d_ts t)); exact (chain_align _ _ _ _ HC)|].
  split; [exact (ittile_align _ _ _ _ HT)|].
  split; [exact (dsinvP_set_bw _ _ _ _ _ _ _ HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|].
  split; [rewrite ins_view_ts; exact (m1_side_set_bw _ _ _ _ Hside)|]. exact (conj Havo Hsm).
Qed.

Lemma m2_open_w_stored0 : forall wbits t fed hdr its slid Ins toks,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  m2_open_w wbits (setD_ts (tr_stored_block [] 0 0 (d_ts t)) t) fed hdr (its ++ [SStored0]) slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Havo & Hsm).
  rewrite (tr_stored0_set_bw (d_ts t)).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact Hev|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact H0|].
  split; [rewrite <- (tr_stored0_set_bw (d_ts t)); exact (chain_stored0 _ _ _ _ HC)|].
  split; [exact (ittile_stored0 _ _ _ _ HT)|].
  split; [exact (dsinvP_set_bw _ _ _ _ _ _ _ HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|].
  split; [rewrite ins_view_ts; exact (m1_side_set_bw _ _ _ _ Hside)|]. exact (conj Havo Hsm).
Qed.

Lemma m2_open_w_clear_hash : forall wbits t fed hdr its slid Ins toks,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  m2_open_w wbits (setD_ls (clear_hash (d_cfg t) (d_ls t)) t) fed hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Havo & Hsm).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|].
  split; [exact (pend_clear_hash _ _ _ _ _ _ HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|].
  split; [rewrite ins_view_clear_hash; exact Hside|]. exact (conj Havo Hsm).
Qed.

Lemma m2_open_w_full_reset : forall wbits t fed hdr its slid Ins,
  m2_open_w wbits t fed hdr its slid Ins [] ->
  ls_lookahead (d_ls t) = 0 -> ls_matchavail (d_ls t) = 0 ->
  ls_matchlen (d_ls t) < MIN_MATCH -> ls_blockstart (d_ls t) = ls_strstart (d_ls t) ->
  m2_open_w wbits (setD_ls (full_reset (d_cfg t) (d_ls t)) t) fed hdr its
            (slid + ls_strstart (d_ls t)) (fun _ => False) [].
Proof.
  intros wbits t fed hdr its slid Ins (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Havo & Hsm) Hla Hma Hml
         Hbs.
  pose proof (pend_full_reset _ _ _ _ _ HI Hla Hma) as HI'.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|].
  split.
  { cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash setL_head ls_blockstart].
    rewrite Z.add_0_r, <- Hbs. exact HT. }
  split; [exact (pend_of_dsinv _ _ _ _ _ _ HI')|].
  split; [exact Hfed|]. split; [exact Hcfg|]. split; [|split; [exact Havo | left; intros F; exfalso; apply F; reflexivity]].
  rewrite (ins_view_id (setD_ls (full_reset (d_cfg t) (d_ls t)) t) (full_reset_insert _ _)).
  destruct Hside as (Hs & Hf & _). split; [|split; [|constructor]].
  - intros E. destruct (Hs E) as (HTI & Hol & Hsl & Hfar & Hpend & Hsld).
    refine (conj HTI (conj Hol (conj Hsl (conj (Forall_nil _) (conj _ (conj _ (Forall_nil _))))))).
    + unfold FarPend. cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash setL_head
                           ls_matchlen]. intros E3. unfold MIN_MATCH in *. lia.
    + unfold SldInv. cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash setL_head
                          ls_blockstart]. intros Hb. lia.
  - intros E. destruct (Hf E) as (HB & HD & HS).
    split; [unfold BsFloor; cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash
                                  setL_head ls_blockstart]; intros Hb; lia|].
    split; [exact HD | exact HS].
Qed.
