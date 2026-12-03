(*         (J2-M1,           ): an open state after one compression call, M1Session r4. The call's own facts (DsInv,
   events, ledgers, side invariant: M1Calls / M1SlowNF) extend the session's: events are appended (old ones read the
   longer input, new ones get M1Fold's decode facts from their tree          ), the chains and tiles compose. A
   need_more return is again [m1_open]; a final block makes [m1_closing] once deflate() sets FINISH_STATE. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRThread OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6O OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. A new event's decode facts, from its tree          *)

Lemma ev_dec_of : forall g wrap done ev,
  EvOk g wrap done ev -> 0 < dg_level g -> dg_sym_end g <= 49149 -> DfSnap (d_ts (fe_s ev)) ->
  ZR_SpanGuard ev /\ ZR_DynEntry (d_ts (fe_s ev)).
Proof.
  intros g wrap done ev HE Hlv Hse (HT & Ho & Hs).
  pose proof HT as (Hblc & Hblf & HdlL & HdlD & HdlBL).
  split.
  - apply (span_guard_holds g wrap done ev HE Hlv Hse Ho Hs Hblc); [| exact HdlL | exact HdlD].
    intros v Hv. apply Hblf. unfold BL_CODES. exact Hv.
  - apply treeinv_dynentry; [exact HT | | apply maxcd_all].
    intros i Hi. apply Hblf. unfold BL_CODES. exact Hi.
Qed.

(* D3 (a) (mmap-port): the stored-span guard from the walk's per-event span fact, at any memory level *)
Lemma ev_dec_of_sp : forall g wrap done ev,
  EvOk g wrap done ev -> 0 < dg_level g -> SpanOk ev -> DfSnap (d_ts (fe_s ev)) ->
  ZR_SpanGuard ev /\ ZR_DynEntry (d_ts (fe_s ev)).
Proof.
  intros g wrap done ev HE Hlv Hsp (HT & Ho & Hs).
  pose proof HT as (Hblc & Hblf & HdlL & HdlD & HdlBL).
  split.
  - intros Hb _. exact (Hsp Hb).
  - apply treeinv_dynentry; [exact HT | | apply maxcd_all].
    intros i Hi. apply Hblf. unfold BL_CODES. exact Hi.
Qed.

Lemma dg_frame_refl : forall g, dg_frame g g.
Proof. intros g. unfold dg_frame. repeat split. Qed.

Lemma m1_evs_new : forall wbits g done evs, m1_cfg_ok g -> dg_max_dist g <= 2 ^ m1_w wbits ->
  Forall (EvOk g (m1_wrap wbits) done) evs -> Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs ->
  (* D3 (a) (mmap-port) *)
  Forall SpanOk evs ->
  m1_evs_ok wbits g done evs.
Proof.
  intros wbits g done evs (Hgeo & Hlv & Hst & Hse) Hb HO HS HW HSpk.
  split; [exact Hb|].
  apply Forall_forall. intros ev Hin. cbv beta.
  pose proof (proj1 (Forall_forall _ _) HO ev Hin) as HE.
  pose proof (proj1 (Forall_forall _ _) HS ev Hin) as Hsn.
  pose proof (proj1 (Forall_forall _ _) HW ev Hin) as Hwn.
  pose proof HE as (Ecfg & _).
  pose proof (proj1 (Forall_forall _ _) HSpk ev Hin) as Hspn.
  destruct (ev_dec_of_sp g (m1_wrap wbits) done ev HE ltac:(lia) Hspn Hsn) as (HSp & HD).
  rewrite Ecfg. split; [exact HE|]. split; [apply dg_frame_refl|]. split; [lia|]. split; [exact HSp|].
  split; [exact HD | exact Hwn].
Qed.

(* D1b (mmap-port): EvSnapOk carries D2's window clause *)
Lemma evsnap_win : forall g evs, Forall (EvSnapOk g) evs ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs.
Proof.
  intros g evs H. eapply Forall_impl; [|exact H]. intros ev (_ & _ & _ & _ & _ & _ & Hw). exact Hw.
Qed.

Lemma evsnap_dfsnap : forall g evs, Forall (EvSnapOk g) evs -> Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs.
Proof.
  intros g evs H. eapply Forall_impl; [|exact H]. intros ev (HT & Ho & Hs & _). exact (conj HT (conj Ho Hs)).
Qed.

(** ** 2. Need_more: open again *)

Lemma m1_open_after : forall wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks',
  m1_hdr_ok wbits hdr -> d_status s = BUSY_STATE -> d_wrap s = m1_wrap wbits ->
  m1_evs_ok wbits (d_cfg s) (zs_done (d_strm s)) evs -> Forall (fun ev => fe_last ev = 0) evs ->
  EvChainS evs (mkBW hdr 0 0) [] (ts_bw (d_ts s)) (zs_out (d_strm s)) ->
  EvTile evs 0 (slid + ls_blockstart (d_ls s)) ->
  DsInv (d_cfg s) (m1_wrap wbits) slid Ins toks s ->
  zs_done (d_strm s) ++ zs_in (d_strm s) = fed ->
  m1_cfg_ok (d_cfg s) ->
  (* the call *)
  DsInv (d_cfg s) (m1_wrap wbits) slid' Ins' toks' s' ->
  Forall (EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s'))) evs' ->
  Forall (fun ev => fe_last ev = 0) evs' ->
  EvChain evs' (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
               (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd) ->
  zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s) ->
  EvTile evs' (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s')) ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs' ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks ev)) evs' ->
  Forall SpanOk evs' ->
  m1_side (d_cfg s) toks' s' ->
  d_status s' = d_status s ->
  m1_open wbits s' fed.
Proof.
  intros wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
         Hh Hst Hw Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' HS' HW' HSp' Hside' Hst'.
  pose proof (di_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (di_wrap _ _ _ _ _ _ HI') as Ewr'.
  destruct Hdnx as (nd & Ednx).
  exists hdr, (evs ++ evs'), slid', Ins', toks'.
  split; [exact Hh|]. split; [rewrite Hst'; exact Hst|]. split; [exact Ewr'|].
  split.
  { rewrite Ecfg'. apply m1_evs_app.
    - rewrite Ednx. exact (m1_evs_ok_append _ _ _ _ _ Hev).
    - exact (m1_evs_new _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev) HO' HS' HW' HSp'). }
  split; [apply Forall_app; split; assumption|].
  split; [exact (evchainS_app _ _ _ _ _ _ _ _ HC (evchain_S _ _ _ _ _ _ _ HCh'))|].
  split; [exact (evtile_app _ _ _ _ _ HT HT')|].
  split; [rewrite Ecfg'; exact HI'|].
  split; [rewrite Hcons; exact Hfed|].
  split; [rewrite Ecfg'; exact Hcfg | rewrite Ecfg'; exact Hside'].
Qed.

(** ** 3. A final block: closing *)

Lemma m1_closing_after : forall wbits s fed hdr evs slid Ins toks s' evs0 evf,
  m1_hdr_ok wbits hdr -> d_wrap s = m1_wrap wbits ->
  m1_evs_ok wbits (d_cfg s) (zs_done (d_strm s)) evs -> Forall (fun ev => fe_last ev = 0) evs ->
  EvChainS evs (mkBW hdr 0 0) [] (ts_bw (d_ts s)) (zs_out (d_strm s)) ->
  EvTile evs 0 (slid + ls_blockstart (d_ls s)) ->
  DsInv (d_cfg s) (m1_wrap wbits) slid Ins toks s ->
  zs_done (d_strm s) ++ zs_in (d_strm s) = fed ->
  m1_cfg_ok (d_cfg s) ->
  (* the call's final-block exit *)
  Forall (EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s'))) (evs0 ++ [evf]) ->
  EvChain (evs0 ++ [evf]) (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
          (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s) ->
  (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd) ->
  d_wrap s' = d_wrap s -> d_cfg s' = d_cfg s ->
  Forall (fun e => fe_last e = 0) evs0 -> fe_last evf = 1 ->
  EvTile (evs0 ++ [evf]) (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s'))) ->
  zs_in (d_strm s') = [] -> ls_lookahead (d_ls s') = 0 ->
  CkInv (m1_wrap wbits) (d_strm s') -> zs_totalin (d_strm s') = zlen (zs_done (d_strm s')) ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) (evs0 ++ [evf]) ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks ev)) (evs0 ++ [evf]) ->
  Forall SpanOk (evs0 ++ [evf]) ->
  m1_closing wbits (setD_status FINISH_STATE s') fed.
Proof.
  intros wbits s fed hdr evs slid Ins toks s' evs0 evf
         Hh Hw Hev H0 HC HT HI Hfed Hcfg HO' HCh' Hcons Hdnx Ewr' Ecfg' H0s Hl1 HT' Hin' Hla' Hck' Hti' HS' HW' HSp'.
  assert (Hdone : zs_done (d_strm s') = fed) by (rewrite <- Hfed, <- Hcons, Hin', app_nil_r; reflexivity).
  destruct Hdnx as (nd & Ednx).
  pose proof (wi_bytes _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hbd.
  pose proof (wi_inbytes _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hbi.
  exists hdr, (evs ++ evs0), evf.
  change (d_strm (setD_status FINISH_STATE s')) with (d_strm s').
  change (d_ls (setD_status FINISH_STATE s')) with (d_ls s').
  change (d_ts (setD_status FINISH_STATE s')) with (d_ts s').
  change (d_cfg (setD_status FINISH_STATE s')) with (d_cfg s').
  change (d_wrap (setD_status FINISH_STATE s')) with (d_wrap s').
  change (d_status (setD_status FINISH_STATE s')) with FINISH_STATE.
  split; [exact Hh|]. split; [reflexivity|]. split; [rewrite Ewr'; exact Hw|].
  split; [exact Hla'|]. split; [exact Hin'|]. split; [exact Hdone|].
  split; [rewrite Hti', Hdone; reflexivity|]. split; [exact Hck'|].
  split.
  { rewrite Ecfg', <- Hdone, <- app_assoc. apply m1_evs_app.
    - rewrite Ednx. exact (m1_evs_ok_append _ _ _ _ _ Hev).
    - exact (m1_evs_new _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev) HO' HS' HW' HSp'). }
  split; [apply Forall_app; split; assumption|]. split; [exact Hl1|].
  split; [rewrite <- app_assoc; exact (evchainS_app _ _ _ _ _ _ _ _ HC (evchain_S _ _ _ _ _ _ _ HCh'))|].
  split; [rewrite <- app_assoc, <- Hdone; exact (evtile_app _ _ _ _ _ HT HT')|].
  split.
  { destruct (evchain_snoc_last _ _ _ _ _ _ _ _ HCh') as (Ebw & _ & _). rewrite Ebw, Hl1.
    apply flush_block_only_last_valid.
    pose proof (proj1 (Forall_forall _ _) HO' evf ltac:(apply in_or_app; right; left; reflexivity)) as (Ec & _).
    rewrite Ec. destruct Hcfg as (_ & Hlv & _). lia. }
  rewrite <- Hfed. apply Forall_app. split; assumption.
Qed.
