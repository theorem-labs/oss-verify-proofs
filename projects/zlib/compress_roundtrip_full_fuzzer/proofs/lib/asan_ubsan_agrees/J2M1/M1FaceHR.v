(*         (J2-M1 rest classes,           ): M1's face for strategies Z_HUFFMAN_ONLY and Z_RLE at levels 1-9
   (M1ClsHR's classes), from the class kit (M1Kit) at             's S2 / S3 walks:
   - DsInvH / DsInvR through the frames: the frame operations never touch the window state, so the witness of the
     stale ins_h (and match_start) rides along;
   - dispatch at the class runs deflate_huff / deflate_rle;
   - the calls, from M1HuffCalls / M1RleCalls. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Frame M1End M1ClsHR M1Kit M1HuffCalls M1RleCalls.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. huff *)

Lemma disp_h : forall flush s, m1_cfg_x Z_HUFFMAN_ONLY (d_cfg s) -> dispatch flush s = deflate_huff flush s.
Proof.
  intros flush s (_ & Hlv & Hst & _). unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) ltac:(lia)), Hst.
  change (Z.eqb Z_HUFFMAN_ONLY Z_HUFFMAN_ONLY) with true. cbv iota. reflexivity.
Qed.

Lemma dsinvh_ncr : forall g wrap slid Ins toks t extra ao,
  DsInvH g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DsInvH g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao [h H] Hex. exists h.
  pose proof (dsinv_ncr _ _ _ _ _ _ extra ao H Hex) as H'. destruct t. exact H'.
Qed.

Lemma dsinvh_lf : forall g wrap slid Ins toks t f,
  DsInvH g wrap slid Ins toks t -> DsInvH g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f [h H]. exists h.
  pose proof (dsinv_lastflush _ _ _ _ _ _ f H) as H'. destruct t. exact H'.
Qed.

Lemma dsinvh_fp : forall g wrap slid Ins toks s,
  DsInvH g wrap slid Ins toks s -> DsInvH g wrap slid Ins toks (flush_pending s).
Proof.
  intros g wrap slid Ins toks s [h H]. exists h.
  rewrite flush_pending_ls, <- flush_pending_setls. exact (dsinv_flush_pending _ _ _ _ _ _ H).
Qed.

(** ** 0. D3 (a) (mmap-port): huff's kit invariant DIH (M1ClsHR) and the calls in the kit's shapes *)

Lemma dih_cfg : forall g wrap slid Ins toks s, DIH g wrap slid Ins toks s -> d_cfg s = g.
Proof. intros g wrap slid Ins toks s (H & _). exact (dsinvh_cfg _ _ _ _ _ _ H). Qed.

Lemma dih_wrap : forall g wrap slid Ins toks s, DIH g wrap slid Ins toks s -> d_wrap s = wrap.
Proof. intros g wrap slid Ins toks s (H & _). exact (dsinvh_wrap _ _ _ _ _ _ H). Qed.

Lemma dih_win : forall g wrap slid Ins toks s, DIH g wrap slid Ins toks s -> WinInv g slid (d_ls s) (d_strm s).
Proof. intros g wrap slid Ins toks s (H & _). exact (dsinvh_win _ _ _ _ _ _ H). Qed.

Lemma dih_of_dsinv : forall g wrap slid Ins s, DsInv g wrap slid Ins [] s -> DIH g wrap slid Ins [] s.
Proof. intros g wrap slid Ins s H. split; [exact (dsinvh_of_dsinv _ _ _ _ _ _ H) | constructor]. Qed.

Lemma dsinvr_of_dsinv0 : forall g wrap slid Ins s, DsInv g wrap slid Ins [] s -> DsInvR g wrap slid Ins [] s.
Proof. intros g wrap slid Ins s H. exact (dsinvr_of_dsinv _ _ _ _ _ _ H). Qed.

Lemma dih_ncr : forall g wrap slid Ins toks t extra ao,
  DIH g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DIH g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof. intros g wrap slid Ins toks t extra ao (H & Hl) Hex. exact (conj (dsinvh_ncr _ _ _ _ _ _ _ _ H Hex) Hl). Qed.

Lemma dih_lf : forall g wrap slid Ins toks t f,
  DIH g wrap slid Ins toks t -> DIH g wrap slid Ins toks (setD_lastflush f t).
Proof. intros g wrap slid Ins toks t f (H & Hl). exact (conj (dsinvh_lf _ _ _ _ _ _ _ H) Hl). Qed.

Lemma dih_fp : forall g wrap slid Ins toks s,
  DIH g wrap slid Ins toks s -> DIH g wrap slid Ins toks (flush_pending s).
Proof. intros g wrap slid Ins toks s (H & Hl). exact (conj (dsinvh_fp _ _ _ _ _ _ H) Hl). Qed.

Lemma huff_nf_k : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DIH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    deflate_huff Z_NO_FLUSH s = (NeedMore, s')
    /\ DIH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
    /\ 0 <= zs_availout (d_strm s')
    /\ (0 < dg_level g -> DfSnap (d_ts s) -> DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (WinOkTok (dg_max_dist g)) toks'
        /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
    /\ (0 < dg_level g -> Forall SpanOk evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg (HI & Hl) HB HD Ha.
  destruct (deflate_huff_nf g wbits hbits wrap slid Ins toks s Hg HI HB HD Ha)
    as (s' & evs & slid' & Ins' & toks' & E & HI' & HD' & HB' & HO & H0 & HCh & Hdnx & Hcons & HT & Ha' & HSn
        & HW & HL).
  destruct (HL Hl) as (Hl' & Hsp).
  exists s', evs, slid', Ins', toks'.
  split; [exact E|]. split; [exact (conj HI' Hl')|].
  split; [exact HD'|]. split; [exact HB'|]. split; [exact HO|]. split; [exact H0|]. split; [exact HCh|].
  split; [exact Hdnx|]. split; [exact Hcons|]. split; [exact HT|]. split; [exact Ha'|]. split; [exact HSn|].
  split; [exact HW | intros _; exact Hsp].
Qed.

Lemma huff_fin_k : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DIH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_huff Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ d_wrap s' = d_wrap s /\ d_cfg s' = d_cfg s
    /\ (0 < dg_level g -> Forall SpanOk evs)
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
            /\ DIH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg (HI & Hl) HB HD Ha.
  destruct (huff_call_fin g wbits hbits wrap slid Ins toks s Hg HI HB HD Ha)
    as (bs & s' & evs & E & HO & HCh & Hcons & Hdnx & Ewr & Ecfg & Hout).
  exists bs, s', evs.
  split; [exact E|]. split; [exact HO|]. split; [exact HCh|]. split; [exact Hcons|]. split; [exact Hdnx|].
  split; [exact Ewr|]. split; [exact Ecfg|].
  destruct Hout as [(evs0 & evf & Ee & H0 & Hl1 & HT & Hin & Hla & Hck & Hti & Hbs & HSn & HW & HL)
                   | (slid' & Ins' & toks' & Ebs & Eav & H0 & HI' & HD' & HB' & HT & HSn & HW & HL)].
  - split; [intros _; exact (HL Hl)|].
    left. exists evs0, evf. tauto.
  - destruct (HL Hl) as (Hl' & Hsp).
    split; [intros _; exact Hsp|].
    right. exists slid', Ins', toks'.
    split; [exact Ebs|]. split; [exact Eav|]. split; [exact H0|]. split; [exact (conj HI' Hl')|]. tauto.
Qed.

Lemma huff_fin_wk : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DIH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_huff Z_FINISH s = (bs, s')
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
            /\ DIH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg (HI & Hl) HB HD Ha.
  destruct (huff_call_fin g wbits hbits wrap slid Ins toks s Hg HI HB HD Ha)
    as (bs & s' & evs & E & HO & HCh & Hcons & Hdnx & Ewr & Ecfg & Hout).
  exists bs, s', evs.
  split; [exact E|]. split; [exact HO|]. split; [exact HCh|]. split; [exact Hcons|]. split; [exact Hdnx|].
  split; [exact Ewr|]. split; [exact Ecfg|].
  destruct Hout as [(evs0 & evf & Ee & H0 & Hl1 & HT & Hin & Hla & Hck & Hti & Hbs & HSn & HW & HL)
                   | (slid' & Ins' & toks' & Ebs & Eav & H0 & HI' & HD' & HB' & HT & HSn & HW & HL)].
  - left. exists evs0, evf. tauto.
  - destruct (HL Hl) as (Hl' & _).
    right. exists slid', Ins', toks'.
    split; [exact Ebs|]. split; [exact Eav|]. split; [exact H0|]. split; [exact (conj HI' Hl')|]. tauto.
Qed.

Lemma rle_fin_w : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvR g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_rle Z_FINISH s = (bs, s')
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
            /\ DsInvR g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HB HD Ha.
  destruct (rle_call_fin g wbits hbits wrap slid Ins toks s Hg HI HB HD Ha)
    as (bs & s' & evs & E & HO & HCh & Hcons & Hdnx & Ewr & Ecfg & _ & Hout).
  exists bs, s', evs. tauto.
Qed.

Theorem m1_keep_h : M1_keep_k DIH Z_HUFFMAN_ONLY.
Proof.
  apply (m1_keep_k DIH Z_HUFFMAN_ONLY deflate_huff).
  all: first [ exact disp_h | exact dih_cfg | exact dih_wrap | exact dih_win | exact dih_of_dsinv
             | exact dih_ncr | exact dih_lf | exact dih_fp | exact deflate_huff_status
             | exact huff_nf_k | exact huff_fin_k ].
Qed.

Theorem m1_face_h : M1_face_H.
Proof. exact (m1_face_k_of DIH Z_HUFFMAN_ONLY (m1_start_k DIH Z_HUFFMAN_ONLY) m1_keep_h m1_end). Qed.

(** ** 2. rle *)

Lemma disp_r : forall flush s, m1_cfg_x Z_RLE (d_cfg s) -> dispatch flush s = deflate_rle flush s.
Proof.
  intros flush s (_ & Hlv & Hst & _). unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) ltac:(lia)), Hst.
  change (Z.eqb Z_RLE Z_HUFFMAN_ONLY) with false. change (Z.eqb Z_RLE Z_RLE) with true. cbv iota. reflexivity.
Qed.

Lemma dsinvr_ncr : forall g wrap slid Ins toks t extra ao,
  DsInvR g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DsInvR g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao (h & m & H) Hex. exists h, m.
  pose proof (dsinv_ncr _ _ _ _ _ _ extra ao H Hex) as H'. destruct t. exact H'.
Qed.

Lemma dsinvr_lf : forall g wrap slid Ins toks t f,
  DsInvR g wrap slid Ins toks t -> DsInvR g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f (h & m & H). exists h, m.
  pose proof (dsinv_lastflush _ _ _ _ _ _ f H) as H'. destruct t. exact H'.
Qed.

Lemma dsinvr_fp : forall g wrap slid Ins toks s,
  DsInvR g wrap slid Ins toks s -> DsInvR g wrap slid Ins toks (flush_pending s).
Proof.
  intros g wrap slid Ins toks s (h & m & H). exists h, m.
  rewrite flush_pending_ls, <- flush_pending_setls_r. exact (dsinv_flush_pending _ _ _ _ _ _ H).
Qed.

Theorem m1_keep_r : M1_keep_k DsInvR Z_RLE.
Proof.
  apply (m1_keep_k DsInvR Z_RLE deflate_rle).
  all: first [ exact disp_r | exact dsinvr_cfg | exact dsinvr_wrap | exact dsinvr_win | exact dsinvr_of_dsinv0
             | exact dsinvr_ncr | exact dsinvr_lf | exact dsinvr_fp | exact deflate_rle_status
             | exact deflate_rle_nf | exact rle_call_fin ].
Qed.

Theorem m1_face_r : M1_face_R.
Proof. exact (m1_face_k_of DsInvR Z_RLE (m1_start_k DsInvR Z_RLE) m1_keep_r m1_end). Qed.
