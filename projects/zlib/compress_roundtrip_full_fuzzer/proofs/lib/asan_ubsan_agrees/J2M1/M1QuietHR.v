(** * J2M1.M1QuietHR — the quiet Z_FINISH call at huff and rle (levels 1-9), and the session form over every class
      (       ,           ;        's        item 4(b))

    One proof over M1Kit's class kit (the walk's invariant [DI], strategy [X], function [fn], and the kit's facts
    K_disp / K_of / K_ncr / K_lf / K_fp / K_fin), instantiated at             's huff and rle walks as M1FaceHR does.
    [m1_quiet_all]: every configuration, given level 0's piece (deflate_stored; a premise here). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Frame M1Calls M1Run M1Hdr M1Keep M1Keep3 M1Start M1ClsHR M1Kit M1HuffCalls M1RleCalls M1FaceHR
  M1Quiet.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The class kit *)

Section QK.
Variable DI : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable fn : Z -> DSt -> BlockState * DSt.

Hypothesis K_disp : forall flush s, m1_cfg_x X (d_cfg s) -> dispatch flush s = fn flush s.
(* D3 (a) (mmap-port): at the empty queue, as its uses read it (the init state's) *)
Hypothesis K_of : forall g wrap slid Ins s, DsInv g wrap slid Ins [] s -> DI g wrap slid Ins [] s.
Hypothesis K_ncr : forall g wrap slid Ins toks t extra ao,
  DI g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DI g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Hypothesis K_lf : forall g wrap slid Ins toks t f,
  DI g wrap slid Ins toks t -> DI g wrap slid Ins toks (setD_lastflush f t).
Hypothesis K_fp : forall g wrap slid Ins toks s,
  DI g wrap slid Ins toks s -> DI g wrap slid Ins toks (flush_pending s).
Hypothesis K_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DI g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    fn Z_FINISH s = (bs, s')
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
            /\ DI g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).

Lemma dispok_k : forall g wrap slid Ins toks x, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> DI g wrap slid Ins toks x ->
  m1_cfg_x X (d_cfg x) -> m1_side_x g x -> 0 <= zs_availout (d_strm x) -> DispOk x.
Proof.
  intros g wrap slid Ins toks x Hg HI Hcfg (HB & HD & _) Ha bs sa E.
  rewrite (K_disp Z_FINISH x Hcfg) in E.
  destruct (K_fin g _ _ wrap slid Ins toks x Hg HI HB HD Ha)
    as (bs' & s' & evs & Efn & _ & _ & _ & _ & _ & _ & Hout).
  rewrite Efn in E. injection E as <- <-.
  destruct Hout as [(evs0 & evf & _ & _ & _ & _ & _ & _ & _ & _ & Hbs & _) | (slid' & Ins' & toks' & Hn & Ha0 & _)].
  - destruct Hbs as [(-> & H0) | (-> & H1)].
    + split; [lia | intros _; exact H0].
    + split; [lia | intros [N|N]; discriminate N].
  - rewrite Hn. split; [lia | intros _; exact Ha0].
Qed.

Lemma open_dispok_k : forall wbits t fed extra ao, m1_open_k DI X wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  DispOk' (body_run_state (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))
  /\ DispOk' (body_run_state (flush_pending (setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)))).
Proof.
  intros wbits t fed extra ao
         (hdr & evs & slid & Ins & toks & Hh & Hs & Hw & Hev & Hl & HC & HT & HI & Hfed & Hcfg & Hside & Hwt) Hx Hao.
  set (x0 := setD_lastflush Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao)).
  pose proof Hcfg as (Hg & _).
  assert (HI0 : DI (d_cfg t) (m1_wrap wbits) slid Ins toks x0)
    by exact (K_lf _ _ _ _ _ _ Z_FINISH (K_ncr _ _ _ _ _ t extra ao HI Hx)).
  assert (HS0 : m1_side_x (d_cfg t) x0) by exact Hside.
  assert (Hst0 : d_status x0 = BUSY_STATE) by exact Hs.
  assert (Ha0 : 0 <= zs_availout (d_strm x0)) by (unfold x0; cbn; lia).
  destruct (flush_pending_frame x0) as (Els & Ecf1 & Ewr1 & Est1 & _).
  split.
  - rewrite body_run_state_id by (rewrite Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate). right.
    exact (dispok_k _ _ _ _ _ x0 Hg HI0 Hcfg HS0 Ha0).
  - rewrite body_run_state_id by (rewrite Est1, Hst0; unfold BUSY_STATE, INIT_STATE, GZIP_STATE; discriminate).
    right.
    apply (dispok_k _ _ _ _ _ _ Hg (K_fp _ _ _ _ _ _ HI0)).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_x_fp _ _ HS0).
    + exact (flush_pending_avo _ Ha0).
Qed.

Lemma init_dispok_k : forall wbits t fed extra ao, m1_wb_ok wbits -> m1_init_k X wbits t fed ->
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
  assert (HS0 : m1_side_x (d_cfg t) x0) by exact Hside.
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
    apply (dispok_k _ _ _ _ _ _ Hg (K_fp _ _ _ _ _ _ (K_of _ _ _ _ _ (dsinv_zlib_headerw _ _ _ _ _ HI0 Hdn0 Hss)))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_x_fp _ _ (side_x_zlib_headerw _ _ HS0 Hss)).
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
    apply (dispok_k _ _ _ _ _ _ Hg (K_of _ _ _ _ _ (dsinv_setstatus _ _ _ _ _ _ BUSY_STATE HI0))).
    + exact Hcfg.
    + exact (side_x_setstatus _ _ BUSY_STATE HS0).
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
    apply (dispok_k _ _ _ _ _ _ Hg (K_fp _ _ _ _ _ _ (K_of _ _ _ _ _ (dsinv_gzip_header _ _ _ _ _ HI0 Hdn0)))).
    + rewrite Ecf1. exact Hcfg.
    + exact (side_x_fp _ _ (side_x_gzip_header _ _ HS0)).
    + exact (flush_pending_avo (gzip_header x0) Ha0).
Qed.

Theorem m1_quiet_k : quiet_at (m1_inv_k DI X).
Proof using DI X fn K_disp K_of K_ncr K_lf K_fp K_fin. exact (quiet_inv (m1_init_k X) (m1_open_k DI X) init_dispok_k open_dispok_k). Qed.
End QK.

(** ** 2. huff and rle *)

Theorem m1_quiet_h_at : quiet_at m1_inv_h.
Proof.
  apply (m1_quiet_k DIH Z_HUFFMAN_ONLY deflate_huff).
  all: first [ exact disp_h | exact dih_of_dsinv | exact dih_ncr | exact dih_lf | exact dih_fp
             | exact huff_fin_wk ].
Qed.

Theorem m1_quiet_r_at : quiet_at m1_inv_r.
Proof.
  apply (m1_quiet_k DsInvR Z_RLE deflate_rle).
  all: first [ exact disp_r | exact dsinvr_of_dsinv0 | exact dsinvr_ncr | exact dsinvr_lf | exact dsinvr_fp
             | exact rle_fin_w ].
Qed.

Theorem m1_quiet_h : rt_sess_quiet_cls (m1_x_b Z_HUFFMAN_ONLY) true.
Proof.
  exact (sess_quiet_cls m1_inv_h m1_ended (m1_x_b Z_HUFFMAN_ONLY) true (m1_start_k DIH Z_HUFFMAN_ONLY) m1_keep_h
           m1_quiet_h_at).
Qed.

Theorem m1_quiet_r : rt_sess_quiet_cls (m1_x_b Z_RLE) true.
Proof.
  exact (sess_quiet_cls m1_inv_r m1_ended (m1_x_b Z_RLE) true (m1_start_k DsInvR Z_RLE) m1_keep_r m1_quiet_r_at).
Qed.

(** ** 3. Every configuration, given level 0's piece *)

Theorem m1_quiet_rest_of : rt_sess_quiet_cls m1_l0_b true -> rt_sess_quiet_cls m1_sf0_b false.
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
    + apply (m1_quiet_h level wbits strategy t0 ops codes t extra ao c t1); try assumption.
      unfold m1_x_b. rewrite Hl1, E2, Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec strategy Z_RLE) as [E3|E3].
      * apply (m1_quiet_r level wbits strategy t0 ops codes t extra ao c t1); try assumption.
        unfold m1_x_b. rewrite Hl1, E3, Z.eqb_refl. reflexivity.
      * exfalso. revert Hc. unfold Z_FILTERED, Z_FIXED in *. unfold Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec strategy 0); destruct (Z.eqb_spec strategy 1); destruct (Z.eqb_spec strategy 4);
          cbn [orb]; intros Hc; first [discriminate Hc | lia].
Qed.

Theorem m1_quiet_all : rt_sess_quiet_cls m1_l0_b true -> M1_quiet.
Proof.
  intros HL. exact (rt_sess_quiet_split m1_sf0_b m1_quiet_sf0 (m1_quiet_rest_of HL)).
Qed.
