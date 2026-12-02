(** * J2M2.M2Fin — a Z_FINISH call from M2's open state (J2-M2, RT side;             ,           )

    M1's Z_FINISH op from [m2_open] (inserts possibly parked):
    - the walk is M2Walk's ([slow_walk_ok] / [fast_walk_ok]: Z_FINISH is not Z_NO_FLUSH);
    - at the break, the tail at Z_FINISH runs at the view (it overwrites insert first: M2CallS'
      [ds_tail_ins_view]), so SwTail's [ds_tail_finish] gives the final event, and the state with FINISH_STATE is
      [m2_closing] ([m2_closing_after], [tail_fin_closing]);
    - FinishStarted answers Z_OK in [m2_closing]; FinishDone writes the trailer, which is        's
      [m2_trailer_fin] (asked       ), taken here as the premise [M2TrailerFin].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After M1Calls M1Run M1Close.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Small M2CallS M2CallF M2WalkS M2RunS
  M2Walk.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(**        's [m2_trailer_fin] (M1Close.m1_trailer_fin over items), as a premise until it lands. *)
(* D1 r7: the trailer at zlib / gzip (0 <= wbits), and raw's closing state, which is already fin (no trailer) *)
Definition M2TrailerFin : Prop :=
  (forall wbits t fed c t2, m1_wb_ok wbits -> 0 <= wbits -> m2_closing wbits t fed -> deflate_trailer t = DfRet c t2 ->
    m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed))
  /\ (forall wbits t fed, wbits < 0 -> m2_closing wbits t fed -> m1_fin wbits t fed).

Lemma m2_closing_lastflush : forall wbits t fed f, m2_closing wbits t fed -> m2_closing wbits (setD_lastflush f t) fed.
Proof. intros wbits t fed f H. exact H. Qed.

(** ** 1. The final event: closing *)

Lemma m2_closing_after : forall wbits s fed hdr its slid Ins toks s' evf,
  m2_open_w wbits s fed hdr its slid Ins toks ->
  EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s')) evf -> fe_last evf = 1 ->
  EvChain [evf] (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
          (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  zs_done (d_strm s') = zs_done (d_strm s) -> zs_in (d_strm s') = [] -> zs_in (d_strm s) = [] ->
  ls_lookahead (d_ls s') = 0 -> d_wrap s' = d_wrap s -> d_cfg s' = d_cfg s ->
  EvTile [evf] (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s'))) ->
  CkInv (m1_wrap wbits) (d_strm s') -> zs_totalin (d_strm s') = zlen (zs_done (d_strm s')) ->
  DfSnap (d_ts (fe_s evf)) ->
  Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks evf) ->
  SpanOk evf ->
  m2_closing wbits (setD_status FINISH_STATE s') fed.
Proof.
  intros wbits s fed hdr its slid Ins toks s' evf Hopen HEv Hl1 HCh Ednf Hin' Hin Hla' Ewr' Ecfg' HT' Hck' Hti' HSn
         HWv HSpv.
  destruct Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  assert (Hdone : zs_done (d_strm s') = fed) by (rewrite Ednf, <- Hfed, Hin, app_nil_r; reflexivity).
  pose proof (wi_bytes _ _ _ _ (di_win _ _ _ _ _ _ HIv)) as Hbd.
  pose proof (wi_inbytes _ _ _ _ (di_win _ _ _ _ _ _ HIv)) as Hbi.
  exists hdr, its, evf.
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
  { rewrite Ecfg', <- Hdone. apply m1_evs_app.
    - rewrite Ednf. exact Hev.
    - exact (m1_evs_new _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev)
               ltac:(constructor; [exact HEv | constructor]) ltac:(constructor; [exact HSn | constructor])
               ltac:(constructor; [exact HWv | constructor]) ltac:(constructor; [exact HSpv | constructor])). }
  split; [exact H0|]. split; [exact Hl1|].
  split; [exact (EvChainI_app _ _ _ _ _ _ _ _ HC (chainS_items _ _ _ _ _ (evchain_S _ _ _ _ _ _ _ HCh)))|].
  split; [rewrite <- Hdone; refine (ittile_app _ _ _ _ _ _ _ (ittile_map _ [evf] _ _ HT')); rewrite Ednf; exact HT|].
  split.
  { destruct (evchain_snoc_last [] evf _ _ _ _ _ _ HCh) as (Ebw & _ & _). rewrite Ebw, Hl1.
    apply flush_block_only_last_valid. destruct HEv as (Ec & _). rewrite Ec. destruct Hcfg as (_ & Hlv & _). lia. }
  rewrite <- Hfed. apply Forall_app. split; [exact Hbd | exact Hbi].
Qed.

(** ** 2. The tail at Z_FINISH from an open state with no lookahead and no input *)

Lemma tail_fin_closing : forall wbits s fed hdr its slid Ins toks,
  m2_open_w wbits s fed hdr its slid Ins toks -> ls_lookahead (d_ls s) = 0 -> zs_in (d_strm s) = [] ->
  ls_strstart (d_ls s) < 2 * dg_w_size (d_cfg s) ->
  exists bs s'',
    ds_tail Z_FINISH true true s = (bs, s'')
    /\ ( (bs = FinishStarted /\ zs_availout (d_strm s'') = 0)
         \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s'') /\ bw_out (ts_bw (d_ts s'')) = []) )
    /\ m2_closing wbits (setD_status FINISH_STATE s'') fed.
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen Hla Hin Hssw.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  rewrite <- (ds_tail_ins_view Z_FINISH true s).
  destruct (ds_tail_finish (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks (ins_view s) Hg HIv Hla Havo)
    as (ev & bs & s' & Etail & Hbs & HEvf & Hlastf & HChf & HTlf & Hcompf & Ednf & Einf & Etif & Havof & FKf
        & FWf & FCf & HZt & HSnapt & _ & Efs & HWf).
  exists bs, s'. split; [exact Etail|].
  split; [destruct Hbs as [Hb | (Hb1 & Hb2)];
          [left; exact Hb | right; exact (conj Hb1 (conj Hb2 (evchain_fin_drained [] ev _ _ _ _ _ _ HChf Havo Hb2)))]|].
  assert (HSn : DfSnap (d_ts (fe_s ev))).
  { destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf.
    - exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
    - destruct (proj1 (proj2 Hside) Ecf) as (_ & _ & HS0).
      exact (proj2 (HSnapt ltac:(lia) HS0)).
    - destruct (HZt ltac:(lia) (proj1 Hside Ecf)) as (_ & HEs).
      exact (Forall_inv (evsnap_dfsnap _ [ev] ltac:(constructor; [exact HEs | constructor]))). }
  pose proof (wi_totin _ _ _ _ (di_win _ _ _ _ _ _ HIv)) as Hti0.
  apply (m2_closing_after wbits s fed hdr its slid Ins toks s' ev Hopen HEvf Hlastf HChf Ednf
           ltac:(rewrite Einf; exact Hin) Hin ltac:(rewrite (ds_tail_fin_la _ _ _ _ _ Etail); exact Hla)
           ltac:(rewrite FWf; reflexivity) ltac:(rewrite FCf; reflexivity)).
  - rewrite Ednf. replace (zlen (zs_done (d_strm (ins_view s)))) with (slid + ls_strstart (d_ls (ins_view s)))
      by exact Hcompf.
    exact HTlf.
  - exact FKf.
  - rewrite Etif, Ednf. exact Hti0.
  - exact HSn.
  - exact (HWf (proj2 (proj2 Hside))).
  - apply (M2Tail.spanok_of_ss _ _ _ _ HEvf (g2_u16 _ _ _ Hg)). rewrite Efs, M2Tail.sw_tail_s2_ss.
    exact Hssw.
Qed.
