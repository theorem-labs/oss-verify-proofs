(* unit-d (          ,                    ): CURF_HK, the srep cursor-frame law at hook_kind. ZdLawsU's
   srep_def_cur_frame_ok (fa) with the hook generalised: the same proof chain (zsrep_cur, srep_at_frame_gen,
   srep_def0_cur_frame_ok) restated over ZdRepU's `_hz` names, the bodies duplicated from ZdLawsU. compress2's loop
   refills avail_in / avail_out of its zc stream between deflate calls, and needs the law at HK_ZC.
   One premise beyond the fa text: the hook header is not negative (`0 <= hk_hdr hk`). grant_at_hz places the state
   struct and the arrays at blk_addr + hdr, so only then do they lie inside the blocks the agreement covers (fa:
   HOOK_HDR; zc: 0).
   r2 (            ,           , the srep_def r15 window's ripple, as unit-d's        item 5 lists it): dsk_wr's 6th
   conjunct (the z_stream's 112 bytes). srep_at_hz_frame_gen takes `wr_at psegs m' pv 112` and srep_def0_hz_cur_frame
   supplies it by ZdLawsU.wr_at_strm_cur, as r15's ZdLawsU does for srep_at_frame_gen / srep_def0_cur_frame_ok. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRepU ZdFrameU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the state struct and the arrays lie inside the blocks a non-negative header places them in *)
Lemma grant_in_hz : forall hdr L b ptr n x ids, 0 <= hdr -> grant_at_hz hdr L b ptr n -> In b ids -> ptr <= x < ptr + n ->
  LibRepP.fp_blks L ids x.
Proof.
  intros hdr L b ptr n x ids H0 (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|]. lia.
Qed.

Lemma sgrant_in_hz : forall hdr L ob ptr n x ids, 0 <= hdr -> sgrant_at_hz hdr L ob ptr n ->
  (forall b, ob = Some b -> In b ids) -> ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof. intros hdr L ob ptr n x ids H0 (b & E & G) Hin Hx. exact (grant_in_hz hdr L b ptr n x ids H0 G (Hin b E) Hx). Qed.

(** the z_stream's cells, across agreement outside the cursors, with the new cursor cells (ZdLawsU.zsrep_cur) *)
Lemma zsrep_hz_cur : forall za zf (m m' : mem) pv S z ni ai no ao, zsrep_hz za zf m pv S z ->
  (forall x, pv <= x < pv + 112 -> ~ ZdLawsU.cur_ivl pv x -> m' (wa x) = m (wa x)) -> ZdLawsU.zs_cur m' pv ni ai no ao ->
  zsrep_hz za zf m' pv S z.
Proof.
  intros za zf m m' pv S z ni ai no ao ZS AGS (N1 & N2 & N3 & N4). unfold zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no0 & ao0 & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 (off >= 36 \/ (12 <= off /\ off + Z.of_nat (cells_size cs) <= 24)) ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2 O3. eapply ZdLawsU.rw_cells_agree; [exact H|]. intros x Hx. apply AGS; [lia|].
    unfold ZdLawsU.cur_ivl. lia. }
  split; [apply T; [exact C1| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          first [ assumption | apply T; [exact D5| lia| cbn; lia| cbn; lia] ]|].
  exact R.
Qed.

(** srep_at_hz across agreement on the five blocks, given the z_stream in the new memory (ZdLawsU.srep_at_frame_gen) *)
Lemma srep_at_hz_frame_gen : forall za zf hdr (m m' : mem) L HA pv z ds S p gh, 0 <= hdr ->
  srep_at_hz za zf hdr m L HA pv z ds S p gh ->
  (forall a, LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  zsrep_hz za zf m' pv S z ->
  wr_at psegs m' pv 112 ->   (* r2: r15 *)
  srep_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh H0 SAt AG ZSm WZm.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  assert (AGT : forall x, S <= x < S + DS6u.ds6u_SIZE -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG. apply (grant_in_hz hdr L (ds_self_blk ds) S DS6u.ds6u_SIZE x); [exact H0| exact GS| |exact Hx].
    apply ZdLawsU.in_def_self. }
  assert (AGA : forall ob ptr n, sgrant_at_hz hdr L ob ptr n -> (forall b, ob = Some b -> In b (LibInvD.def_blks ds)) ->
                forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x)).
  { intros ob ptr n G Hin x Hx. apply AG. exact (sgrant_in_hz hdr L ob ptr n x _ H0 G Hin Hx). }
  assert (IW : forall b, ds_window_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (ZdLawsU.in_def_win ds b E)).
  assert (IP : forall b, ds_prev_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (ZdLawsU.in_def_prev ds b E)).
  assert (IH : forall b, ds_head_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (ZdLawsU.in_def_head ds b E)).
  assert (IB : forall b, ds_pending_buf_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (ZdLawsU.in_def_pend ds b E)).
  pose proof WRb as (WS & WW & WP & WH & WB & WZ).
  pose proof WS as (WS0 & WS1 & _). pose proof WW as (WW0 & WW1 & _). pose proof WP as (WP0 & WP1 & _).
  pose proof WH as (WH0 & WH1 & _). pose proof WB as (WB0 & WB1 & _).
  unfold srep_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZSm.
  - exact PSTRM.
  - exact S0.
  - exact S8.
  - exact SH.
  - exact GZ.
  - unfold DS6u.ds6u_scalars in *. unfold Segs6u.s6u_segs in *.
    apply (ZdLawsU.fields_agree_in m m' S _ _ DS6u.ds6u_SIZE SC);
      [exact DS6u.ds6u_layout_within | exact AGT | lia | unfold DS6u.ds6u_SIZE in *; lia].
  - unfold DS6u.ds6u_arrays, DSLayout.dsl_arrays in *. unfold Segs6u.s6u_segs in *.
    destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    repeat split; (eapply ZdLawsU.cells_agree_in; [eassumption | exact AGT | lia | unfold DS6u.ds6u_SIZE in *; lia | lia | lia
                                          | right; cbn; unfold DS6u.ds6u_SIZE in *; lia]).
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - unfold DS6u.ds6u_windowA in *. unfold Segs6u.s6u_segs in *.
    eapply ZdLawsU.cells_agree_in; [exact WA | exact (AGA _ _ _ GW IW) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_window ds)) 0); [left; lia| right; lia].
  - unfold DS6u.ds6u_prevA in *. unfold Segs6u.s6u_segs in *.
    eapply ZdLawsU.cells_agree_in; [exact PA | exact (AGA _ _ _ GP IP) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_prev ds)) 0); [left; lia| right; cbn; lia].
  - unfold DS6u.ds6u_headA in *. unfold Segs6u.s6u_segs in *.
    eapply ZdLawsU.cells_agree_in; [exact HD | exact (AGA _ _ _ GH IH) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_head ds)) 0); [left; lia| right; cbn; lia].
  - unfold DS6u.ds6u_pendA in *. unfold Segs6u.s6u_segs in *.
    eapply ZdLawsU.cells_agree_in; [exact PB | exact (AGA _ _ _ GB IB) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_pending_buf ds)) 0); [left; lia| right; lia].
  - exact BLK.
  - unfold dsk_wr. repeat match goal with |- _ /\ _ => split end.
    + eapply ZdLawsU.wr_at_agree; [exact WS | exact AGT].
    + eapply ZdLawsU.wr_at_agree; [exact WW | exact (AGA _ _ _ GW IW)].
    + eapply ZdLawsU.wr_at_agree; [exact WP | exact (AGA _ _ _ GP IP)].
    + eapply ZdLawsU.wr_at_agree; [exact WH | exact (AGA _ _ _ GH IH)].
    + eapply ZdLawsU.wr_at_agree; [exact WB | exact (AGA _ _ _ GB IB)].
    + rewrite PSTRM. exact WZm.
  - exact APt.
  - exact DIv.
Qed.

(** the exact form's cursor-frame law (ZdLawsU.srep_def0_cur_frame_ok) *)
Lemma srep_def0_hz_cur_frame : forall za zf hdr (m m' : mem) L HA pv z ds, 0 <= hdr ->
  srep_def0_hz za zf hdr m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZdLawsU.cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZdLawsU.zs_cur m' pv ni ai no ao) ->
  srep_def0_hz za zf hdr m' L HA pv z ds.
Proof.
  intros za zf hdr m m' L HA pv z ds H0 (S & p & gh & SAt) AG (ni & ai & no & ao & CUR). exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_hz_frame_gen za zf hdr m m' L HA pv z ds S p gh H0 SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (zsrep_hz_cur za zf m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. apply (ZdLawsU.wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(** the twin form's (ZdLawsU.srep_def_cur_frame_ok) *)
Theorem srep_def_hz_cur_frame_ok : forall za zf hdr (m m' : mem) L HA pv z ds, 0 <= hdr ->
  srep_def_hz za zf hdr m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZdLawsU.cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZdLawsU.zs_cur m' pv ni ai no ao) ->
  srep_def_hz za zf hdr m' L HA pv z ds.
Proof.
  intros za zf hdr m m' L HA pv z ds H0 (ds2 & DQ & S0 & R4) AG CUR. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_hz_cur_frame za zf hdr m m' L HA pv z ds2 H0 S0); [| exact CUR].
  rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

(** CURF_HK (                           , with the header premise) *)
Theorem curf_hk : forall (hk : hook_kind) (m m' : mem) L HA pv z ds, 0 <= hk_hdr hk ->
  srep_def_h hk m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZdLawsU.cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZdLawsU.zs_cur m' pv ni ai no ao) ->
  srep_def_h hk m' L HA pv z ds.
Proof. intros hk. exact (srep_def_hz_cur_frame_ok (hk_za hk) (hk_zf hk) (hk_hdr hk)). Qed.
