(*              (Part D A-lib,           ): LibRepU's laws for the deflate representation ZdRepU.srep_def:
   - srep_def_frame (LibRepU's Hypothesis): memory that agrees on the z_stream and the five blocks keeps srep_def;
   - srep_def_map: a block map that agrees on the stream's ids keeps it;
   - srep_def_cur / srep_def_cur_frame (                   , unit-d's LibRepU revision): the four cursor cells, and
     the frame law with the cursor bytes carved out and new cursor cells given.
   Every part of srep_def reads memory inside the z_stream or one of the five blocks; that is what the proofs check.
   r11 (E2a): the laws are proved for r10's exact form (now ZdRepU.srep_def0, theorems srep_def0_frame_ok etc.) and
   carried to the twin form srep_def through the twin's block ids (ZdTwinU). The srep_def laws' statements are unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRepU ZdFrameU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** agreement inside a range keeps the cell facts *)

Lemma wr_at_agree : forall (m m' : mem) A n, wr_at psegs m A n ->
  (forall x, A <= x < A + n -> m' (wa x) = m (wa x)) -> wr_at psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) AG. split; [lia|]. split; [lia|]. intros i Hi.
  pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (A + i)) by lia. exact W.
Qed.

Lemma rw_cells_agree : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - eapply LibRepP.bytes_at_agree; [exact Hb|]. intros x Hx. apply AG. rewrite cells_bytes_length in Hx by exact Hwf. lia.
  - eapply wr_at_agree; [exact Hw| exact AG].
Qed.

Lemma cell_agree : forall (m m' : mem) a w v, MemRel.cell psegs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' a w v.
Proof.
  intros m m' a w v C AG A0 A1.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  change (Z_to_bv 64 a) with (wa a) in *.
  assert (LEN : length (Z_to_le_bytes w v) = w) by apply length_Z_to_le_bytes.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes w v) a A0 ltac:(rewrite LEN; lia) ltac:(rewrite LEN; exact C)) as B.
  assert (B' : bytes_at psegs m' a (Z_to_le_bytes w v)).
  { eapply LibRepP.bytes_at_agree; [exact B|]. intros x Hx. apply AG. rewrite LEN in Hx. lia. }
  pose proof (bytes_at_ov_read psegs m' a (Z_to_le_bytes w v) 0 w B' ltac:(rewrite LEN; lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all2 in R; [exact R|]. rewrite ?skipn_O, LEN. lia.
Qed.

Lemma cells_agree_in : forall (m m' : mem) P stride w n f lo len,
  MemRel.cells psegs m P stride w n f -> (forall x, lo <= x < lo + len -> m' (wa x) = m (wa x)) ->
  0 <= lo -> lo + len <= 2^64 -> 0 <= stride -> lo <= P -> (n <= 0 \/ P + stride * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells psegs m' P stride w n f.
Proof.
  intros m m' P stride w n f lo len C AG L0 L1 St LP LE i Hi.
  assert (Pi : lo <= P + stride * i) by nia.
  assert (Pe : P + stride * i + Z.of_nat w <= lo + len) by (destruct LE as [LE|LE]; [lia| nia]).
  apply (cell_agree m m' _ w _ (C i Hi)); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma fields_agree_in : forall (m m' : mem) A L vs size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> m' (wa x) = m (wa x)) -> 0 <= A -> A + size <= 2^64 ->
  MemRel.fields psegs m' A L vs.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros vs size HF HL AG A0 A1.
  - destruct vs; [exact I| destruct HF].
  - destruct vs as [|v vs]; [destruct HF|]. destruct HF as [C HF].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs size HF HL' AG A0 A1)].
    apply (cell_agree m m' _ w v C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

(* ===================================================================== *)
(** ** the frame law *)

(** the state struct and the arrays lie inside the blocks dsk_blocks names *)
Lemma grant_in : forall L b ptr n x ids, grant_at L b ptr n -> In b ids -> ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof.
  intros L b ptr n x ids (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|].
  unfold HookU.HOOK_HDR in E. lia.
Qed.

Lemma sgrant_in : forall L ob ptr n x ids, sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b ids) ->
  ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof. intros L ob ptr n x ids (b & E & G) Hin Hx. exact (grant_in L b ptr n x ids G (Hin b E) Hx). Qed.

(** the five ids are in def_blks *)
Lemma in_def_self : forall ds, In (ds_self_blk ds) (LibInvD.def_blks ds).
Proof. intros ds. unfold LibInvD.def_blks. left. reflexivity. Qed.
Lemma in_def_win : forall ds b, ds_window_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof. intros ds b E. unfold LibInvD.def_blks. rewrite E. cbn [LibInvD.oblk app]. right. left. reflexivity. Qed.
Lemma in_def_prev : forall ds b, ds_prev_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. cbn [LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_head : forall ds b, ds_head_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right.
  cbn [LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_pend : forall ds b, ds_pending_buf_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
  cbn [LibInvD.oblk app]. left. reflexivity.
Qed.

(** the z_stream's cells, across agreement on it *)
Lemma zsrep_agree : forall (m m' : mem) pv S z, zsrep m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) -> zsrep m' pv S z.
Proof.
  intros m m' pv S z ZS AGS. unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

(** the four cursor cells (dsl.c stores them before a call), and the bytes they occupy: next_in [0, 8), avail_in
    [8, 12), next_out [24, 32), avail_out [32, 36) *)
Definition zs_cur (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 ao].
Definition cur_ivl (pv a : Z) : Prop := (pv <= a < pv + 12) \/ (pv + 24 <= a < pv + 36).

(** the z_stream's cells, across agreement outside the cursors, with the new cursor cells *)
Lemma zsrep_cur : forall (m m' : mem) pv S z ni ai no ao, zsrep m pv S z ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivl pv x -> m' (wa x) = m (wa x)) -> zs_cur m' pv ni ai no ao ->
  zsrep m' pv S z.
Proof.
  intros m m' pv S z ni ai no ao ZS AGS (N1 & N2 & N3 & N4). unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no0 & ao0 & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 (off >= 36 \/ (12 <= off /\ off + Z.of_nat (cells_size cs) <= 24)) ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2 O3. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS; [lia|].
    unfold cur_ivl. lia. }
  split; [apply T; [exact C1| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          first [ assumption | apply T; [exact D5| lia| cbn; lia| cbn; lia] ]|].
  exact R.
Qed.

(** srep_at across agreement on the five blocks, given the z_stream in the new memory *)
(** r15: the z_stream's 112 bytes stay writable when only its four cursor cells change and the new memory holds
    them (the padding is outside [cur_ivl]) *)
Lemma wr_at_strm_cur : forall (m m' : mem) pv ni ai no ao, wr_at psegs m pv 112 ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivl pv x -> m' (wa x) = m (wa x)) ->
  zs_cur m' pv ni ai no ao -> wr_at psegs m' pv 112.
Proof.
  intros m m' pv ni ai no ao (H0 & H1 & H) AG (C1 & C2 & C3 & C4).
  destruct C1 as [_ (_ & _ & W1)]. destruct C2 as [_ (_ & _ & W2)].
  destruct C3 as [_ (_ & _ & W3)]. destruct C4 as [_ (_ & _ & W4)].
  cbn [cells_size csize Nat.add] in W1, W2, W3, W4.
  split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (KEEP : ~ cur_ivl pv (pv + i) -> wview psegs m' (wa (pv + i)) <> None).
  { intros Hc. pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (pv + i)) by first [exact Hc | clear - Hi; lia]. exact W. }
  destruct (Z_lt_le_dec i 8) as [L1|L1].
  { specialize (W1 i ltac:(lia)). replace (pv + 0 + i) with (pv + i) in W1 by lia. exact W1. }
  destruct (Z_lt_le_dec i 12) as [L2|L2].
  { specialize (W2 (i - 8) ltac:(lia)). replace (pv + 8 + (i - 8)) with (pv + i) in W2 by lia. exact W2. }
  destruct (Z_lt_le_dec i 24) as [L3|L3]; [apply KEEP; unfold cur_ivl; clear - L2 L3; lia|].
  destruct (Z_lt_le_dec i 32) as [L4|L4].
  { specialize (W3 (i - 24) ltac:(lia)). replace (pv + 24 + (i - 24)) with (pv + i) in W3 by lia. exact W3. }
  destruct (Z_lt_le_dec i 36) as [L5|L5].
  { specialize (W4 (i - 32) ltac:(lia)). replace (pv + 32 + (i - 32)) with (pv + i) in W4 by lia. exact W4. }
  apply KEEP. unfold cur_ivl. clear - L5. lia.
Qed.

Lemma srep_at_frame_gen : forall (m m' : mem) L HA pv z ds S p gh,
  srep_at m L HA pv z ds S p gh ->
  (forall a, LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  zsrep m' pv S z ->
  wr_at psegs m' pv 112 ->   (* r15 *)
  srep_at m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh SAt AG ZSm WZm.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  assert (AGT : forall x, S <= x < S + DS6u.ds6u_SIZE -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG. apply (grant_in L (ds_self_blk ds) S DS6u.ds6u_SIZE x); [exact GS| |exact Hx].
    apply in_def_self. }
  assert (AGA : forall ob ptr n, sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b (LibInvD.def_blks ds)) ->
                forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x)).
  { intros ob ptr n G Hin x Hx. apply AG. exact (sgrant_in L ob ptr n x _ G Hin Hx). }
  assert (IW : forall b, ds_window_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (in_def_win ds b E)).
  assert (IP : forall b, ds_prev_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (in_def_prev ds b E)).
  assert (IH : forall b, ds_head_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (in_def_head ds b E)).
  assert (IB : forall b, ds_pending_buf_blk ds = Some b -> In b (LibInvD.def_blks ds))
    by (intros b E; exact (in_def_pend ds b E)).
  pose proof WRb as (WS & WW & WP & WH & WB & WZ).
  pose proof WS as (WS0 & WS1 & _). pose proof WW as (WW0 & WW1 & _). pose proof WP as (WP0 & WP1 & _).
  pose proof WH as (WH0 & WH1 & _). pose proof WB as (WB0 & WB1 & _).
  unfold srep_at, srep_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZSm.
  - exact PSTRM.
  - exact S0.
  - exact S8.
  - exact SH.
  - exact GZ.
  - unfold DS6u.ds6u_scalars in *. unfold Segs6u.s6u_segs in *.
    apply (fields_agree_in m m' S _ _ DS6u.ds6u_SIZE SC); [exact DS6u.ds6u_layout_within | exact AGT | lia | unfold DS6u.ds6u_SIZE in *; lia].
  - unfold DS6u.ds6u_arrays, DSLayout.dsl_arrays in *. unfold Segs6u.s6u_segs in *.
    destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    repeat split; (eapply cells_agree_in; [eassumption | exact AGT | lia | unfold DS6u.ds6u_SIZE in *; lia | lia | lia
                                          | right; cbn; unfold DS6u.ds6u_SIZE in *; lia]).
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - unfold DS6u.ds6u_windowA in *. unfold Segs6u.s6u_segs in *.
    eapply cells_agree_in; [exact WA | exact (AGA _ _ _ GW IW) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_window ds)) 0); [left; lia| right; lia].
  - unfold DS6u.ds6u_prevA in *. unfold Segs6u.s6u_segs in *.
    eapply cells_agree_in; [exact PA | exact (AGA _ _ _ GP IP) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_prev ds)) 0); [left; lia| right; cbn; lia].
  - unfold DS6u.ds6u_headA in *. unfold Segs6u.s6u_segs in *.
    eapply cells_agree_in; [exact HD | exact (AGA _ _ _ GH IH) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_head ds)) 0); [left; lia| right; cbn; lia].
  - unfold DS6u.ds6u_pendA in *. unfold Segs6u.s6u_segs in *.
    eapply cells_agree_in; [exact PB | exact (AGA _ _ _ GB IB) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_pending_buf ds)) 0); [left; lia| right; lia].
  - exact BLK.
  - unfold dsk_wr. repeat match goal with |- _ /\ _ => split end.
    + eapply wr_at_agree; [exact WS | exact AGT].
    + eapply wr_at_agree; [exact WW | exact (AGA _ _ _ GW IW)].
    + eapply wr_at_agree; [exact WP | exact (AGA _ _ _ GP IP)].
    + eapply wr_at_agree; [exact WH | exact (AGA _ _ _ GH IH)].
    + eapply wr_at_agree; [exact WB | exact (AGA _ _ _ GB IB)].
    + rewrite PSTRM. exact WZm.
  - exact APt.
  - exact DIv.
Qed.

(** LibRepU's srep_def_frame, for r10's exact form (r11: srep_def0) *)
Theorem srep_def0_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG. exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. eapply wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(** the cursor law (                   ): a live stream's four cursor cells *)
Theorem srep_def0_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds -> exists ni ai no ao : word, zs_cur m pv ni ai no ao.
Proof.
  intros m L HA pv z ds (S & p & gh & ZS & _). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
Qed.

(** and its frame law: agreement on the z_stream but its cursor bytes and on the five blocks, plus cursor cells in the new
    memory *)
Theorem srep_def0_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, zs_cur m' pv ni ai no ao) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG (ni & ai & no & ao & CUR). exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (zsrep_cur m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. apply (wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(* ===================================================================== *)
(** ** the id-map law *)

Theorem srep_def0_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def0 m L HA pv z ds -> (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_def0 m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (S & p & gh & SAt) EQ. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct BLK as ((blk & LB & E1 & R1) & (bw & EW & GW) & (bp & EP & GP) & (bh & EH & GH) & (bb & EB & GB) & BO).
  assert (MV : forall b ptr n, In b (LibInvD.def_blks ds) -> grant_at L b ptr n -> grant_at L' b ptr n).
  { intros b ptr n Hin (blk' & LB' & E' & R'). exists blk'. rewrite (EQ b Hin). exact (conj LB' (conj E' R')). }
  unfold srep_at, srep_at_hz. repeat match goal with |- _ /\ _ => split end; try assumption.
  unfold dsk_blocks, dsk_blocks_hz. repeat match goal with |- _ /\ _ => split end.
  - apply MV; [apply in_def_self|]. exists blk. exact (conj LB (conj E1 R1)).
  - exists bw. split; [exact EW|]. apply MV; [exact (in_def_win ds bw EW)| exact GW].
  - exists bp. split; [exact EP|]. apply MV; [exact (in_def_prev ds bp EP)| exact GP].
  - exists bh. split; [exact EH|]. apply MV; [exact (in_def_head ds bh EH)| exact GH].
  - exists bb. split; [exact EB|]. apply MV; [exact (in_def_pend ds bb EB)| exact GB].
  - (* r14b *) intros b blk' Hin Lb. rewrite (EQ b Hin) in Lb. exact (BO b blk' Hin Lb).
Qed.

(* ===================================================================== *)
(** ** r11: the same laws for srep_def's twin form. The twin has the model state's block ids (ZdTwinU.DEQs_def_blks),
    so each law is its srep_def0 version at the twin. *)

Theorem srep_def_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_frame_ok m m' L HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

Theorem srep_def_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def m L HA pv z ds -> exists ni ai no ao : word, zs_cur m pv ni ai no ao.
Proof. intros m L HA pv z ds (ds2 & _ & S0 & _). exact (srep_def0_cur_ok m L HA pv z ds2 S0). Qed.

Theorem srep_def_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, zs_cur m' pv ni ai no ao) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG CUR. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_cur_frame_ok m m' L HA pv z ds2 S0); [| exact CUR]. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

Theorem srep_def_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def m L HA pv z ds -> (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (ds2 & DQ & S0 & R4) EQ. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_map_ok m L L' HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact EQ.
Qed.
