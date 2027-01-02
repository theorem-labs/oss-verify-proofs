(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Inv — J2-M2's session invariant, DRAFT r0 (            ,           ), on        's M1Session r3

    M2's operations are M1's plus the flush markers (RtSession's [m2_op]: Z_PARTIAL_FLUSH, Z_SYNC_FLUSH,
    Z_FULL_FLUSH, Z_BLOCK).  A marker call changes two things M1's states cannot say:
    - it writes output that is not a flush event: Z_PARTIAL_FLUSH tr_align's static END_BLOCK, Z_SYNC_FLUSH /
      Z_FULL_FLUSH an empty stored block.  So the chain is M2Ledger's [EvChainI] over items
      ([SEv ev | SAlign | SStored0]), every per-event clause read on [item_evs];
    - it ends through RT's tail with [insert] parked (            's finding,       ).  So the walk invariant is
      M2Pend's [DsInvP] (DsInv at SwPend's [ins_view], plus [pend_ok]).
    M2's states: M1's [m1_init], [m1_fin], [m1_dead] as they are, and
    - [m2_open]: m1_open with the item chain and [DsInvP];
    - [m2_closing]: m1_closing with the item chain (the final block is the last item: a call after FINISH_STATE
      with a marker fails, so nothing follows it).
    [m1_open] and [m1_closing] are the special cases [its := map SEv evs] ([m2_open_of_m1], [m2_closing_of_m1]), so
    [m1_inv] implies [m2_inv] and M1's start gives M2's ([m2_start_of]).

    PROVED here: the inclusions, and [m2_face_of : M1_start -> M2_keep -> M1_end -> M2_face_SF0] (       's
    [sess_face_cls] at M2's invariant; the ended predicate is M1's: an ended state is framed, whatever the session
    wrote before).  OPEN: [M2_keep] (            's marker keep, and M1's two ops from an [m2_open] state whose
    insert is still parked: the first fill is SwPend's [fill_pend]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwTally Core.SwChain
  Core.SwInv Core.SwEv Core.SwStep Core.SwPend Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Ledger Core.J2M2.M2Pend
  Core.J2M2.M2Small.
Local Open Scope Z_scope.

(** ** 1. The two new states *)

Definition m2_open (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr its slid Ins toks,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ DsInvP (d_cfg t) (m1_wrap wbits) slid Ins toks t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg_ok (d_cfg t) /\ m1_side (d_cfg t) toks (ins_view t)
    (* r1 (                    item 5): room is never negative, so a Z_BLOCK call on the unread input is an M2 call
       ([M2_block_keep] from [M2_keep], M3Sf0.m2_block_of_keep) *)
    /\ 0 <= zs_availout (d_strm t)
    (* r2 (                 ,                       item 1: kept in M2's open state): parked inserts only sit
       beside a short lookahead (M2Small); it splits the walk at the first fill *)
    /\ ins_ok t.

Definition m2_closing (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr its evf,
    m1_hdr_ok wbits hdr
    /\ d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits
    /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = fed
    /\ zs_totalin (d_strm t) = zlen fed /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ m1_evs_ok wbits (d_cfg t) fed (item_evs its ++ [evf])
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its) /\ fe_last evf = 1
    /\ EvChainI (its ++ [SEv evf]) (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile fed (its ++ [SEv evf]) 0 (zlen fed)
    /\ bw_valid (ts_bw (d_ts t)) = 0
    /\ Forall (fun b => 0 <= b < 256) fed.

Definition m2_inv (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_wb_ok wbits
  /\ (m1_init wbits t fed \/ m2_open wbits t fed \/ m2_closing wbits t fed \/ m1_fin wbits t fed
      \/ m1_dead wbits t fed).

(** ** 2. M1's states are M2's *)

Lemma item_evs_app : forall a c, item_evs (a ++ c) = item_evs a ++ item_evs c.
Proof. induction a as [|[ev| | |d] r IH]; intros c; cbn [item_evs app]; rewrite ?IH; reflexivity. Qed.

Theorem m2_open_of_m1 : forall wbits t fed, m1_open wbits t fed -> 0 <= zs_availout (d_strm t) ->
  m2_open wbits t fed.
Proof.
  intros wbits t fed (hdr & evs & slid & Ins & toks & Hh & Hs & Hw & Hok & Hl & Hc & Ht & Hd & Hf & Hcfg & Hside) Ha.
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ Hd)) as H0.
  exists hdr, (map SEv evs), slid, Ins, toks.
  rewrite item_evs_map.
  refine (conj Hh (conj Hs (conj Hw (conj Hok (conj Hl (conj (chainS_items _ _ _ _ _ Hc) (conj (ittile_map _ _ _ _ Ht)
            (conj (pend_of_dsinv _ _ _ _ _ _ Hd) (conj Hf (conj Hcfg (conj _ (conj Ha _)))))))))))).
  - rewrite (ins_view_id _ H0). exact Hside.
  - left. intros F. exfalso. exact (F H0).
Qed.

Theorem m2_closing_of_m1 : forall wbits t fed, m1_closing wbits t fed -> m2_closing wbits t fed.
Proof.
  intros wbits t fed (hdr & evs0 & evf & Hh & Hs & Hw & Hla & Hin & Hd & Hti & Hck & Hok & Hl0 & Hl1 & Hc & Ht
                      & Hv & Hb).
  exists hdr, (map SEv evs0), evf.
  rewrite item_evs_map.
  replace (map SEv evs0 ++ [SEv evf]) with (map SEv (evs0 ++ [evf])) by (rewrite map_app; reflexivity).
  refine (conj Hh (conj Hs (conj Hw (conj Hla (conj Hin (conj Hd (conj Hti (conj Hck (conj Hok (conj Hl0
            (conj Hl1 (conj _ (conj (ittile_map _ _ _ _ Ht) (conj Hv Hb)))))))))))))).
  exact (chainS_items _ _ _ _ _ Hc).
Qed.

Theorem m2_inv_of_m1 : forall wbits t fed, m1_inv wbits t fed -> 0 <= zs_availout (d_strm t) ->
  m2_inv wbits t fed.
Proof.
  intros wbits t fed (Hw & [H | [H | [H | [H | H]]]]) Ha; split; try exact Hw.
  - left. exact H.
  - right; left. exact (m2_open_of_m1 _ _ _ H Ha).
  - right; right; left. exact (m2_closing_of_m1 _ _ _ H).
  - right; right; right; left. exact H.
  - right; right; right; right. exact H.
Qed.

(** ** 3. M2's obligations and the face they give (class SF0, as M1's) *)

Definition M2_start : Prop := sess_start_cls m2_inv m1_sf0_b true.
Definition M2_keep : Prop := sess_keep m2_op m2_inv m1_ended.

Definition M2_face_SF0 : Prop := rt_sess_face_cls m1_sf0_b true m2_op.

(** deflateInit2's state has no room yet. *)
Lemma defl_new_avail : forall l m w ml st t0, defl_new l m w ml st = Some t0 -> zs_availout (d_strm t0) = 0.
Proof.
  intros l m w ml st t0 H. unfold defl_new in H.
  destruct (defl_init2 l m w ml st) as [g|]; [|discriminate H].
  injection H as <-. reflexivity.
Qed.

Theorem m2_start_of : M1_start -> M2_start.
Proof.
  intros Hs level wbits strategy t0 Hc Hw Hnew.
  apply (m2_inv_of_m1 _ _ _ (Hs level wbits strategy t0 Hc Hw Hnew)).
  rewrite (defl_new_avail _ _ _ _ _ _ Hnew). lia.
Qed.

Theorem m2_face_of : M1_start -> M2_keep -> M1_end -> M2_face_SF0.
Proof.
  intros Hs Hk He. exact (sess_face_cls m2_op m2_inv m1_ended m1_sf0_b true (m2_start_of Hs) Hk He).
Qed.
