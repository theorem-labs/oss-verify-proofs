(** * J2M3.M3BndHR — the converse at the huff and rle classes: [m3_bnd] at a Huffman-only / RLE configuration is
             's open state [m2_open_h] / [m2_open_r] (J2M2/M2KitHR.v 8a94ea9f) (            , 2026-11-03)

    As [M3BndK.m2_open_of_m3_bnd] at SF0, given [ins_small] (which [m3_bnd] does not carry: after level 0 the parked
    inserts can be many,                         item 4).  DsInvH / DsInvR come from DsInv (DhPre.dsinvh_of_dsinv,
    DrPre.dsinvr_of_dsinv); the fast side facts from the boundary, [bd_of_inv] and [f2_lt3]; huff's own clause
    ([insert <> 0 -> lookahead = 0]) from lookahead 0.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm DhPre DrPre J2M1.M1Session J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv M2HRFill M2HRWalkH
  M2HRWalkR M2KitHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Sf0Pk M3Bnd M3BndK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsBs RtParamsMl.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** The facts both classes read, at a boundary off level 0. *)
Lemma bnd_side_lz : forall wbits t fed,
  m3_bnd wbits t fed -> dg_level (d_cfg t) <> 0 ->
  exists hdr its slid Ins,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (ins_view t) /\ pend_ok Ins t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ GeomOk2 (d_cfg t) 15 15 /\ dg_sym_end (d_cfg t) = 49149 /\ DfSnap (d_ts t)
    /\ BsFloor (d_cfg t) t /\ DfSide (d_ls t) /\ 0 <= zs_availout (d_strm t) /\ ls_lookahead (d_ls t) = 0.
Proof.
  intros wbits t fed
    (hdr & its & slid & Ins & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15
     & B16 & B17 & B18) L0.
  rewrite (park_view_lz t L0) in B8.
  destruct B18 as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct (f2_lt3 t Rpl Rml B11) as [P3 M3].
  pose proof (proj1 (bd_of_inv t Rbs B12)) as Ma0.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ B8)) as Ss0.
  destruct (iv_fields t) as (_ & I2 & _ & _ & _ & _).
  rewrite I2 in Ss0.
  exists hdr, its, slid, Ins.
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|].
  split; [exact B6|]. split; [exact B7|]. split; [exact B8|]. split; [exact B9|].
  split; [rewrite B10, app_nil_r; exact B13|].
  split; [exact B14|]. split; [exact B15|]. split; [exact B16|].
  split; [unfold BsFloor; intros Hn; lia|].
  split; [unfold DfSide; exact (conj Ma0 (conj P3 M3))|].
  split; [exact B17 | exact B11].
Qed.

Theorem m2_open_h_of_m3_bnd : forall wbits t fed,
  m3_bnd wbits t fed -> 1 <= dg_level (d_cfg t) <= 9 -> dg_strategy (d_cfg t) = Z_HUFFMAN_ONLY ->
  m2_open_h wbits t fed.
Proof.
  intros wbits t fed H Hlv Hst.
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  destruct (bnd_side_lz wbits t fed H L0)
    as (hdr & its & slid & Ins & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15
        & S16 & S17).
  unfold m2_open_h, m2_open_x. exists hdr, its, slid, Ins, [].
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
  split; [exact S6|]. split; [exact S7|].
  split.
  - unfold HSt, DsInvHP.
    split; [split; [exact (dsinvh_of_dsinv _ _ _ _ _ _ S8) | exact S9]|].
    split; [unfold ins_ok, ins_ok_l; right; exact S17|]. split; [exact S14|]. split; [exact S15|].
    split; [exact S16|].
    intros _. exact S17.
  - split; [exact S10|]. split; [|exact S13].
    unfold m1_cfg_x. exact (conj S11 (conj Hlv (conj Hst S12))).
Qed.

Theorem m2_open_r_of_m3_bnd : forall wbits t fed,
  m3_bnd wbits t fed -> 1 <= dg_level (d_cfg t) <= 9 -> dg_strategy (d_cfg t) = Z_RLE ->
  m2_open_r wbits t fed.
Proof.
  intros wbits t fed H Hlv Hst.
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  destruct (bnd_side_lz wbits t fed H L0)
    as (hdr & its & slid & Ins & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15
        & S16 & S17).
  unfold m2_open_r, m2_open_x. exists hdr, its, slid, Ins, [].
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
  split; [exact S6|]. split; [exact S7|].
  split.
  - unfold RSt, DsInvRP.
    split; [split; [exact (dsinvr_of_dsinv _ _ _ _ _ _ S8) | exact S9]|].
    split; [unfold ins_ok, ins_ok_l; right; exact S17|]. split; [exact S14|]. split; [exact S15|]. exact S16.
  - split; [exact S10|]. split; [|exact S13].
    unfold m1_cfg_x. exact (conj S11 (conj Hlv (conj Hst S12))).
Qed.
