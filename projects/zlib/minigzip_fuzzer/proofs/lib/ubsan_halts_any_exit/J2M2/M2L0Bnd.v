(** * J2M2.M2L0Bnd — the level-0 open state at a block boundary, and back: both directions of M3's boundary form
      at level 0, without M3's own RT facts (pc-inflate, 2026-11-03, J2-M2 level 0)

    [m3_bnd0] is             's [J2M3.M3Bnd.m3_bnd] r1 (7b98e192) with its last conjunct [m3_rt t] dropped, the rest
    word for word, so this file needs neither M3Bnd nor the RtParams files.  [m3_bnd t <-> m3_bnd0 t /\ m3_rt t]
    is a reshuffle on M3's side.
    - [bnd0_of_open0]: the open state at a boundary (no input left, strstart = block_start) is [m3_bnd0]: at the
      boundary [l0_view] is [ins_view (park_view _)] ([l0_view_bnd]);
    - [open0_of_bnd0]: [m3_bnd0] at a level-0 configuration (with the configuration constants M3 carries, a
      well-formed writer, and the parked-slide counter in range) is the open state. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut BwStream Trees Deflate DeflateParams CresChain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  ZRepro DeclIface SwWin SwTally SwChain SwInv SwEv SwStep SwPend DfArm RtSession.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1L0Session.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2L0Session M2L0View.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition m3_bnd0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr its slid Ins,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (ins_view (park_view t))
    /\ pend_ok Ins t
    /\ zs_in (d_strm t) = [] /\ ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)
    /\ zs_done (d_strm t) = fed
    /\ GeomOk2 (d_cfg t) 15 15 /\ dg_sym_end (d_cfg t) = 49149
    /\ DfSnap (d_ts t)
    /\ 0 <= zs_availout (d_strm t).

Theorem bnd0_of_open0 : forall wbits t fed, m2_open0 wbits t fed ->
  zs_in (d_strm t) = [] -> ls_strstart (d_ls t) = ls_blockstart (d_ls t) -> m3_bnd0 wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg
                      & Hv & Hsnap & Hao & Hm) Hin Hss.
  exists hdr, its, slid, Ins.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [rewrite <- (l0_view_bnd t Hss); exact HD|].
  split; [exact HP|]. split; [exact Hin|]. split; [exact Hla|]. split; [exact Hss|].
  split; [rewrite <- Hfed, Hin, app_nil_r; reflexivity|].
  destruct Hcfg as (Hg & _ & _ & Hse & _).
  split; [exact Hg|]. split; [exact Hse|]. split; [exact Hsnap | exact Hao].
Qed.

Theorem open0_of_bnd0 : forall wbits t fed, m3_bnd0 wbits t fed ->
  dg_level (d_cfg t) = 0 -> dg_pending_buf_size (d_cfg t) = 65536 -> dg_w_bits (d_cfg t) = 15 ->
  bw_wf (ts_bw (d_ts t)) -> 0 <= ts_matches (d_ts t) <= 2 -> m2_open0 wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hin & Hla & Hss & Hdn
                      & Hg & Hse & Hsnap & Hao) Hlv Hpbs Hwb Hwf Hm.
  rewrite <- (l0_view_bnd t Hss) in HD.
  destruct (dsv_parts _ _ _ _ _ Hlv HD) as (_ & _ & Hwin & _).
  exists hdr, its, slid, Ins.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact HD|]. split; [exact HP|].
  split; [rewrite Hss; pose proof (wi_ss _ _ _ _ Hwin); rewrite Hss in *; lia|].
  split; [exact Hla|]. split; [rewrite Hin, app_nil_r; exact Hdn|].
  split; [split; [exact Hg|]; split; [exact Hlv|]; split; [exact Hpbs|]; split; [exact Hse | exact Hwb]|].
  split; [exact Hwf|]. split; [exact Hsnap|]. split; [exact Hao | exact Hm].
Qed.
