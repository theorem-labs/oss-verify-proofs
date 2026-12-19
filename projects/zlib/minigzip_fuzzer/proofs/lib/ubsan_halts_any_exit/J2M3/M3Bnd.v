(** * J2M3.M3Bnd — the class-agnostic boundary form [m3_bnd] (            , 2026-11-03; my 02:42Z note item 3, TL
      05:04Z item 5,                            item 6)

    deflateParams changes the compression function or the strategy only at a block boundary (deflate.c:775: no input,
    strstart = block_start, lookahead 0) or at a fresh state (last_flush = -2).  M3 crosses configuration classes
    there, so every class's open state at a boundary is to imply ONE form, and the form at a configuration of a class
    is to imply that class's open state.  [m3_bnd] is that form.  It reads:
    - the stream, in M2's vocabulary: the header, BUSY_STATE, the item chain [EvChainI] (events, alignment and empty
      stored items; level 0's data-carrying stored item is to join M2Ledger, choice (B)), every event's own decode
      facts ([m1_evs_ok]) and no final event, the events tiling the consumed input;
    - the window and hash: [DsInv] at [ins_view (park_view t)] with no open token (pending inserts parked, stored
      mode's hash parked by [matches]), and [pend_ok];
    - the boundary: no input, lookahead 0, strstart = block_start;
    - the facts every class shares: the geometry ([GeomOk2 _ 15 15], memLevel 8's symbol buffer), the trees as a
      flush leaves them ([DfSnap]), room never negative;
    - the shared RT facts: F1 [rt_m0], F2 [rt_pl] / [ml_ok], [lf_ok], [bs_inv], [rt_ins].
    PROVED here: [m3_bnd_of_m2_open] (class SF0's open state at a boundary).  The class owners prove theirs (huff /
    rle:        , through dsinv_of_dsinv{h,r}_short; level 0: pc-inflate, (B)); the converse directions are M3's.

    r1 (2026-11-03 07:2xZ): the tiling clause is the item tiling [ItTile (zs_done (d_strm t)) its 0 _] of
                's M2Ledger r3 (d2ac0d48), as m2_open's (M2Inv r3 71393fe9), so stored data ([SStoredD]) takes up
    input positions too.  r0 read the events only ([EvTile (item_evs its)]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm J2M1.M1Session.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsLf RtParamsBs RtParamsIns
  RtParamsMl.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The form                                                              *)
(* ========================================================================== *)

Definition m3_rt (t : DSt) : Prop := rt_m0 t /\ rt_pl t /\ ml_ok t /\ lf_ok t /\ bs_inv t /\ rt_ins t.

Definition m3_bnd (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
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
    /\ 0 <= zs_availout (d_strm t)
    /\ m3_rt t.

(* ========================================================================== *)
(** ** 2. An empty open block holds no token                                    *)
(* ========================================================================== *)

Lemma copy_n_len : forall n d out, length (copy_n n d out) = (length out + n)%nat.
Proof.
  induction n as [|n IH]; intros d out; cbn [copy_n]; [lia|].
  rewrite IH, length_app. cbn [length]. lia.
Qed.

Lemma resolve_len : forall toks pre post, cEnc toks -> resolve pre toks = Some post ->
  (length pre + length toks <= length post)%nat.
Proof.
  induction toks as [|t r IH]; intros pre post He H; cbn [resolve] in H.
  - injection H as <-. cbn [length]. lia.
  - inversion He as [|? ? Ht Hr]; subst.
    destruct t as [b|len dist]; cbn [resolve_tok] in H.
    + pose proof (IH _ _ Hr H) as X. rewrite length_app in X. cbn [length] in X |- *. lia.
    + destruct ((1 <=? dist) && (dist <=? zlen pre)); [|discriminate H].
      pose proof (IH _ _ Hr H) as X. rewrite copy_n_len in X. cbn [length]. destruct Ht as [Hl _].
      unfold MIN_MATCH, MAX_MATCH in Hl. assert (1 <= Z.to_nat len)%nat by lia. lia.
Qed.

Lemma toks_nil_at_boundary : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s ->
  ls_strstart (d_ls s) - ls_blockstart (d_ls s) + ls_lookahead (d_ls s) = 0 ->
  toks = [] /\ ls_matchavail (d_ls s) = 0 /\ ls_lookahead (d_ls s) = 0
  /\ ls_strstart (d_ls s) = ls_blockstart (d_ls s).
Proof.
  intros g wrap slid Ins toks s H E.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ H)) as La.
  pose proof (di_bble _ _ _ _ _ _ H) as Bb.
  pose proof (di_ma _ _ _ _ _ _ H) as Ma.
  assert (Ema : ls_matchavail (d_ls s) = 0) by lia.
  assert (Ela : ls_lookahead (d_ls s) = 0) by lia.
  assert (Ess : ls_strstart (d_ls s) = ls_blockstart (d_ls s)) by lia.
  split; [|split; [exact Ema|split; [exact Ela|exact Ess]]].
  pose proof (di_res _ _ _ _ _ _ H) as R. rewrite Ema, Ess, Z.sub_0_r in R.
  pose proof (resolve_len _ _ _ (di_enc _ _ _ _ _ _ H) R) as L.
  destruct toks as [|t r]; [reflexivity|]. cbn [length] in L. lia.
Qed.

(* ========================================================================== *)
(** ** 3. Class SF0's open state at a boundary                                  *)
(* ========================================================================== *)

Lemma park_view_lz : forall t, dg_level (d_cfg t) <> 0 -> park_view t = t.
Proof. intros t H. unfold park_view. replace (Z.eqb (dg_level (d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; exact H). reflexivity. Qed.

Lemma cfg_func_lz' : forall lv, 1 <= lv <= 9 -> cfg_func lv = DfFast \/ cfg_func lv = DfSlow.
Proof.
  intros lv H. unfold cfg_func.
  replace (Z.eqb lv 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.leb lv 3); [left|right]; reflexivity.
Qed.

Theorem m3_bnd_of_m2_open : forall wbits t fed,
  m2_open wbits t fed -> zs_in (d_strm t) = [] ->
  ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0 ->
  m3_rt t -> m3_bnd wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & [O8a O8b] & O9 & O10 & O11
                      & O12 & O13) Ein Eb R.
  destruct O10 as (G & L & S & Y).
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  destruct (toks_nil_at_boundary _ _ _ _ _ _ O8a Eb) as (Et & _ & Ela & Ess). subst toks.
  exists hdr, its, slid, Ins.
  rewrite (park_view_lz t L0).
  split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|]. split; [exact O5|].
  split; [exact O6|]. split; [exact O7|]. split; [exact O8a|]. split; [exact O8b|].
  split; [exact Ein|]. split; [exact Ela|]. split; [exact Ess|].
  split; [rewrite Ein, app_nil_r in O9; exact O9|].
  split; [exact G|]. split; [exact Y|].
  split.
  - destruct O11 as [Hs Hf]. destruct (cfg_func_lz' _ L) as [F|F].
    + destruct (Hf F) as (_ & _ & D). exact D.
    + destruct (Hs F) as (T1 & T2 & T3 & _). split; [exact T1|]. split; assumption.
  - split; [exact O12 | exact R].
Qed.
