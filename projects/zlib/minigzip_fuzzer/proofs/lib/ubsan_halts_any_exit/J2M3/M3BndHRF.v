(** * J2M3.M3BndHRF — m3_bnd's first direction at the huff and rle classes (       , 2026-11-03; TL 05:04Z item 5,
                  's 06:34Z item 6 and 06:47Z item 2)

    [m3_bnd_of_m2_open_h] / [m3_bnd_of_m2_open_r]: the class's open state (M2KitHR's [m2_open_h] / [m2_open_r]) at a
    block boundary, with M3's shared RT facts, is             's boundary form [m3_bnd] (M3Bnd r1).  The same pass-
    through as his [m3_bnd_of_m2_open] (class SF0): at the boundary the lookahead is 0, so DsInvH / DsInvR at the
    parked-insert view is plain DsInv there ([dsinv_of_dsinv{h,r}_short]; rle's match length is short by DfSide),
    an empty open block holds no token ([toks_nil_at_boundary]), and [park_view] is the identity off level 0.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession ZRTreeState DfArm DhPre DrFill DrPre.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1ClsHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import
  M2Ledger M2Pend M2Small M2Inv M2HRFill M2HRRun M2HRWalkH M2HRWalkR M2KitHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Bnd.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** At the boundary the lookahead is 0: the block cannot start past strstart. *)
Lemma bnd_la0 : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s ->
  ls_strstart (d_ls s) - ls_blockstart (d_ls s) + ls_lookahead (d_ls s) = 0 -> ls_lookahead (d_ls s) = 0.
Proof.
  intros g wrap slid Ins toks s H E.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ H)) as La.
  pose proof (di_bble _ _ _ _ _ _ H) as Bb. pose proof (di_ma _ _ _ _ _ _ H) as Ma.
  lia.
Qed.

Theorem m3_bnd_of_m2_open_h : forall wbits t fed,
  m2_open_h wbits t fed -> zs_in (d_strm t) = [] ->
  ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0 ->
  m3_rt t -> m3_bnd wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & HS & O9 & Hcfg & Hsn)
         Ein Eb R.
  destruct HS as ([HIv HPv] & _ & _ & _ & Ha & _).
  destruct Hcfg as (G & L & S & Y).
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  pose proof HIv as [h Hh].
  assert (Ela : ls_lookahead (d_ls t) = 0) by exact (bnd_la0 _ _ _ _ _ _ Hh Eb).
  assert (HDv : DsInv (d_cfg t) (m1_wrap wbits) slid Ins toks (ins_view t)).
  { apply (dsinv_of_dsinvh_short _ _ _ _ _ _ HIv).
    unfold ins_view. cbn [d_ls setD_ls ls_lookahead setL_insert]. rewrite Ela. unfold MIN_MATCH. lia. }
  destruct (toks_nil_at_boundary _ _ _ _ _ _ HDv Eb) as (Et & _ & _ & Ess). subst toks.
  exists hdr, its, slid, Ins.
  rewrite (park_view_lz t L0).
  split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|]. split; [exact O5|].
  split; [exact O6|]. split; [exact O7|]. split; [exact HDv|]. split; [exact HPv|].
  split; [exact Ein|]. split; [exact Ela|]. split; [exact Ess|].
  split; [rewrite Ein, app_nil_r in O9; exact O9|].
  split; [exact G|]. split; [exact Y|].
  split; [exact Hsn|]. split; [exact Ha | exact R].
Qed.

Theorem m3_bnd_of_m2_open_r : forall wbits t fed,
  m2_open_r wbits t fed -> zs_in (d_strm t) = [] ->
  ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0 ->
  m3_rt t -> m3_bnd wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & HS & O9 & Hcfg & Hsn)
         Ein Eb R.
  destruct HS as ([HIv HPv] & _ & _ & HD & Ha).
  destruct Hcfg as (G & L & S & Y).
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  pose proof HIv as [h [m Hh]].
  assert (Ela : ls_lookahead (d_ls t) = 0) by exact (bnd_la0 _ _ _ _ _ _ Hh Eb).
  assert (HDv : DsInv (d_cfg t) (m1_wrap wbits) slid Ins toks (ins_view t)).
  { apply (dsinv_of_dsinvr_short _ _ _ _ _ _ HIv).
    - unfold ins_view. cbn [d_ls setD_ls ls_lookahead setL_insert]. rewrite Ela. unfold MIN_MATCH. lia.
    - unfold ins_view. cbn [d_ls setD_ls ls_matchlen setL_insert]. exact (dfside_ml _ HD). }
  destruct (toks_nil_at_boundary _ _ _ _ _ _ HDv Eb) as (Et & _ & _ & Ess). subst toks.
  exists hdr, its, slid, Ins.
  rewrite (park_view_lz t L0).
  split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|]. split; [exact O5|].
  split; [exact O6|]. split; [exact O7|]. split; [exact HDv|]. split; [exact HPv|].
  split; [exact Ein|]. split; [exact Ela|]. split; [exact Ess|].
  split; [rewrite Ein, app_nil_r in O9; exact O9|].
  split; [exact G|]. split; [exact Y|].
  split; [exact Hsn|]. split; [exact Ha | exact R].
Qed.
