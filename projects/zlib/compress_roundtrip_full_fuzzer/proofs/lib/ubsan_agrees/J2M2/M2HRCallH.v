(** * J2M2.M2HRCallH — deflate_huff's loop from M2's open state at the huff class, any insert parked (       ,
                )

    [huff_loop_p] (a flush other than Z_NO_FLUSH) and [huff_loop_nf_p] (Z_NO_FLUSH): from the class state [HSt], the
    loop ends in [HSt] again, with the ledgers ([WRun]):
    - no insert parked:             's DhLoop /        's M1HuffCalls loops;
    - inserts parked that the first fill drains: the same loops from that fill ([dh_loop_fill]);
    - inserts parked that it does not drain: [huff_short_loop].
    The tail after a break is M2KitHRK's [tail_ow_mk] (markers) or [tail_fin_x] (Z_FINISH).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwArmPre plain_halts.SwDrain plain_halts.SwStep plain_halts.SwLoop plain_halts.SwTail plain_halts.SwPend plain_halts.ZRTreeState
  plain_halts.DfArm plain_halts.DfIns plain_halts.DfArm1 plain_halts.DfArm2 plain_halts.DfStep plain_halts.DfLoop plain_halts.DfFast plain_halts.SwTailS plain_halts.DhPre plain_halts.DhStep plain_halts.DhLoop plain_halts.DhHuff.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1HuffCalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M2.M2Pend plain_halts.J2M2.M2Small plain_halts.J2M2.M2Fill plain_halts.J2M2.M2Tail plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRTail plain_halts.J2M2.M2HRRun plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkH2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma fuel_bound : forall s, 0 <= ls_lookahead (d_ls s) ->
  zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s) < Z.of_nat (ds_fuel s).
Proof.
  intros s Hla. pose proof (zlen_nonneg (zs_in (d_strm s))).
  unfold ds_fuel. rewrite Nat2Z.inj_add, Z2Nat.id by lia. cbn [Z.of_nat]. lia.
Qed.

(** ** 1. A flush other than Z_NO_FLUSH *)

Theorem huff_loop_p : forall g wbits hbits wrap slid Ins toks s f,
  GeomOk2 g wbits hbits -> HSt g wrap slid Ins toks s -> f <> Z_NO_FLUSH ->
  exists ob s' evs slid' Ins' toks',
    dh_loop (ds_fuel s) f s = (ob, s')
    /\ HSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = [] /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0)).
Proof.
  intros g wbits hbits wrap slid Ins toks s f Hg HS Hf.
  pose proof (hst_win _ _ _ _ _ _ HS) as Hwt.
  pose proof (hst_lit _ _ _ _ _ _ HS) as Hlt.
  assert (Hun : forall slid0 Ins0 s0 n, DsInvH g wrap slid0 Ins0 toks s0 -> BsFloor g s0 -> DfSide (d_ls s0) ->
            0 <= zs_availout (d_strm s0) ->
            zlen (zs_in (d_strm s0)) + ls_lookahead (d_ls s0) < Z.of_nat n ->
            exists ob s' evs slid' Ins' toks',
              dh_loop n f s0 = (ob, s')
              /\ HSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid0 s0 evs slid' s'
              /\ d_cfg s' = d_cfg s0 /\ d_wrap s' = d_wrap s0 /\ d_status s' = d_status s0
              /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
                   /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
                  \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0))).
  { intros slid0 Ins0 s0 n HI0 HB0 HS0 Ha0 Hn.
    rewrite (dh_loop_flush n f s0 Hf).
    destruct (dh_loop_finish n g wbits hbits wrap slid0 Ins0 toks s0 Hg HI0 HB0 HS0 Ha0 Hn)
      as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HSide1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
          & HTl1 & Hout & HSnapl & HEvX1 & HBsf1 & HWl & HLl).
    destruct (HWl Hwt) as (HWt1 & HWe1).
    destruct (HLl Hlt) as (HLt1 & HLe1).
    pose proof (dh_loop_status _ _ _ _ _ Erun) as Est1.
    pose proof (dsinvh_cfg _ _ _ _ _ _ HI1) as Ec1. pose proof (dsinvh_cfg _ _ _ _ _ _ HI0) as Ec0.
    pose proof (dsinvh_wrap _ _ _ _ _ _ HI1) as Ew1. pose proof (dsinvh_wrap _ _ _ _ _ _ HI0) as Ew0.
    exists ob, s1, evs1, slid1, Ins1, toks1.
    split; [exact Erun|].
    split.
    { apply (hst_of_dsinvh _ _ _ _ _ _ HI1 HBsf1 HSide1); [| exact HWt1 | exact HLt1].
      destruct Hout as [(_ & _ & _ & Ha & _) | (_ & Ha)]; [exact Ha | rewrite Ha; lia]. }
    split.
    { split; [exact HFor1|]. split; [exact HLast1|]. split; [exact HCh1|]. split; [exact Hdnx1|].
      split; [exact Hcons1|]. split; [exact HTl1|]. split; [exact HSnapl|].
      split; [exact HWe1 | exact (lit_spanok_all _ _ _ _ _ _ Hg HFor1 HLe1)]. }
    split; [congruence|]. split; [congruence|]. split; [exact Est1|].
    destruct Hout as [(Eob & Hla & Hin & _ & Hent) | (Eob & Ha)];
      [left; split; [exact Eob|]; split; [exact Hla|]; split; [exact Hin | unfold MIN_LOOKAHEAD in Hent; lia]
      | right; split; assumption]. }
  pose proof HS as (HP & Hsm & HBsf & HSide & Havo & Hla0 & _).
  destruct (Z.eq_dec (ls_insert (d_ls s)) 0) as [I0|I0].
  - apply (Hun slid Ins s (ds_fuel s) (dsinvh_of_hp _ _ _ _ _ _ I0 HP) HBsf HSide Havo).
    apply fuel_bound. exact (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ (dsinvh_of_hp _ _ _ _ _ _ I0 HP))).
  - destruct (Z.eq_dec (ls_insert (d_ls (dh_fill s))) 0) as [J0|J0].
    + destruct (huff_first_fill g wbits hbits wrap slid Ins toks s Hg HS I0)
        as (slid1 & Ins1 & En & HP1 & Hsm1 & HBsf1 & HSide1 & Havo1 & HSP & Ets & Est & Ecfg1 & Ewr1 & Hid & Efu
            & Ecfg & Ewr & _).
      assert (HI1 : DsInvH g wrap slid1 Ins1 toks (dh_fill s)) by exact (dsinvh_of_hp _ _ _ _ _ _ J0 HP1).
      assert (Ef : exists n, ds_fuel s = S n) by (exists (pred (ds_fuel s)); unfold ds_fuel; lia).
      destruct Ef as [n En'].
      rewrite En', (dh_loop_fill n f s Hid), <- En'.
      destruct (Hun slid1 Ins1 (dh_fill s) (ds_fuel s) HI1 HBsf1 HSide1 Havo1
                  ltac:(rewrite <- Efu; apply fuel_bound;
                        exact (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI1))))
        as (ob & s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est' & Hout).
      exists ob, s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|].
      split; [exact (wrun_pre g wrap slid slid1 s (dh_fill s) evs slid' s' HSP Ets HR)|].
      split; [congruence|]. split; [congruence|]. split; [congruence | exact Hout].
    + destruct (huff_short_loop g wbits hbits wrap slid Ins toks s f Hg HS I0 J0)
        as (ob & s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est' & Hla' & Hin' & Hout).
      exists ob, s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|]. split; [exact HR|].
      split; [exact Ec'|]. split; [exact Ew'|]. split; [exact Est'|].
      destruct Hout as [(Eob & _ & Hent) | (Eob & [Ef | Ha])]; [left | contradiction | right].
      * split; [exact Eob|]. split; [exact Hla'|]. split; [exact Hin' | unfold MIN_LOOKAHEAD in Hent; lia].
      * split; [exact Eob | exact Ha].
Qed.

(** ** 2. Z_NO_FLUSH *)

Theorem huff_loop_nf_p : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> HSt g wrap slid Ins toks s ->
  exists s' evs slid' Ins' toks',
    dh_loop (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')
    /\ HSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HS.
  pose proof (hst_win _ _ _ _ _ _ HS) as Hwt.
  pose proof (hst_lit _ _ _ _ _ _ HS) as Hlt.
  assert (Hun : forall slid0 Ins0 s0 n, DsInvH g wrap slid0 Ins0 toks s0 -> BsFloor g s0 -> DfSide (d_ls s0) ->
            0 <= zs_availout (d_strm s0) ->
            exists s' evs slid' Ins' toks',
              dh_loop n Z_NO_FLUSH s0 = (Some NeedMore, s')
              /\ HSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid0 s0 evs slid' s'
              /\ d_cfg s' = d_cfg s0 /\ d_wrap s' = d_wrap s0 /\ d_status s' = d_status s0).
  { intros slid0 Ins0 s0 n HI0 HB0 HS0 Ha0.
    destruct (dh_loop_nf n g wbits hbits wrap slid0 Ins0 toks s0 Hg HI0 HB0 HS0 Ha0)
      as (s1 & evs1 & slid1 & Ins1 & toks1 & Erun & HI1 & HSide1 & HBsf1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
          & HTl1 & Havo1 & HSnapl & HWl & HLl).
    destruct (HWl Hwt) as (HWt1 & HWe1).
    destruct (HLl Hlt) as (HLt1 & HSp1).
    pose proof (dh_loop_status _ _ _ _ _ Erun) as Est1.
    pose proof (dsinvh_cfg _ _ _ _ _ _ HI1) as Ec1. pose proof (dsinvh_cfg _ _ _ _ _ _ HI0) as Ec0.
    pose proof (dsinvh_wrap _ _ _ _ _ _ HI1) as Ew1. pose proof (dsinvh_wrap _ _ _ _ _ _ HI0) as Ew0.
    exists s1, evs1, slid1, Ins1, toks1.
    split; [exact Erun|].
    split; [exact (hst_of_dsinvh _ _ _ _ _ _ HI1 HBsf1 HSide1 Havo1 HWt1 HLt1)|].
    split.
    { split; [exact HFor1|]. split; [exact HLast1|]. split; [exact HCh1|]. split; [exact Hdnx1|].
      split; [exact Hcons1|]. split; [exact HTl1|]. split; [exact HSnapl|]. split; [exact HWe1 | exact HSp1]. }
    split; [congruence|]. split; [congruence | exact Est1]. }
  pose proof HS as (HP & Hsm & HBsf & HSide & Havo & Hla0 & _).
  destruct (Z.eq_dec (ls_insert (d_ls s)) 0) as [I0|I0].
  - exact (Hun slid Ins s (ds_fuel s) (dsinvh_of_hp _ _ _ _ _ _ I0 HP) HBsf HSide Havo).
  - destruct (Z.eq_dec (ls_insert (d_ls (dh_fill s))) 0) as [J0|J0].
    + destruct (huff_first_fill g wbits hbits wrap slid Ins toks s Hg HS I0)
        as (slid1 & Ins1 & En & HP1 & Hsm1 & HBsf1 & HSide1 & Havo1 & HSP & Ets & Est & Ecfg1 & Ewr1 & Hid & Efu
            & Ecfg & Ewr & _).
      assert (HI1 : DsInvH g wrap slid1 Ins1 toks (dh_fill s)) by exact (dsinvh_of_hp _ _ _ _ _ _ J0 HP1).
      assert (Ef : exists n, ds_fuel s = S n) by (exists (pred (ds_fuel s)); unfold ds_fuel; lia).
      destruct Ef as [n En'].
      rewrite En', (dh_loop_fill n Z_NO_FLUSH s Hid).
      destruct (Hun slid1 Ins1 (dh_fill s) (S n) HI1 HBsf1 HSide1 Havo1)
        as (s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est').
      exists s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|].
      split; [exact (wrun_pre g wrap slid slid1 s (dh_fill s) evs slid' s' HSP Ets HR)|].
      split; [congruence|]. split; [congruence | congruence].
    + destruct (huff_short_loop g wbits hbits wrap slid Ins toks s Z_NO_FLUSH Hg HS I0 J0)
        as (ob & s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est' & Hla' & Hin' & Hout).
      destruct Hout as [(_ & Ef & _) | (Eob & _)]; [exfalso; exact (Ef eq_refl)|]. subst ob.
      exists s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|]. split; [exact HR|].
      split; [exact Ec'|]. split; [exact Ew' | exact Est'].
Qed.
