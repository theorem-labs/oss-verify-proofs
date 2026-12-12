(** * J2M2.M2WalkS — the slow walk from M2's open state, split by what the first fill does (J2-M2, RT side;
                  ,           )

    [SlowWalkSpec] (M2CallS) holds once its SHORT case holds ([slow_walk_spec]):
    - the first fill drains the parked inserts: M2KeepS.[m2_slow_walk];
    - it does not ([SlowShortSpec]): then the input is spent and lookahead + insert < MIN_MATCH, the loop runs at
      most one body trip before it breaks, and that trip never reads [insert]. OPEN (the commutation of the slow
      body with [ins_view]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwPend plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Ledger plain_halts.J2M2.M2Pend plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Open ubsan_agrees.J2M2.M2KeepS ubsan_agrees.J2M2.M2CallS.
Import ListNotations.
Local Open Scope Z_scope.

Definition SlowShortSpec : Prop :=
  forall wbits s fed hdr its slid Ins toks f,
    m2_open_w wbits s fed hdr its slid Ins toks ->
    cfg_func (dg_level (d_cfg s)) = DfSlow -> f <> Z_NO_FLUSH ->
    ls_insert (d_ls (ds_fill s)) <> 0 ->
    exists s' evs slid' Ins' toks' ob,
      ds_loop (ds_fuel s) f s = (ob, s')
      /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
      /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
         \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).

Theorem slow_walk_spec : SlowShortSpec -> SlowWalkSpec.
Proof.
  intros Hshort wbits s fed hdr its slid Ins toks f Hw Hslow Hf.
  destruct (Z.eq_dec (ls_insert (d_ls (ds_fill s))) 0) as [H0|H0];
    [|exact (Hshort wbits s fed hdr its slid Ins toks f Hw Hslow Hf H0)].
  pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Havo & _).
  destruct (m2_slow_walk wbits s fed hdr its slid Ins toks f Hw Hslow Hf Havo H0)
    as (s' & evs & slid' & Ins' & toks' & ob & E & Hw' & Ecfg & Hend).
  exists s', evs, slid', Ins', toks', ob.
  split; [exact E|]. split; [exact Hw'|]. split; [exact Ecfg|].
  destruct Hend as [(Eob & Hla & Hin & _ & _ & Hss) | (Eob & Ha)]; [left | right]; auto.
Qed.
