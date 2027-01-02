(** * J2M2.M2FinR — deflate_run / deflate_body / deflate at Z_FINISH from M2's open state (J2-M2, RT side;
                  , 2026-11-03)

    The Z_FINISH op from [m2_open] ends in [m2_open] (need_more inside the walk), [m2_closing] (FinishStarted: the
    final block is out, the trailer waits), or, through [M2TrailerFin], [m1_fin] (FinishDone: the trailer is
    written, Z_STREAM_END when it all fits).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep SwDrain SwLoop SwTail SwPend
  ZREmitShell ZRTreeState ZREvSnap DfArm DfFast RtSession.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1Fold M1Frame M1After M1Calls M1Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Small M2CallS M2CallF M2WalkS M2RunS
  M2Walk M2Fin.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Ltac fin_exit HTF Hwb Hcl Hbs Hrun :=
  destruct Hbs as [(-> & _) | (-> & _)]; cbv beta iota zeta in Hrun;
  [ injection Hrun as <- <-;
    split; [split; [exact Hwb | right; right; left; destruct (Z.eqb _ 0); [apply m2_closing_lastflush|]; exact Hcl]
           | intros E; discriminate E]
  | change (Z.eqb Z_FINISH Z_FINISH) with true in Hrun; cbn [negb] in Hrun; cbv iota in Hrun;
    let Hwr2 := fresh "Hwr2" in
    pose proof Hcl as (_ & _ & _ & _ & _ & Hwr2 & _);
    rewrite Hwr2 in Hrun;
    replace (Z.leb (m1_wrap _) 0) with false in Hrun by (destruct Hwb as [-> | ->]; reflexivity);
    cbv iota in Hrun;
    let Hf := fresh "Hf" in
    destruct (HTF _ _ _ _ _ Hwb Hcl Hrun) as (Hf & ?);
    split; [split; [exact Hwb | right; right; right; left; exact Hf] | assumption] ].

Theorem run_fin : M2TrailerFin -> forall wbits s fed c t1,
  (wbits = 15 \/ wbits = 31) -> m2_open wbits s fed -> deflate_run Z_FINISH s = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros HTF wbits s fed c t1 Hwb Ho Hrun.
  destruct (m2_open_w_of _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
  pose proof Hw as (Hh & Hst & Hwr & _ & _ & _ & _ & _ & _ & Hcfg & Hside & Havo & _).
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  rewrite (dispatch_sf Z_FINISH s Hcfg) in Hrun.
  revert Hrun. destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf; intros Hrun; cbv iota in Hrun.
  - exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
  - (* fast *)
    unfold deflate_fast in Hrun.
    destruct (fast_walk_ok wbits s fed hdr its slid Ins toks Z_FINISH Hw Ecf ltac:(discriminate))
      as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
    rewrite Eloop in Hrun.
    destruct Hend as [(-> & Hla' & Hin') | (-> & Havo0)].
    + cbv beta iota in Hrun.
      pose proof Hw' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hside' & _).
      assert (Hma0 : ls_matchavail (d_ls s') = 0).
      { destruct (proj2 Hside' ltac:(rewrite Ecfg'; exact Ecf)) as (_ & HD & _). exact (proj1 HD). }
      rewrite (ds_tail_epl_irrelevant Z_FINISH true s' Hma0) in Hrun.
      destruct (tail_fin_closing wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' Hw' Hla' Hin')
        as (bs & s'' & Etail & Hbs & Hcl).
      rewrite Etail in Hrun.
      fin_exit HTF Hwb Hcl Hbs Hrun.
    + cbv beta iota zeta in Hrun.
      destruct (ret_open wbits s' fed c t1 (m2_open_of_w _ _ _ _ _ _ _ _ Hw') Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
  - (* slow *)
    unfold deflate_slow in Hrun.
    destruct (slow_walk_ok wbits s fed hdr its slid Ins toks Z_FINISH Hw Ecf ltac:(discriminate))
      as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
    rewrite Eloop in Hrun.
    destruct Hend as [(-> & Hla' & Hin') | (-> & Havo0)].
    + cbv beta iota in Hrun.
      destruct (tail_fin_closing wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' Hw' Hla' Hin')
        as (bs & s'' & Etail & Hbs & Hcl).
      rewrite Etail in Hrun.
      fin_exit HTF Hwb Hcl Hbs Hrun.
    + cbv beta iota zeta in Hrun.
      destruct (ret_open wbits s' fed c t1 (m2_open_of_w _ _ _ _ _ _ _ _ Hw') Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
Qed.

Theorem body_fin : M2TrailerFin -> forall wbits s fed c t1,
  (wbits = 15 \/ wbits = 31) -> m2_open wbits s fed -> deflate_body Z_FINISH s = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros HTF wbits s fed c t1 Hwb Ho Hb.
  pose proof Ho as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Eb : deflate_body Z_FINISH s = deflate_run Z_FINISH s).
  { unfold deflate_body. cbv zeta. rewrite Hst.
    replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    cbn [andb]. cbv iota. rewrite Hst.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
    reflexivity. }
  rewrite Eb in Hb.
  exact (run_fin HTF wbits s fed c t1 Hwb Ho Hb).
Qed.

Theorem m2_fin_call : M2TrailerFin -> forall wbits t fed extra ao c t1,
  (wbits = 15 \/ wbits = 31) -> m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros HTF wbits t fed extra ao c t1 Hwb Ho Hex Hao Hd.
  pose proof (m2_open_ncr _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  change (Z.ltb Z_BLOCK Z_FINISH || Z.ltb Z_FINISH 0) with false in Hd.
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (m2_open_lastflush _ _ _ Z_FINISH Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush Z_FINISH t0))))) 0)); cbv iota in Hd.
  - pose proof (m2_open_flush_pending _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t0)))) 0); cbv iota in Hd.
    + injection Hd as <- <-.
      split; [split; [exact Hwb | right; left; exact (m2_open_lastflush _ _ _ _ Ho2)] | intros E; discriminate E].
    + exact (body_fin HTF wbits _ _ c t1 Hwb Ho2 Hd).
  - change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in Hd. rewrite andb_false_r in Hd. cbv iota in Hd.
    exact (body_fin HTF wbits _ _ c t1 Hwb Ho1 Hd).
Qed.
