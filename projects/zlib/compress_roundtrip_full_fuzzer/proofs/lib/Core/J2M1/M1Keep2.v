(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): M1_keep, the assembly (M1Session r5, class SF0). See M1Keep for the plan. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Checksum Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.ZBitsOut
  Core.Spec.PngModel.BwStream Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Deflate Core.Spec.PngModel.Trees
  Core.Spec.PngModel.StreamPos Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.DeclIface Core.ZRepro Core.SwWin
  Core.SwFill Core.SwTally Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwStep Core.SwDrain Core.G3DynA
  Core.G3DynB Core.G3Event Core.G5Body Core.ZREmitShell Core.ZREmitBody Core.ZREmitBytes Core.Gap7Strict
  Core.ZRStrictSupply Core.ZRTreeState Core.ZREvSnap Core.DfArm Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Session Core.J2M1.M1Fold
  Core.J2M1.M1Frame Core.J2M1.M1Trail Core.J2M1.M1Close Core.J2M1.M1After Core.J2M1.M1Status Core.J2M1.M1Run
  Core.J2M1.M1Run2 Core.J2M1.M1Entry Core.J2M1.M1Init Core.J2M1.M1Hdr Core.J2M1.M1Keep.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. open *)

Lemma keep_open : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> m1_open wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m1_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl H.
  pose proof (m1_open_ncr wbits t fed extra ao Ho Hex) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in Ho0, H.
  pose proof Ho0 as (hdr & evs & slid & Ins & toks & _ & Hst0 & _).
  assert (Hst0' : d_status t0 <> FINISH_STATE) by (rewrite Hst0; intros E; discriminate E).
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  destruct (deflate_entry_nf flush t0 c t1 Hfl Hst0' Hav0 H)
    as [(Hne & [(Ea & -> & ->) | (Ea & Hb)]) | (Hbw & [(Hin & -> & ->) | Hb])].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; left.
    exact (m1_open_lastflush _ _ _ _ (m1_open_flush_pending _ _ _ (m1_open_lastflush _ _ _ _ Ho0))).
  - pose proof (m1_open_flush_pending _ _ _ (m1_open_lastflush _ _ _ flush Ho0)) as Ho1.
    assert (Hst1 : d_status (flush_pending (setD_lastflush flush t0)) = BUSY_STATE)
      by (rewrite fp_status; exact Hst0).
    rewrite (body_busy flush _ Hst1) in Hb.
    exact (m1_run_open wbits _ (fed ++ extra) flush c t1 Hw Ho1
             (flush_pending_avo_nonneg (setD_lastflush flush t0) (Z.lt_le_incl _ _ Hav0)) Hfl Hb).
  - split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; left. exact (m1_open_lastflush _ _ _ _ Ho0).
  - rewrite (body_busy flush (setD_lastflush flush t0) Hst0) in Hb.
    exact (m1_run_open wbits _ (fed ++ extra) flush c t1 Hw (m1_open_lastflush _ _ _ flush Ho0)
             (Z.lt_le_incl _ _ Hav0) Hfl Hb).
Qed.
