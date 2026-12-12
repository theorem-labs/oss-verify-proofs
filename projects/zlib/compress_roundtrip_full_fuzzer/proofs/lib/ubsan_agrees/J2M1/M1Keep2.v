(*         (J2-M1,           ): M1_keep, the assembly (M1Session r5, class SF0). See M1Keep for the plan. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees
  plain_halts.Spec.PngModel.StreamPos plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold plain_halts.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.DeclIface plain_halts.ZRepro plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwDrain
  plain_halts.G3DynA plain_halts.G3DynB plain_halts.G3Event plain_halts.G5Body plain_halts.ZREmitShell plain_halts.ZREmitBody plain_halts.ZREmitBytes plain_halts.Gap7Strict plain_halts.ZRStrictSupply
  plain_halts.ZRTreeState plain_halts.ZREvSnap plain_halts.DfArm plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M1.M1Session ubsan_agrees.J2M1.M1Fold ubsan_agrees.J2M1.M1Frame ubsan_agrees.J2M1.M1Trail ubsan_agrees.J2M1.M1Close ubsan_agrees.J2M1.M1After plain_halts.J2M1.M1Status ubsan_agrees.J2M1.M1Run ubsan_agrees.J2M1.M1Run2 plain_halts.J2M1.M1Entry ubsan_agrees.J2M1.M1Init ubsan_agrees.J2M1.M1Hdr ubsan_agrees.J2M1.M1Keep.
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
