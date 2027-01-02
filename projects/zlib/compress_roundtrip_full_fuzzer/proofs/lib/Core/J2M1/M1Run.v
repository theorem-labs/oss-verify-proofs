(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): deflate_run from an open state, class SF0, at Z_NO_FLUSH or Z_FINISH. The dispatch
   is deflate_fast (levels 1-3) or deflate_slow (4-9); its need_more return is open again (M1After), a final block
   with no room is closing, and a final block with room runs the trailer to fin (M1Close). A Z_NO_FLUSH call with no
   input and no lookahead skips the dispatch and changes nothing. *)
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
  Core.J2M1.M1Frame Core.J2M1.M1Trail Core.J2M1.M1Close Core.J2M1.M1After Core.J2M1.M1SlowNF Core.J2M1.M1Calls
  Core.J2M1.M1Status Core.J2M1.M1Status2.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma cfg_not_stored : forall l, 1 <= l -> cfg_func l <> DfStored.
Proof.
  intros l Hl E. unfold cfg_func in E.
  destruct (Z.eqb_spec l 0) as [E0|E0]; [lia|].
  destruct (Z.leb l 3); discriminate E.
Qed.

Lemma dispatch_sf : forall flush s, m1_cfg_ok (d_cfg s) ->
  dispatch flush s = match cfg_func (dg_level (d_cfg s)) with
                     | DfFast => deflate_fast flush s
                     | _ => deflate_slow flush s
                     end.
Proof.
  intros flush s (_ & Hlv & Hst & _). unfold dispatch. cbv zeta.
  (* r6: any strategy of m1_strat_ok: neither Huffman-only nor RLE *)
  destruct (m1_strat_ok_not_hr _ Hst) as [Hh Hr].
  replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite (proj2 (Z.eqb_neq _ _) Hh), (proj2 (Z.eqb_neq _ _) Hr). cbv iota.
  destruct (cfg_func (dg_level (d_cfg s))) eqn:E;
    [exfalso; exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) E) | reflexivity..].
Qed.

Lemma ok_not_end : Z_OK <> Z_STREAM_END.
Proof. intros E. vm_compute in E. discriminate E. Qed.

Lemma m1_closing_lastflush : forall wbits t fed f, m1_closing wbits t fed -> m1_closing wbits (setD_lastflush f t) fed.
Proof. intros wbits t fed f (hdr & evs0 & evf & H). exists hdr, evs0, evf. exact H. Qed.

(** ** 1. The three exits *)

Lemma run_needmore : forall wbits s' fed c t1, m1_wb_ok wbits -> m1_open wbits s' fed ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm s')) 0 then setD_lastflush (-1) s' else s') = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s' fed c t1 Hw Ho H. injection H as <- <-.
  split; [| intros E; exfalso; exact (ok_not_end E)].
  split; [exact Hw|]. right; left.
  destruct (Z.eqb (zs_availout (d_strm s')) 0); [apply m1_open_lastflush|]; exact Ho.
Qed.

Lemma run_finstarted : forall wbits s' fed c t1, m1_wb_ok wbits ->
  m1_closing wbits (setD_status FINISH_STATE s') fed ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm (setD_status FINISH_STATE s'))) 0
              then setD_lastflush (-1) (setD_status FINISH_STATE s') else setD_status FINISH_STATE s')
    = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s' fed c t1 Hw Hc H. injection H as <- <-.
  split; [| intros E; exfalso; exact (ok_not_end E)].
  split; [exact Hw|]. right; right; left.
  match goal with |- context [if ?c then _ else _] => destruct c end;
    [apply (m1_closing_lastflush wbits (setD_status FINISH_STATE s') fed (-1))|]; exact Hc.
Qed.

(* D1 r7: raw answers Z_STREAM_END right at FinishDone, with the queue the caller says is empty *)
Lemma run_findone : forall wbits s' fed c t1, m1_wb_ok wbits ->
  m1_closing wbits (setD_status FINISH_STATE s') fed ->
  (wbits < 0 -> bw_out (ts_bw (d_ts s')) = []) ->
  (if negb (Z.eqb Z_FINISH Z_FINISH) then DfRet Z_OK (setD_status FINISH_STATE s')
   else if Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 then DfRet Z_STREAM_END (setD_status FINISH_STATE s')
   else deflate_trailer (setD_status FINISH_STATE s')) = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s' fed c t1 Hw Hc Hdr H.
  change (Z.eqb Z_FINISH Z_FINISH) with true in H. cbv iota in H.
  pose proof Hc as (hdr & evs0 & evf & _ & _ & Hwr & _).
  rewrite Hwr in H.
  destruct (Z_lt_le_dec wbits 0) as [Hneg | Hnn].
  - rewrite (m1_wrap_r wbits Hneg) in H. change (Z.leb 0 0) with true in H. cbv iota in H.
    injection H as <- <-.
    pose proof (m1_closing_raw_fin _ _ _ Hneg Hc) as Hf.
    split; [split; [exact Hw | right; right; right; left; exact Hf] |].
    intros _. split; [exact Hf | exact (Hdr Hneg)].
  - replace (Z.leb (m1_wrap wbits) 0) with false in H
      by (symmetry; apply Z.leb_gt; exact (m1_wrap_pos0 wbits Hnn)).
    cbv iota in H.
    destruct (m1_trailer_fin wbits _ fed c t1 Hw Hnn Hc H) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
Qed.
