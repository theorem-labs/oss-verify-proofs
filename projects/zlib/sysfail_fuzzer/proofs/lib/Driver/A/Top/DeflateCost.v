(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokDefLogA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma free_log ds : MokLogicSA.nlarge (dend_frees ds)=0.
Proof. unfold dend_frees, ofree. destruct (ds_window_blk ds), (ds_prev_blk ds), (ds_head_blk ds), (ds_pending_buf_blk ds); reflexivity. Qed.
Lemma append p q : MokLogicSA.nlarge (p++q)=MokLogicSA.nlarge p+MokLogicSA.nlarge q.
Proof. apply MokDefLogA.nlarge_app. Qed.
Lemma log_events t sc cf wb ml : MokLogicSA.nlarge (ginit_evs req_fa t sc cf wb ml)<=4.
Proof.
  unfold ginit_evs, gev, QS.
  assert (Z0 : MokLogicSA.kinc (req_fa 1 SIZEOF_deflate_state)=0) by exact MokDefLogA.kinc_state.
  pose proof (MokPrimSA.kinc_range (QW req_fa wb)). pose proof (MokPrimSA.kinc_range (QH req_fa ml)).
  pose proof (MokPrimSA.kinc_range (QB req_fa ml)).
  do 5 (match goal with |- context[if ?b then _ else _] => destruct b end);
    cbn [MokLogicSA.nlarge]; lia.
Qed.
Theorem init zc lvl md wb ml st t sc cf a g :
  deflateInit2_m (hooksD req_fa G0) zc lvl md wb ml st (mkG t sc cf [])=MRet (a,g) ->
  MokLogicSA.nlarge (zg_log g)<=4.
Proof.
  intros E. destruct (di_bad lvl md wb ml st) eqn:Bad.
  { unfold deflateInit2_m in E. rewrite Bad in E. injection E as _ <-. cbn. lia. }
  change (mkG t sc cf []) with (ggh t sc cf 0 []) in E.
  destruct (gden t sc cf 0) eqn:F0.
  { rewrite (ginit_fail0 req_fa t sc cf zc lvl md wb ml st [] Bad F0) in E.
    injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. cbn. lia. }
  rewrite (ginit_granted req_fa t sc cf zc lvl md wb ml st [] Bad F0) in E.
  destruct (gden t sc cf 1 || gden t sc cf 2 || gden t sc cf 3 || gden t sc cf 4)%bool eqn:B.
  - rewrite (gk5_fail req_fa t sc cf zc lvl md wb ml st B) in E.
    injection E as _ <-. change (MokLogicSA.nlarge (dend_frees (s_fail (gs5 t sc cf zc wb ml)) ++ (ginit_evs req_fa t sc cf wb ml ++ []))<=4). rewrite append, free_log, app_nil_r. apply log_events.
  - apply Bool.orb_false_elim in B as [B F4]. apply Bool.orb_false_elim in B as [B F3].
    apply Bool.orb_false_elim in B as [F1 F2].
    rewrite (gk5_ok req_fa t sc cf zc lvl md wb ml st F1 F2 F3 F4) in E.
    injection E as _ <-. change (MokLogicSA.nlarge (ginit_evs req_fa t sc cf wb ml ++ [])<=4). rewrite app_nil_r. apply log_events.
Qed.
