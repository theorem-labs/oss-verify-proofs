(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM GzCloseRunS GzStateS
  GzRunS GzCloseRunNoWfPf GzWrErrno GzipCloseBlocks GzipCloseTables LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import -(notations) ArmSpecSA.
Import ListNotations.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Module Facts := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.

Local Lemma incl_removed own (bl : list (N * (AsanCtrl.aptr * Z))) :
  incl (LibBlkMapA.bremsA own bl) bl.
Proof.
  revert bl. induction own as [|b own IH]; intros bl; [apply incl_refl|].
  eapply incl_tran; [apply (IH (LibBlkMapA.bremA b bl))|]. rewrite LibBlkMapA.bremA_remove.
  induction bl as [|[id w] bl IHbl]; cbn; [apply incl_refl|].
  destruct (id =? b)%N; [apply incl_tl, incl_refl|]. intros k [<-|h]; [now left|right; now apply IHbl].
Qed.

Definition after gh (d : DS) ps := ZliftSKitP.zexit gh
  (sd_blocks d (ZLiftFactsA.rapplyA (rev (ZHooksS.gs_log gh)) ps (d_blocks d))).

Theorem run (d : DS) i g :
  dinv d -> GzCloseRunS.gzclose_ok g -> ZtInvU.ztinv d ->
  (forall b, In b (GzStateS.gz_blks g) -> In b (map fst (d_blocks d))) ->
  d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
  exists a gh, GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 (hclr i d)) = Prog.MRet (a, gh) /\
    forall ps, length ps = Facts.nZA (ZHooksS.gs_log gh) ->
      let d' := after gh (hclr i d) ps in
      d_blocks d' = LibBlkMapA.bremsA (GzStateS.gz_blks g) (d_blocks d) /\
      0 <= d_alloc_n d' < 2^31 /\ ZtInvU.ztinv d' /\ kill_frame_gz (hclr i d) d'.
Proof.
  intros inv ok zt owned room.
  destruct (GzCloseRunNoWfPf.gzclose_run_nowf_s32_pf g ok (ZHooksS.gs0 (hclr i d)) eq_refl)
    as (a & gh & run & _ & _ & events & tick & nt & _ & _ & freed & _).
  exists a, gh. split; [exact run|]. intros ps count. cbv zeta.
  assert (nonnegative : 0 <= d_alloc_n d) by (apply (proj1 (vw_alloc_n _ (di_wf _ inv)))).
  assert (space : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh)) < 2^32) by lia.
  change (ZHooksS.gs_tick gh = Facts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (d_alloc_n d)) in tick.
  rewrite Facts.ticks_eq in tick by assumption.
  assert (released : d_blocks (after gh (hclr i d) ps) = LibBlkMapA.bremsA (GzStateS.gz_blks g) (d_blocks d)).
  { apply (GzipCloseBlocks.closed (GzStateS.gz_blks g) (d_blocks d) (d_alloc_n d) (ZHooksS.gs_log gh) ps
      (proj1 ok) owned (proj2 (di_ids _ inv))); try assumption.
    intros id mem. apply in_map_iff in mem as (b & <- & inb).
    exact (proj1 (Forall_forall _ _) (proj1 (di_ids _ inv)) b inb). }
  split; [exact released|]. split.
  - change (0 <= ZHooksS.gs_tick gh < 2^31). lia.
  - split.
    + eapply (GzipCloseTables.ztinv_clearK d _ i (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)); try reflexivity; [exact zt|].
      intro er. exact (GzWrErrno.gzclose_m_errno ZHooksD.G0 g (ZHooksS.gs0 (hclr i d)) a gh er run).
    + constructor.
      * unfold after, ZliftSKitP.zexit. destruct d, gh. reflexivity.
      * rewrite released. apply incl_removed.
      * change (d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S). lia.
Qed.

Lemma invariant (d : DS) i gh ps :
  dinv d -> VmRepA.vm_wf (after gh (hclr i d) ps) ->
  ids_ok (d_blocks (after gh (hclr i d) ps)) (d_alloc_n (after gh (hclr i d) ps)) ->
  dinv (after gh (hclr i d) ps).
Proof.
  intros inv wf ids. destruct (SpinePureSA.dinv_clear_slot d i inv) as [_ live arena h0 bytes _].
  constructor; assumption.
Qed.
