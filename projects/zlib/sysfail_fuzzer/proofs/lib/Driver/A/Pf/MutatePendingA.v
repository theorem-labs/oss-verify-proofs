(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AcquireHeadA LibRepA LibLawsGlueA
  AciRowsSA RuntimeRawBufferA ASpKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA SA_A27_fw_stmt SA_A27_fw
  SA_A27_cpy SA_A27_close SA_A27_cl27.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

Section Pending.
Context {rc : runConstT}.
Variable table : Z -> option Z.
Local Notation rep := (LibRepFullA.librepFullAH table).
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Local Lemma frame : LibLawsGlueA.LR_FRAME_lawA rep.
Proof. exact (LibLawsGlueA.LR_FRAME_lawA_of _ _ (LibRepFullA.lib_lawsAH_full table)). Qed.

Local Ltac cover :=
  rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.

Local Lemma payload_frame : SA_A27_fw_stmt.FW27_stmt rep hp AI.
Proof.
  apply SA_A27_fw.fw27A; first [exact frame
    |exact (LibLawsGlueA.LR_ARENA_lawA_of _ _ (LibRepFullA.lib_lawsAH_full table))
    |CoreCallsA.operation_runtime |cover].
Qed.

Local Lemma rng_rel pay cfg (d : DS) c seed :
  vm_rel hp pay cfg d c -> vm_rel hp pay cfg (sd_rng d seed) (set_rng c seed).
Proof.
  unfold vm_rel. intros rel. repeat lazymatch type of rel with _ /\ _ => destruct rel as [? rel] end.
  repeat apply conj; first [exact eq_refl | assumption].
Qed.

Local Lemma rng_wf (d : DS) seed :
  vm_wf d -> 0 <= seed < 2^64 -> vm_wf (sd_rng d seed).
Proof. intros wf range. destruct wf; constructor; assumption. Qed.



Lemma pending F R (d0 d d' : DS) s m m' c c' arena blocks er p A k payload writes low data :
  actx_siteA F ->
  A_minvA.MemInvAo rep hp AI F R d s m c ((p, A, k) :: arena) blocks er ->
  rep m d0 (pws c) arena blocks ->
  d_arena d = (p, k) :: d_arena d0 -> d_h d = d_h d0 ->
  d_t d = d_t d0 -> d_blocks d = d_blocks d0 ->
  (d' = d /\ c' = c \/ exists seed, 0 <= seed < 2^64 /\ d' = sd_rng d seed /\ c' = set_rng c seed) ->
  Forall (fun iv => A + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= A + k) payload ->
  ASpKitSA.win_vs F low writes -> ac_lo F + 4096 <= low -> low <= ac_sp F ->
  munch (payload ++ writes) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  stk psegsAS m' (ac_lo F) (ac_sp F) -> VAT psegsAS m' (V_A F) c' ->
  0 < zlength data -> 16 + zlength data <= k -> bytes_at psegsAS m' (A + 16) (to_bytes data) ->
  A_minvA.MemInvAo (RuntimeRawBufferA.keep_viewA rep data (A + 16)) hp AI
    F R d' s m' c' ((p, A, k) :: arena) blocks er.
Proof.
  intros site entry before grant handles target blks update contents valid low_min low_max
    changed monotone inv' stack vm len fits bytes.
  pose proof entry as (vat & relation & wf & chain & scratch & heap & lib & effects
    & stdout & prog & cfg & input1 & input2 & input3 & errno & space & inv & rest).
  pose proof before as (_ & _ & _ & _ & _ & four & _).
  destruct (SA_A27_cpy.munch_split27 psegsAS payload writes m m' changed monotone inv inv')
    as (payload_changed & rest_changed & payload_mono & rest_mono & intermediate_inv).
  destruct (payload_frame F R d d0 s m _ c arena blocks er p A k payload entry site before
    grant handles target blks contents payload_changed payload_mono intermediate_inv)
    as (intermediate & original).
  pose proof intermediate as (_ & _ & _ & _ & _ & intermediate_heap & _).
  assert (mapping : A_minvA.arena_blocks_ofA d0 arena).
  { pose proof (A_minvA.arena_chain_blocks_ofA _ _ _ _ chain) as allocated.
    unfold A_minvA.arena_blocks_ofA in *. rewrite grant in allocated.
    now injection allocated. }
  assert (old : rep m' d0 (pws c) arena blocks).
  { exact (SA_A27_cl27.lr_frame_stk27A rep AI frame ltac:(cover) F low writes _ m' d0 (pws c)
      arena blocks p A k R s site intermediate_heap valid low_min low_max
      rest_changed rest_mono original mapping). }
  assert (current : A_minvA.MemInvAo rep hp AI F R d' s m' c' ((p, A, k) :: arena) blocks er).
  { destruct update as [[-> ->]|(seed & bound & -> & ->)].
    all: eapply (SA_A27_cl27.minvo_step27A rep hp AI frame
      (LibLawsGlueA.LR_VM_lawA_of _ _ (LibRepFullA.lib_lawsAH_full table))
      ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
      F R d _ s _ m' c _ ((p,A,k)::arena) blocks er writes low site intermediate
      rest_changed rest_mono inv' stack valid low_min low_max vm);
      first [CoreCallsA.operation_frame|eassumption|exact eq_refl
            |apply rng_rel; exact relation|apply rng_wf; assumption
            |pose proof intermediate as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & gz & _);
             exact gz]. }
  pose proof current as (_ & _ & _ & _ & _ & current_heap & _).
  eapply (SA_A27_close.minvo_view27A hp AI); [exact current|].
  destruct update as [[-> ->]|(seed & bound & -> & ->)].
  all: eapply (SA_A27_close.keep_view27A rep AI ltac:(cover)
         data F R _ p A k arena blocks _ d0 (pws c) m'); try eassumption.
  all: intros j limit occupied; change (h_p (nthN j (d_h d) h_empty) <> None) in occupied;
       rewrite handles, KitFacts.nthN_nth in occupied; rewrite KitFacts.nthN_nth;
       apply (proj2 (AcquireHeadA.fresh_payload AI F R _ m' (p,A,k)
          arena blocks m' d0 (pws c) table (zlength data) current_heap old four len fits));
       [lia|exact occupied].
Qed.
End Pending.
