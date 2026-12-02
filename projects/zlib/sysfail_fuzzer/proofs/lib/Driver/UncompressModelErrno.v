(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLogU2D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateHead Prog.

Local Open Scope Z_scope.

Lemma before_window errno tick schedule config n :
  n < tick + 2 -> ZcLogU2D.u2cell errno tick schedule config n = errno.
Proof.
  intro bound. unfold ZcLogU2D.u2cell. rewrite (proj2 (Z.eqb_neq n (tick + 2)) ltac:(lia)). reflexivity.
Qed.

Definition after_init {ptr} (entry : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (errno : word) :=
  if DslState.aef_bit (DState.d_sched32 entry) (DslState.sched_ext (DState.d_cfg entry)) (DState.d_alloc_n entry)
  then Z_to_bv 64 12 else errno.

Definition at_tick {ptr} (entry : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) errno counter :=
  ZcLogU2D.u2cell (after_init entry errno) (DState.d_alloc_n entry) (DState.d_sched32 entry) (DState.d_cfg entry) counter.

Lemma full_run {ptr} (entry : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) errno capacity bytes n result ghost :
  0 <= DState.d_alloc_n entry -> DState.d_alloc_n entry + 2 < 2^32 ->
  InflateHead.uncompress2_hm InflateState.ivar_16 (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) capacity bytes n
    (ZHooksD.mkG (DState.d_alloc_n entry) (DState.d_sched32 entry) (DState.d_cfg entry) nil) = Prog.MRet (result, ghost) ->
  at_tick entry errno (ZHooksD.zg_tick ghost) =
  (if ZHooksS.has_deny (ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0
       (fun hk => InflateHead.uncompress2_hm InflateState.ivar_16 hk capacity bytes n) entry)
   then Z_to_bv 64 12 else errno).
Proof.
  intros start fits run. unfold ZHooksSFacts.zlog. cbv beta. rewrite run. cbn [ZHooksD.zg_log].
  rewrite (ZcLogU2D.zlu2_whole_den _ _ _ _ _ _ _ _ start fits run).
  unfold at_tick, after_init. apply ZcLogU2D.zlu2_exit_cell; assumption.
Qed.
