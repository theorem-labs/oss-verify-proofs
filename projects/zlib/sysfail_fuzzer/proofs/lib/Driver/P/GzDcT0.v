(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP ZliftSKitP ZliftSeqDP GzZrC5.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Lemma post_by_run : forall {A} (M : GH -> ZIface.SM ZHooksS.zgS A) (d : DS) (st : PState)
    (Q1 Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state)
    (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev),
  M (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)
  = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 M d) st Q1 ms ->
  (forall (d1 : DS) (st1 : PState) (ms1 : machine_state), Q1 (a1, d1) st1 ms1 ->
     DState.d_alloc_n d1 = t1 -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) s1) e1 ->
     Q (a1, d1) st1 ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 M d) st Q ms.
Proof.
  intros A M d st Q1 Q ms a1 t1 s1 e1 l1 RUN W K.
  apply (GzZrC5.zliftS_run_eq M (fun hk => ZIface.sbind (M hk) (fun a => (fun (a : A) (_ : GH) => ZIface.sret a) a hk))
           d st Q ms).
  { cbv beta. unfold ZIface.sbind. rewrite RUN. reflexivity. }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS A A ZHooksD.G0 M (fun (a : A) (_ : GH) => ZIface.sret a) d
           a1 t1 s1 e1 l1 a1 t1 s1 e1 [] st Q1 Q ms RUN).
  - intros l. reflexivity.
  - exact W.
  - intros d1 st1 ms1 HQ Ea Es Ec Et _.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS A ZHooksD.G0 a1 d1 st1 Q ms1)).
    apply implM_ret. apply evt_done. exact (K d1 st1 ms1 HQ Ea Es Ec Et).
Qed.
