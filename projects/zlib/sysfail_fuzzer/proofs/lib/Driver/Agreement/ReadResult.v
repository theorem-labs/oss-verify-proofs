(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf GzRunS GzRunFacts SysState
     ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz DinvKeep35 LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdDinvS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Lemma zlift_value : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own
    (R : A -> list N -> Prop) (d0 : DS), 0 <= n -> GzRunFacts.gz_runL n j garb m own R ->
  List.NoDup own -> Forall (fun b => Z.of_N b < d_alloc_n d0) own ->
  0 <= d_alloc_n d0 -> SysState.sys_wf (zt_sys (d_t d0)) -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m)
     (fun a _ => exists kept, R a kept /\ List.NoDup kept).
Proof.
  intros A n j garb m own R d0 Hn RL NDo Lo Ha Hwf Hroom.
  destruct (RL (ZHooksS.gs0 d0) Hwf) as (a0 & g0 & es & E0 & _ & _ & _ & Ev & _ & Nt & _ & _ & _ & HR).
  cbn [ZHooksS.gs0 ZHooksS.gs_tick] in Ev.
  destruct (DinvKeepGz.events_ids _ _ _ _ Ev ltac:(lia) ltac:(lia)) as [Fz NDz].
  assert (NDk : List.NoDup (GzRunS.gz_kept own es)).
  { apply DinvKeep35.gz_kept_nodup. apply NoDup_app; [exact NDo| exact NDz|].
    intros x Hx Hz. pose proof (proj1 (Forall_forall _ _) Lo x Hx) as H1. pose proof (proj1 (Forall_forall _ _) Fz x Hz) as H2.
    cbv beta in H1, H2. lia. }
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a g]|bs k|code|k] eqn:Em; try discriminate E0.
  injection E0 as Ea Eg. subst a0 g0.
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bind. apply dT_ret.
  intros d ->.
  exists (GzRunS.gz_kept own es). exact (conj HR NDk).
Qed.
