(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillFacts ZLiftFacts.
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

Lemma In_blk_removeA (x b : N) (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))) : In x (map fst (blk_remove b bs)) -> In x (map fst bs).
Proof.
  induction bs as [|[b' pq] bs IH]; cbn; intros Hin; [exact Hin|].
  destruct (b' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.

Lemma ids_ok_removeA b (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))) n : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok bs n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok (blk_remove b bs) n.
Proof.
  induction bs as [|[b' pq] bs IH]; cbn; intros [F D]; [split; constructor|].
  apply Forall_cons_iff in F as [F1 F2]. inversion D as [|x l D1 D2]; subst.
  destruct (b' =? b)%N; [split; [exact F2| exact D2]|].
  destruct (IH (conj F2 D2)) as [F' D']. split; [constructor; [exact F1| exact F']|].
  cbn [map fst]. constructor; [| exact D']. intros Hin. apply D1. exact (In_blk_removeA _ b _ Hin).
Qed.

Lemma ids_ok_rapply_freesA : forall l ps (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))) n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.frees_onlyZ l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok bs n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps bs) n.
Proof.
  induction l as [|e l IH]; intros ps bs n Hl Hb; cbn; [exact Hb|].
  apply Forall_cons_iff in Hl as [He Hl]. destruct e as [b r| tk| b]; [destruct He| apply IH; assumption|].
  apply IH; [exact Hl|]. destruct (blk_lookup b bs); [apply ids_ok_removeA; exact Hb| exact Hb].
Qed.

Lemma dinv_zapplyA : forall l ps (d : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.frees_onlyZ l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.zapplyA l ps (d_alloc_n d) d).
Proof.
  intros l ps d Hl [W L A H00 HBY HID]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.zapplyA. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption.
  apply ids_ok_rapply_freesA; [exact Hl| exact HID].
Qed.

Lemma deflateEnd_runSA : forall z ds (d : DSA), exists r,
  (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z)) (hooksD req_fa G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
  = Prog.MRet (r, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.dend_log ds ++ [])).
Proof.
  intros z ds d. destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [r Hr].
  exists r. cbv beta. rewrite Hr. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.dend_log. destruct (deflateStateCheck ds); reflexivity.
Qed.

Lemma inflateEnd_runSA : forall z st (d : DSA), exists r,
  (fun hk => inflateEnd_m hk st (mkZCall [] 0 z)) (hooksD req_fa G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
  = Prog.MRet (r, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.iend_log st ++ [])).
Proof.
  intros z st d. destruct (inflateEnd_log req_fa G0 st (mkZCall [] 0 z) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [r Hr].
  exists r. cbv beta. rewrite Hr. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.iend_log. destruct (inflateStateCheck st); reflexivity.
Qed.
