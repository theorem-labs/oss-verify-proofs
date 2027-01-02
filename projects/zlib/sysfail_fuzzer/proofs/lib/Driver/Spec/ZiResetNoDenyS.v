(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 InflateSync.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.    
Import ListNotations.
Open Scope Z_scope.

 
Lemma inflateResetH_m_nodeny : forall {ptr} (req garb : Z -> Z -> Z) (ist : inflate_state) (z : zstrm) (d : dstate ptr zt zobj),
  has_deny (ZHooksSFacts.zlog req garb (fun hk => InflateSync.inflateResetH_m hk ist z) d) = false.
Proof.
  intros ptr req garb ist z d.
  unfold ZHooksSFacts.zlog, InflateSync.inflateResetH_m, InflateSync.inflateResetH.
  destruct (Inflate.inflateStateCheck ist); [reflexivity|].
  destruct (negb (is_wbits ist =? is_reqbits ist)); [destruct (is_window_blk ist)|]; reflexivity.
Qed.

 
Lemma inflateReset2_m_nodeny : forall {ptr} (req garb : Z -> Z -> Z) (ist : inflate_state) (z : zstrm) (wb : Z)
    (d : dstate ptr zt zobj),
  has_deny (ZHooksSFacts.zlog req garb (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) = false.
Proof.
  intros ptr req garb ist z wb d.
  unfold ZHooksSFacts.zlog, InflateApi2.inflateReset2_m, Inflate.inflateReset2.
  destruct (Inflate.inflateStateCheck ist); [reflexivity|].
  destruct (wb <? 0); [destruct (wb <? -15)| destruct (wb <? 48)]; cbn [fst snd];
    repeat match goal with
           | |- context [if ?c then _ else _] => destruct c
           | |- context [match is_window_blk ist with _ => _ end] => destruct (is_window_blk ist)
           end; reflexivity.
Qed.
