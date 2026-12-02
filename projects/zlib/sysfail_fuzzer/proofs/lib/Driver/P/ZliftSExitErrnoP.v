(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts ZLiftSFacts SpineTall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftSFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Definition zliftS_exit_implM_errno_stmt : Prop :=
  forall (segs : list Segment) {A} (garb : Z -> Z -> Z) (m : gzhooks zgS -> SM zgS A) (d0 : DS) (a : A) (g : zgS)
         (s0 : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    m (hooksS garb) (gs0 d0) = Prog.MRet (a, g) ->
    implM segs (@zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
    implM segs (@zliftS PState bptr raw_malloc raw_free A garb m d0) s0
      (fun r s' ms' => Q r s' ms' /\ fst r = a /\ ZliftSExitP.zexit_shape d0 (snd r) /\ d_alloc_n (snd r) = gs_tick g
                       /\ ps_so s' = ps_so s0 /\ zt_errno (d_t (snd r)) = gs_errno g) ms.

Lemma zliftS_exit_implM_errno : zliftS_exit_implM_errno_stmt.
Proof.
  intros segs A garb m d0 a g s0 Q ms E H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (Ea & (ps & L & Ed) & Es)]. cbn [fst snd] in *. subst a' d'.
  split; [exact HQ|]. split; [reflexivity|]. split; [unfold ZliftSExitP.zexit_shape; destruct d0; reflexivity|].
  split; [reflexivity|]. split; [exact Es|]. apply ZLiftSFactsP.zapplyS_errno.
Qed.
