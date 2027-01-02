(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitModelP ZdInitLibP ZdInitFailP ZdInitLibHzP ZdEndWalk1ZP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1ZU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
 
Open Scope Z_scope.

Section NB.
  Variables (ow op oh ob : option (bptr * Z * list byte)) (n : Z) (q0 : bptr) (A0 rW rH rB r1 : Z).
  Hypothesis N0 : 0 <= n.

  Local Notation nb5 := (ZdInitFailP.nb5 ow op oh ob n q0 rW rH rB r1).
  Local Notation nl5 := (ZdInitFailP.nl5 ow op oh ob q0 A0 rW rH rB r1).

  Ltac neqN := intros E; apply Z2N.inj in E; lia.

  Ltac bm := cbn [ZdInitFailP.nb5 ZdInitFailP.nl5 ZdInitFailP.onb ZdInitLibP.oblkI ZdInitLibP.isnone ZdInitModelP.ob
                  ZdInitLibHzP.oval_hz ZdEndWalk1ZU.dptr app bmap OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap];
    repeat match goal with
           | |- context [(?x =? ?x)%N] => rewrite (N.eqb_refl x)
           | |- context [(?x =? ?y)%N] => rewrite (proj2 (N.eqb_neq x y)) by neqN
           end.

  Ltac dp := intros bl L; unfold ZdInitFailP.nb5, ZdInitFailP.nl5, ZdEndWalk1ZU.dptr;
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; (split; [reflexivity| cbn [blk_addr fst snd]; lia]).

  Lemma nb5_dptr_w_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone ow) (n + 1)) (ZdInitLibHzP.oval_hz 0 ow).
  Proof. dp. Qed.

  Lemma nb5_dptr_p_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone op) (n + 2)) (ZdInitLibHzP.oval_hz 0 op).
  Proof. dp. Qed.

  Lemma nb5_dptr_h_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone oh) (n + 3)) (ZdInitLibHzP.oval_hz 0 oh).
  Proof. dp. Qed.

  Lemma nb5_dptr_b_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone ob) (n + 4)) (ZdInitLibHzP.oval_hz 0 ob).
  Proof. dp. Qed.
End NB.
