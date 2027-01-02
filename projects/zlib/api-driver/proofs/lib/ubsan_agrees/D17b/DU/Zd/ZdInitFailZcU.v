(*         (C2, deflateInit2_ at zlib's own hooks;          ): the table's view of the four array pointers deflateInit2_
   adds, as deflateEnd's zc walk (ZdEndWalk1ZU.dptr: the pointer is the block itself) reads them:             's
   ZdInitFailU.nb5_dptr_* at ZdInitLibHzU.oval_hz 0 (zcalloc puts no header before the block). The entries and blocks
   ([ZdInitFailU.nb5] / [nl5]) and every other fact of ZdInitFailU are hook-free and used as they are. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdInitModelU ZdInitLibU ZdInitFailU ZdInitLibHzU ZdEndWalk1ZU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section NB.
  Variables (ow op oh ob : option (bptr * Z * list byte)) (n : Z) (q0 : bptr) (A0 rW rH rB r1 : Z).
  Hypothesis N0 : 0 <= n.

  Local Notation nb5 := (ZdInitFailU.nb5 ow op oh ob n q0 rW rH rB r1).
  Local Notation nl5 := (ZdInitFailU.nl5 ow op oh ob q0 A0 rW rH rB r1).

  Ltac neqN := intros E; apply Z2N.inj in E; lia.

  Ltac bm := cbn [ZdInitFailU.nb5 ZdInitFailU.nl5 ZdInitFailU.onb ZdInitLibU.oblkI ZdInitLibU.isnone ZdInitModelU.ob
                  ZdInitLibHzU.oval_hz ZdEndWalk1ZU.dptr app bmap];
    repeat match goal with
           | |- context [(?x =? ?x)%N] => rewrite (N.eqb_refl x)
           | |- context [(?x =? ?y)%N] => rewrite (proj2 (N.eqb_neq x y)) by neqN
           end.

  Ltac dp := intros bl L; unfold ZdInitFailU.nb5, ZdInitFailU.nl5, ZdEndWalk1ZU.dptr;
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; (split; [reflexivity| cbn [blk_addr fst snd]; lia]).

  Lemma nb5_dptr_w_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone ow) (n + 1)) (ZdInitLibHzU.oval_hz 0 ow).
  Proof. dp. Qed.

  Lemma nb5_dptr_p_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone op) (n + 2)) (ZdInitLibHzU.oval_hz 0 op).
  Proof. dp. Qed.

  Lemma nb5_dptr_h_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone oh) (n + 3)) (ZdInitLibHzU.oval_hz 0 oh).
  Proof. dp. Qed.

  Lemma nb5_dptr_b_zc : forall bl L, ZdEndWalk1ZU.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone ob) (n + 4)) (ZdInitLibHzU.oval_hz 0 ob).
  Proof. dp. Qed.
End NB.
