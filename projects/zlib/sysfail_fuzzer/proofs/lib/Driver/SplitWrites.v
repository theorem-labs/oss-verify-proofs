(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
Import ListNotations. Local Open Scope Z_scope.
 
Lemma split_writes segs lo hi lo' hi' m m' :
  munch [(lo,hi);(lo',hi')] m m' -> wmono segs m m' -> mem_inv segs m -> mem_inv segs m' ->
  exists mid, munch [(lo,hi)] m mid /\ munch [(lo',hi')] mid m' /\
    wmono segs m mid /\ wmono segs mid m' /\ mem_inv segs mid.
Proof.
  intros keep wm inv inv'.
  set (inside := fun x:word => ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi))%bool).
  set (mid := fun x => if inside x then m' x else m x).
  exists mid. split.
  - intros x (not_inside & _); unfold mid, inside; destruct (Z.leb_spec0 lo (bv_unsigned x));
      destruct (Z.ltb_spec0 (bv_unsigned x) hi);cbn;try lia;reflexivity.
  - split.
    + intros x (outside' & _). unfold mid,inside. destruct (Z.leb_spec0 lo (bv_unsigned x));
        destruct (Z.ltb_spec0 (bv_unsigned x) hi);cbn;try reflexivity;apply keep;cbn [outside];tauto || intuition lia.
    + split.
      * intros x can. unfold wview,mid. destruct (inside x);[apply (wm x can)|exact can].
      * split.
        -- intros x can. unfold wview,mid in can. destruct (inside x);[exact can|apply (wm x can)].
        -- intros x b atx. unfold mid in atx. destruct (inside x);[exact (inv' _ _ atx)|exact (inv _ _ atx)].
Qed.
