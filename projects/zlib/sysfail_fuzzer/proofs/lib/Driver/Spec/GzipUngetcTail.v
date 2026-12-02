(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzUngetcRunS ZHooksS.
Local Open Scope Z_scope.
Definition space g : Prop := gz_mode g=GZ_READ /\ 0<gz_size g /\ 0<=gz_have g<2*gz_size g.

Lemma space_at_entry g : GzipBufferedUngetc.initialized g -> space g.
Proof. intros (mode & _ & _ & size & room & _);exact (conj mode (conj size room)). Qed.

Lemma outcome ch g (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  0<=ch -> space g -> GzUngetcRunS.ug_tail ch (0,g) hk gh=Prog.MRet (GzipBufferedUngetc.result ch g,gh).
Proof.
  intros positive (_ & _ & room). unfold GzUngetcRunS.ug_tail,GzipBufferedUngetc.result,GzipBufferedUngetc.pushed.
  cbn [fst snd]. rewrite (proj2 (Z.ltb_ge ch 0) positive). destruct (gz_have g=?0);[reflexivity|].
  rewrite (proj2 (Z.eqb_neq (gz_have g) (2*gz_size g)) ltac:(lia));reflexivity.
Qed.
