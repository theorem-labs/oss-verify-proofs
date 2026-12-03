(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzUngetcRunS ZHooksS.
Local Open Scope Z_scope.

Definition stopped ch h := gz_again h=0 /\ ((gz_err h<>0 /\ gz_err h<>(-5) /\ gz_size h=0) \/ (gz_skip h=0 /\ ch<0)).
Lemma decide_stopped ch h : {stopped ch h}+{~stopped ch h}.
Proof.
  unfold stopped. destruct (Z.eq_dec (gz_again h) 0) as [clear|again];[|right;tauto].
  destruct (Z.eq_dec (gz_skip h) 0) as [zero|pending],(Z_lt_dec ch 0) as [neg|pos];[left;tauto| | |];
    destruct (Z.eq_dec (gz_err h) 0),(Z.eq_dec (gz_err h) (-5)),(Z.eq_dec (gz_size h) 0);
    first [left;intuition lia|right;intuition lia].
Qed.

Lemma stopped_return sf fuel ch h (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  stopped ch h -> GzUngetcRunS.ug_rest sf fuel ch h hk gh=Prog.MRet((-1,h),gh).
Proof.
  intros [clear [serious|[skip neg]]];unfold GzUngetcRunS.ug_rest;rewrite clear,Z.eqb_refl.
  - destruct serious as (err & buf & zero). unfold GzReadM.gz_serious;change ZIface.Z_OK with 0;change ZIface.Z_BUF_ERROR with (-5).
    rewrite (proj2 (Z.eqb_neq _ _) err),(proj2 (Z.eqb_neq _ _) buf),zero,Z.eqb_refl;reflexivity.
  - destruct (GzReadM.gz_serious h && true && (gz_size h=?0))%bool;[reflexivity|].
    unfold GzUngetcRunS.ug_ac;rewrite clear,Z.eqb_refl;cbn [negb ZIface.sbind ZIface.sret].
    change (GzUngetcRunS.ug_after_ac sf fuel ch h hk gh=Prog.MRet((-1,h),gh)).
    unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp;rewrite skip,Z.eqb_refl.
    change (GzUngetcRunS.ug_tail ch (0,h) hk gh=Prog.MRet((-1,h),gh)).
    unfold GzUngetcRunS.ug_tail;cbn;rewrite (proj2 (Z.ltb_lt _ _) neg);reflexivity.
Qed.
