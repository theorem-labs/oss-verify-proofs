(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzGrowS_proof GzReadM GzRdOpsM GzUngetcRunS GzipBufferedUngetc ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdRunWP.
Local Open Scope Z_scope.
Definition direct g := GzipBufferedUngetc.initialized g /\ (0<gz_have g -> 0<gz_next g).
Lemma decide_direct g : {direct g}+{~direct g}.
Proof.
  unfold direct,GzipBufferedUngetc.initialized.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|no];[|right;tauto].
  destruct (Z.eq_dec (gz_again g) 0) as [again|no];[|right;tauto].
  destruct (Z.eq_dec (gz_skip g) 0) as [skip|no];[|right;tauto].
  destruct (Z_lt_dec 0 (gz_size g)) as [size|no];[|right;tauto].
  destruct (Z_le_dec 0 (gz_have g)) as [have|no];[|right;tauto].
  destruct (Z_lt_dec (gz_have g) (2*gz_size g)) as [room|no];[|right;tauto].
  destruct (Z_lt_dec 0 (gz_have g)) as [positive|empty].
  - destruct (Z_lt_dec 0 (gz_next g));[left|right];tauto.
  - destruct (Z.eq_dec (gz_how g) LOOK);[right|left];tauto.
Qed.
Lemma outcome ch g (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  0<=ch -> GzipBufferedUngetc.initialized g ->
  GzUngetcRunS.ug_tail ch (0,g) hk gh=Prog.MRet (GzipBufferedUngetc.result ch g,gh).
Proof.
  intros positive (_ & _ & _ & _ & room & _). unfold GzUngetcRunS.ug_tail,GzipBufferedUngetc.result,GzipBufferedUngetc.pushed.
  cbn [fst snd]. rewrite (proj2 (Z.ltb_ge ch 0) positive). destruct (gz_have g=?0);[reflexivity|].
  rewrite (proj2 (Z.eqb_neq (gz_have g) (2*gz_size g)) ltac:(lia));reflexivity.
Qed.
Lemma owned ch g : gz_self (GzipBufferedUngetc.pushed ch g)=gz_self g /\ gz_blks (GzipBufferedUngetc.pushed ch g)=gz_blks g.
Proof.
  unfold GzipBufferedUngetc.pushed. destruct (gz_have g=?0).
  - split;[|apply GzRdRunWP.rdw_blks_push_empty]. unfold GzRdOpsM.gz_push_empty,GzRdOpsM.gz_put_out,GzRdOpsM.gz_map_out;destruct (gz_out g) as [[k xs]|];reflexivity.
  - rewrite GzRdRunWP.rdw_blks_push. destruct (gz_next g=?0).
    + split;[|apply GzRdRunWP.rdw_blks_slide]. unfold GzRdOpsM.gz_push,GzRdOpsM.gz_slide,GzRdOpsM.gz_put_out,GzRdOpsM.gz_map_out.
      destruct (gz_out g) as [[k xs]|];reflexivity.
    + split;[|reflexivity]. unfold GzRdOpsM.gz_push,GzRdOpsM.gz_put_out,GzRdOpsM.gz_map_out;destruct (gz_out g) as [[k xs]|];reflexivity.
Qed.

Lemma bounded n g h : n<=65536 -> GzBoundS.gz_runU (n-1) g -> GzReadM.gz_rhinv g -> GzReadM.gz_rhinv h ->
  GzBoundS.gz_lowU h -> gz_pos h+gz_skip h<=gz_pos g+gz_skip g -> gz_have h<2*gz_size h -> GzBoundS.gz_bndU h.
Proof.
  intros steps [_ total] prior current low high room. split;[exact low|].
  pose proof (proj1 (GzGrowS_proof.rhinv_have g prior)). pose proof (GzReadM.gz_rhinv_want h current).
  unfold GzBoundS.gz_sum,GzBoundS.GZ_BND,GzBoundS.GZ_STEP in *;lia.
Qed.
