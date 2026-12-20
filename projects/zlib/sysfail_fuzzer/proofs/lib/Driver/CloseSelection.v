(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.

Local Open Scope Z_scope.

Definition selected c i n p :=
 nth_error (mv_h c) (N.to_nat i)=Some (K_GZ,p,n) /\
 forall j n', (j<16)%nat -> nth_error (mv_h c) j=Some (K_GZ,p,n') -> j=N.to_nat i.

Lemma unique d c i e g p : ShadowGzipHandle.source d c i e g p ->
 hs_rel LibRepA.hpA (d_h d) (mv_h c) -> length (d_h d)=16%nat ->
 LibRepA.slot_words_apartA (d_h d) (ArmStmtSA.pws c) -> selected c i (h_n e) p.
Proof.
 intros (range & si & hn & hk & hg & eq & ptr) hr dl apart. rewrite nthN_nth in eq. rewrite nthN_nth in ptr.
 pose proof (hs_rel_length _ _ _ hr) as len.
 pose proof (hs_rel_nth _ _ _ (N.to_nat i) h_empty hzero hr ltac:(lia)) as row.
 assert (ib:(N.to_nat i<length (mv_h c))%nat) by lia. pose proof (nth_error_nth' (mv_h c) hzero ib) as at_i.
 destruct (nth (N.to_nat i) (mv_h c) hzero) as [[ki pi] ni] eqn:entry.
 rewrite eq in row. cbn in row. destruct row as [-> [_ [_ ->]]].
 assert (pi=p).
 { assert (nth_error (ArmStmtSA.pws c) (N.to_nat i)=Some pi) as pi_i by (unfold ArmStmtSA.pws;rewrite nth_error_map,at_i;reflexivity).
   rewrite (nth_error_nth _ _ 0 pi_i) in ptr. exact ptr. }
 subst pi. split;[now rewrite <-hk|]. intros j n' js hit.
 destruct (Nat.eq_dec j (N.to_nat i)) as [same|different];[exact same|exfalso].
 pose proof (hs_rel_nth _ _ _ j h_empty hzero hr ltac:(lia)) as row_j.
 rewrite (nth_error_nth _ _ hzero hit) in row_j. cbn in row_j.
 assert (alive:h_p (nth j (d_h d) h_empty)<>None).
 { intro no;rewrite no in row_j. cbn [LibRepA.hpA] in row_j. intuition lia. }
 assert (neq:=apart (N.to_nat i) j ltac:(lia) js ltac:(congruence)
    ltac:(rewrite eq,hg;discriminate) alive ltac:(intros [[fd hf] _];rewrite eq,hg in hf;discriminate)).
 apply neq. rewrite ptr. symmetry. apply nth_error_nth with (l:=ArmStmtSA.pws c).
 unfold ArmStmtSA.pws. rewrite nth_error_map,hit. reflexivity.
Qed.

Lemma mode d c i e g p : ShadowGzipHandle.source d c i e g p -> length (d_h d)=16%nat -> ZtInvU.ztinv d ->
 (GzStateS.gz_mode g=GzStateS.GZ_READ /\ h_n e=GZ_R) \/ (GzStateS.gz_mode g=GzStateS.GZ_WRITE /\ h_n e=GZ_W).
Proof.
 intros (_ & si & _ & _ & hg & eq & _) len zt.
 assert (slot:ZtInvU.GZ_SLOT_MODE d) by (unfold ZtInvU.ztinv in zt;tauto).
 apply slot;[rewrite <-eq,nthN_nth;apply nth_In;lia|exact hg].
Qed.
