(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block := (aptrA*Z*Z)%type.
Section Buffers.
Context {rc:runConstT}.
Definition keeps (blocks:list block) (m mx:mem) :=
 forall b a cs,In b blocks -> ab3_addr b<=a -> a+Z.of_nat(cells_size cs)<=ab3_addr b+ab3_size b ->
 rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs.
Lemma move (blocks q:list block) (m mx:mem) o ptr :
 keeps blocks m mx -> incl q blocks -> HeaderRangesA.obufA q o ptr m -> HeaderRangesA.obufA q o ptr mx.
Proof.
 intros preserved inc. destruct o as [bytes|];[|exact (fun h=>h)].
 intros (p & a & -> & -> & cell & chars & size). exists p,a.
 split;[reflexivity|]. split;[reflexivity|]. split;[|exact (conj chars size)].
 eapply (preserved (p,a,16+zlength bytes));[apply inc;now left|cbn;lia| |exact cell].
 cbn [cells_size csize ab3_addr ab3_size fst snd];unfold zlength;lia.
Qed.
Variables (header:block)(pre extra:list block)(m mx:mem).
Lemma order qc qn qe :
 pre++[header]=qc++qn++qe++[header] -> pre=qc++qn++qe.
Proof. intro eq;apply (app_inv_tail [header] pre (qc++qn++qe));now rewrite <-!app_assoc. Qed.
Lemma comment ex nm val ep np ptr :
 HeaderRangesA.a8A_bufsA (pre++[header]) header m ex nm None ep np 0 ->
 keeps pre m mx -> HeaderRangesA.obufA extra val ptr mx ->
 HeaderRangesA.a8A_bufsA ((extra++pre)++[header]) header mx ex nm val ep np ptr.
Proof.
 intros (qe & qn & qc & eq & e & n & -> & _) same new.
 apply order in eq. cbn [app] in eq.
 exists qe,qn,extra. split;[rewrite eq;now rewrite <-!app_assoc|]. split.
 - eapply (move pre);[exact same|rewrite eq;intros b h;apply in_or_app;now right|exact e].
 - split;[|exact new]. eapply (move pre);[exact same|rewrite eq;intros b h;apply in_or_app;now left|exact n].
Qed.
Lemma name ex val ep ptr :
 HeaderRangesA.a8A_bufsA (pre++[header]) header m ex None None ep 0 0 ->
 keeps pre m mx -> HeaderRangesA.obufA extra val ptr mx ->
 HeaderRangesA.a8A_bufsA ((extra++pre)++[header]) header mx ex val None ep ptr 0.
Proof.
 intros (qe & qn & qc & eq & e & (-> & _) & -> & _) same new.
 apply order in eq. cbn [app] in eq.
 exists qe,extra,[]. split;[rewrite eq;now rewrite <-!app_assoc|]. split.
 - eapply (move pre);[exact same|now rewrite eq|exact e].
 - exact (conj new (conj eq_refl eq_refl)).
Qed.
End Buffers.
