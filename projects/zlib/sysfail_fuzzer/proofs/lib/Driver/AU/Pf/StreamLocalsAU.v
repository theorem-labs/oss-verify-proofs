(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU SerializerGeometryAU SerializerSetupAU DescriptorCellsAU ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Definition len_slot (deflate:bool) := if deflate then 160 else 176.
Definition tag_slot (deflate:bool) := if deflate then 112 else 96.
Definition asan_cell f m k n := rw_cells psegsAUS m (f+8*k) [C4(wz n)] /\
 rw_cells psegsAUS m (shadow_of f+k) [C1(Z_to_bv 8 4)].
Definition live (deflate:bool) f m pend bits len :=
 asan_cell f m (if deflate then 20 else 22) len /\
 (if deflate then asan_cell f m 16 pend /\ asan_cell f m 18 bits else True).
Lemma initial {rc:runConstT} m sp f d k : SerializerSetupAU.storage m sp f d -> In k [12;14;16;18;20;22] ->
 exists b w sh, rw_cells psegsAUS m (f+8*k) [C1 b] /\ rw_cells psegsAUS m (f+8*k) [C4 w] /\
 rw_cells psegsAUS m (shadow_of f+k) [C1 sh].
Proof.
 intros ((bytes & B) & SH & _) cases. cbn [In] in cases. assert (T:4<=k<36) by intuition lia. set (j:=Z.to_nat (8*k-24)).
 assert (J:Z.of_nat j=8*k-24) by (unfold j;rewrite Z2Nat.id by lia;lia).
 destruct (DescriptorCellsAU.word1 m (f+24) 480 bytes j B ltac:(lia)) as (b & B1).
 destruct (DescriptorCellsAU.word4 m (f+24) 480 bytes j B ltac:(lia)) as (w & B4).
 exists b,w. replace (f+24+Z.of_nat j) with (f+8*k) in B1,B4 by lia.
 set (j':=Z.to_nat k). assert (J':Z.of_nat j'=k) by (unfold j';rewrite Z2Nat.id by lia;lia).
 assert (Found:exists sh, rw_cells psegsAUS m (shadow_of f+k) [C1 sh]).
 { repeat destruct cases as [<-|cases];try contradiction.
   all: lazymatch goal with |-exists _,rw_cells _ _ (_+?off) _ =>
    eexists;exact (ASpKitBSAU.rw_cells_takeSAU _ _ _ 1 (ASpKitBSAU.rw_cells_skipSAU _ _ _ ltac:(let n:=eval vm_compute in (Z.to_nat off) in exact n) SH)) end. }
 destruct Found as (sh & X);exists sh;auto.
Qed.
Section Preserve.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (L:ABase.alayout) (st:AsanCtrl.astate) (LB:list ABase.ablock)
 (R:footprint) (SPF f S lo W:Z) (initial:mem) (hdr:word)(sav:list cell).
Let sp:=SPF + -160.
Let frame:=St.frame AI L st LB R SPF f S lo W initial hdr sav.
Hypothesis AL:f mod 64=0. Hypothesis GE:Ge.geom SPF f S lo W.
Lemma through_call df acc m m' pend bits len : frame acc m -> live df f m pend bits len ->
 munch (Ge.child L SPF S lo) m m' -> FrameA.fk_keep (fb f::LB) m m' -> live df f m' pend bits len.
Proof.
 intros FR C MU FK. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR) as PR.
 assert (one : forall k n, 0<=k<60 -> asan_cell f m k n -> asan_cell f m' k n).
 { intros k n RK [D SH];split.
   all:eapply St.child_cell with (SPF:=SPF)(f:=f)(s:=acc)(sav:=sav);[exact AL|exact GE|exact PR|eassumption|exact MU|exact FK|].
   - left;change (f<=f+8*k /\ f+8*k+4<=f+512);lia.
   - right;left;change (shadow_of f<=shadow_of f+k /\ shadow_of f+k+1<=shadow_of f+64);lia. }
 destruct df.
 - destruct C as [A [B C]]. split;[eapply one;[lia|exact A]|]. split; eapply one;first [lia|eassumption].
 - destruct C as [A _]. split;[eapply one;[lia|exact A]|exact I].
Qed.
Lemma through_munch df W0 m m' p b n : live df f m p b n -> munch W0 m m' -> wmono psegsAUS m m' ->
 (forall k, In k (if df then [16;18;20] else [22]) -> disjoint_from W0 (f+8*k) 4 /\ disjoint_from W0 (shadow_of f+k) 1) ->
 live df f m' p b n.
Proof.
 intros C MU WM SEP.
 assert (one : forall k n, In k (if df then [16;18;20] else [22]) -> asan_cell f m k n -> asan_cell f m' k n).
 { intros k v IN [D SH]. specialize(SEP _ IN) as [DATA SHA]. split;eapply rw_cells_transport;first [eassumption|exact DATA|exact SHA]. }
 destruct df.
 - destruct C as [A [B C]]. split;[eapply one;[simpl;tauto|exact A]|]. split; eapply one;first [simpl;tauto|eassumption].
 - destruct C as [A _]. split;[eapply one;[simpl;tauto|exact A]|exact I].
Qed.
End Preserve.
