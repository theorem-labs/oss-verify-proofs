(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateDictionaryCallPreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Section Output.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z)) (er:word) (so oc:Z).
Lemma buffer :
  Heap.MemInvAo LR HP AI F R d s m c LA LBL er -> 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8(wz so)] ->
  0<=oc<=16384 ->
  exists op junk tail,
    In (op,so-16,16400) (Heap.scr_tailA LA) /\
    rw_cells psegsAUS m so [CB (Z.to_nat oc) junk] /\ rw_cells psegsAUS m (so+oc) [CB (Z.to_nat (16384-oc)) tail] /\
    AddrAUS.img_hi<=so-16 /\ so+16384<=ATOP /\ Base.ablk (so-16) (so+16384).
Proof.
 intros (_ & _ & _ & _ & scratch & heap & _) pos out capacity.
 destruct scratch as (_ & _ & _ & _ & prefix & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 &
      layout & _ & cell & _ & _ & _ & raw & _).
 assert (inside: In (p2,a2,16400) (Heap.scr_tailA LA)).
 { unfold Heap.scr_tailA;rewrite layout,length_app;cbn [length].
   replace (length prefix+4-3)%nat with (length prefix+1)%nat by lia.
   rewrite skipn_app,skipn_all2 by lia. replace (length prefix+1-length prefix)%nat with 1%nat by lia;cbn;tauto. }
 assert (in_all: In (p2,a2,16400) (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;exact (Heap.In_scr_tailA _ _ inside)).
 destruct (Heap.blkA_range AI _ _ _ F LA LBL m _ heap in_all) as (block & _ & limit).
 change (Base.ablk a2 (a2+16400)) in block. change (a2+16400<=ATOP) in limit.
 pose proof (Base.ablk_lin _ _ block) as (img & lo & _ & hi).
 pose proof (f_equal bv_unsigned (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ out cell)) as eq.
 rewrite !MState.unsigned_lit in eq by lia. subst so.
 pose proof (rw_cells_split_CB psegsAUS m (a2+16) [] 16384 j2 [] [Z.to_nat oc;Z.to_nat (16384-oc)] raw
    ltac:(cbn [sum_nat];rewrite Nat.add_0_r,<-Z2Nat.inj_add by lia;replace (oc+(16384-oc)) with 16384 by lia;reflexivity)) as pieces.
 cbn [mk_CB_cells app] in pieces.
 lazymatch type of pieces with rw_cells _ _ _ (CB _ ?h::CB _ ?t::_) => set (hd:=h) in pieces;set (tl:=t) in pieces end.
 apply (proj1 (ABytes.rw_cells_app psegsAUS _ _ [CB (Z.to_nat oc) hd] [CB (Z.to_nat (16384-oc)) tl])) in pieces as (first & last).
 replace (Z.of_nat (cells_size [CB (Z.to_nat oc) hd])) with oc in last by
   (cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;reflexivity).
 exists p2,hd,tl. replace (a2+16-16) with a2 by lia. replace (a2+16+16384) with (a2+16400) by lia.
 exact (conj inside (conj first (conj last (conj img (conj limit block))))).
Qed.
Lemma apart op :
  Heap.MemInvAo LR HP AI F R d s m c LA LBL er -> In (op,so-16,16400) (Heap.scr_tailA LA) ->
  forall b, In b (ac_lb F++Heap.lib_arenaA LA++LBL) ->
     ab3_addr b+ab3_size b<=so-16 \/ so+16384<=ab3_addr b.
Proof.
 intros (_ & _ & _ & _ & _ & heap & _) member b hb.
 assert (live:In b (ac_lb F++LA++LBL)).
 { apply in_app_or in hb as [own|more];[apply in_or_app;left;exact own|]. apply in_app_or in more as [lib|extra];
   apply in_or_app;right;apply in_or_app;[left;exact (Heap.In_lib_arenaA _ _ lib)|right;exact extra]. }
 assert (oo:In (op,so-16,16400) (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;exact (Heap.In_scr_tailA _ _ member)).
 pose proof (Heap.scr_neqA AI _ _ _ F LA LBL m _ _ heap member (in_or_app _ _ _ (or_introl (in_map _ _ _ hb)))) as ne.
 pose proof (Heap.blkA_disjoint AI _ _ _ F LA LBL m _ _ heap (Heap.In_LBa_l _ _ _ _ oo) (Heap.In_LBa_l _ _ _ _ live) ne) as ranges.
 destruct b as [[p a] n]. change (so-16+16400<=a \/ a+n<=so-16) in ranges. change (a+n<=so-16 \/ so+16384<=a);lia.
Qed.
End Output.
