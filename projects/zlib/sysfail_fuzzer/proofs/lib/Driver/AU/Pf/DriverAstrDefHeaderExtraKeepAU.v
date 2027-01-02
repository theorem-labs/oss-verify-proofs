(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderGrantAU DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderRetainAU DriverAstrRetainedCopyStateAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderExtraCopyA DriverAstrDefHeaderGrantAU DriverAstrDefHeaderPayloadAU DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderRetainAU BufferCopyStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA LibRepA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module Copy:=DefHeaderExtraCopyA.
Section Keep.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(d dx:DS)(s:PStateA)(c:vmc)(m mx:mem)(p:aptrA)(a:Z)(lit:list Z).
Let w:=zlength lit. Let fresh:=(p,a,16+w). Let node:=(key,hb-16,96). Let tail:=node::la. Let head:=fresh::tail.
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let cx:=set_arena c a (mv_live c+(16+w)). Let owned:=P.owned F FB d0 m0 sv r pv key hb before [fresh] la lb er.
Hypotheses (ctx:B.ctx13 resv F FB sv)(positive:0<w)(held:owned R dx s m cx)
 (grant:DriverAstrDefHeaderGrantAU.outcome F FB d c tail lb er w true dx s R m (wz(a+16)))
 (writes:munch [(a+16,a+16+w);(sp-4096,sp)] m mx)(mono:wmono psegsAUS m mx)(mi:mem_inv psegsAUS mx).
Lemma keep : owned R dx s mx cx /\ DriverAstrDeflateNewFrameAU.above F m mx /\
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs).
Proof.
 pose proof ctx as (ok & top & fake & count & reserve). pose proof ok as (_ & floor & depth & ceiling & max & _ & _ & atop & _).
 unfold SAU_DS_FRAME,ARM_STACK_A in top,depth. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
 destruct held as (opened & original & mapped & hh & ht & hb0 & arena & source & fp & ((lo & mid & df) & mark) & fk & history & room).
 pose proof opened as (vat & rel & wf & chain & scratch & heap & ordinary & rest).
 change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G head lb) m) in heap.
 destruct grant as (q & base & eqd & ptr & live & earlier & previous & zero).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_chain_blocks_ofA m (mv_arena cx) dx head chain) as match_ids.
 assert (eqp:p=q) by (unfold arena_blocks_ofA in match_ids;rewrite eqd in match_ids;injection match_ids;trivial). subst q.
 assert (ar:d_arena dx=(p,16+w)::d_arena d) by (rewrite eqd;reflexivity).
 assert (dh:d_h dx=d_h d) by (rewrite eqd;reflexivity). assert (dt:d_t dx=d_t d) by (rewrite eqd;reflexivity).
 assert (db:d_blocks dx=d_blocks d) by (rewrite eqd;reflexivity).
 destruct previous as [(tab & prior) string]. pose proof (conj prior string) as old.
 assert (fixed:MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed tab) HP AI G R dx s m cx head lb er).
 { refine (conj vat (conj rel (conj wf (conj chain (conj scratch (conj heap (conj _ rest))))))).
   eapply (DriverAstrStreamLawsAU.fixed_arena tab);[exact ar|exact dh|exact dt|exact db|exact old]. }
 destruct (DriverAstrRetainedCopyStateAU.keep G R s dx d m mx cx p a w sp tail lb er tab positive site
   ltac:(change (ac_lo F+4096<=sp);lia) ltac:(change (sp<=ac_sp F);lia) fixed old ar dh dt db writes mono mi) as (old' & next & preserve).
 assert (open':MemInvAo LR HP AI G R dx s mx cx head lb er).
 { destruct next as (v & e & f & l & sc & hp & obj & rest0).
   refine (conj v (conj e (conj f (conj l (conj sc (conj hp (conj _ rest0))))))). split;[exists tab;exact (proj1 obj)|exact (proj2 obj)]. }
 pose proof open' as (_ & _ & _ & _ & _ & hp' & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry G R s m p a tail lb w positive heap) as (_ & ptr0 & _ & _ & img & limit & _).
 assert (above:DriverAstrDeflateNewFrameAU.above F m mx).
 { intros x cs end0 end1 oldcell;eapply rw_cells_transport;[exact oldcell|exact writes|exact mono|].
   cbn [disjoint_from];split;[right|split;[right|exact I]];unfold sp in *;lia. }
 assert (closed:MemInvAc LR HP AI G R dx s m cx) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists head,lb,er).
 assert (pr:presFA AI G (winVA G) m mx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact preserve];intros x never;contradiction).
 destruct (DriverAstrDeflateNewFrameAU.keep F FB R dx s m mx cx LR lo mid sv ok ltac:(exact (proj1 (proj2 ctx))) fake count closed df fk above pr) as (frame & fk' & pres).
 assert (base':LR mx before (pws cx) la lb).
 { eapply (DriverAstrInflateHeaderRetainAU.library G R s head lb m mx heap before (pws cx) la R _ _);
     [| |intros b inside;now right;right|exact original|exact mapped|exact hp'|exact (fun _ i=>i)].
   - intros b x inside range. assert (it:In b (ac_lb G++tail++lb)) by (apply in_app_or in inside as [i|i];apply in_or_app;[now left|right;now right]).
     pose proof (Copy.apart G R s m p a tail lb lit b heap it) as diff.
     assert (all:In b (ac_lb G++head++lb)) by (apply in_app_or in it as [i|i];apply in_or_app;[now left|right;now right]).
     destruct (blkA_range AI _ _ _ _ _ _ _ _ heap all) as (bound & _ & upper).
     pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ bound) as (_ & lowb & _).
     split;[apply writes;rewrite Mem.wa_unsigned by lia;cbn [outside];unfold sp,w in *;intuition lia|apply mono].
   - intros x limits. split;[apply writes;rewrite Mem.wa_unsigned by (unfold A_DSLC_LO,A_DSLC_HI in *;lia)|apply mono].
     cbn [outside];unfold A_DSLC_LO,A_DSLC_HI,ATOP_MIN in *;unfold sp in *;intuition lia. }
 split.
 - unfold owned,P.owned. split;[exact open'|]. split;[exact base'|]. split;[exact mapped|]. split;[exact hh|]. split;[exact ht|]. split;[exact hb0|].
   split;[exact arena|]. split;[exact source|]. split;[exact fp|]. split;[split;[now exists lo,mid|apply above;[lia|cbn;lia|exact mark]]|].
   split;[exact fk'|]. split;[eapply B.presFA_trans13;[exact history|exact pres]|exact room].
 - split;[exact above|]. intros cs size oldcell. pose proof (Copy.apart G R s m p a tail lb lit node heap ltac:(apply in_or_app;right;now left)) as apart.
   change (a+(16+zlength lit)<=hb-16 \/ hb-16+96<=a) in apart.
   assert (member:In node (ac_lb G++head++lb)) by (apply in_or_app;right;right;now left).
   pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & end0). change (hb-16+96<=ATOP) in end0.
   eapply rw_cells_transport;[exact oldcell|exact writes|exact mono|]. cbn [disjoint_from]. unfold w,sp in *;split;[lia|split;[left;lia|exact I]].
Qed.
End Keep.
