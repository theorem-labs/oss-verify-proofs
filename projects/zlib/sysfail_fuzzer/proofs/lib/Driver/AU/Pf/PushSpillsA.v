(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushCursorLayoutA SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA ArmReadLemA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Layout:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorLayoutA. Module Frame:=Layout.Frame.
Section Saved.
Context {rc:runConstT} (F:actxA) (pv inp outp:Z) (bytes:list Z) (cap:N).
Let sp:=ac_s1 F. Let count:=Z.of_N cap. Let size:=zlength bytes. Let shi:=shadow_of (pv+8). Let sho:=shadow_of (pv+32).
Definition slots m := rw_cells psegsAUS m (sp+24) [C8 (wz size)] /\
 rw_cells psegsAUS m (sp+64) [C8 (wz shi)] /\ rw_cells psegsAUS m (sp+56) [C8 (wz sho)] /\
 rw_cells psegsAUS m (sp+72) [C8 (wz (pv+32))] /\ rw_cells psegsAUS m (sp+32) [C8 (wz (shadow_of (pv+24)))] /\
 rw_cells psegsAUS m (sp+40) [C8 (wz (shadow_of pv))] /\ rw_cells psegsAUS m (sp+48) [C8 (wz (pv+24))].
Lemma written m dst : pv+112<=sp -> Frame.stores (Layout.writes F pv inp outp bytes cap) m dst -> slots dst.
Proof.
 intros below trace. unfold slots. repeat lazymatch goal with |- _ /\ _=>split end.
 all: lazymatch goal with |- rw_cells _ _ ?a [?val] => apply (Frame.stored _ _ _ (a,val) trace) end.
 all: cbn [Layout.writes Layout.prefix Layout.last app In];first [solve [left;cbn;intuition congruence]|idtac].
 all: intros f member;repeat destruct member as [<-|member];try contradiction;unfold Frame.window;cbn [fst snd csize];first [left;reflexivity|right;unfold sp in *;lia].
Qed.
Lemma transport m mx : (forall a value,sp<=a -> rw_cells psegsAUS m a [C8 value] -> rw_cells psegsAUS mx a [C8 value]) -> slots m -> slots mx.
Proof. intros keep (a & b & c & d & e & f & g). unfold slots;repeat lazymatch goal with |- _ /\ _=>split end;eapply keep;first [lia|eassumption]. Qed.
Lemma capacity_spill m dst : pv+112<=sp -> Frame.stores (Layout.writes F pv inp outp bytes cap) m dst ->
 rw_cells psegsAUS m (sp+80) [C8 (wz count)] -> rw_cells psegsAUS dst (sp+80) [C8 (wz count)].
Proof.
 intros below trace saved. apply (Frame.stored _ _ _ (sp+80,C8 (wz count)) trace);[now right|].
 cbn [Layout.writes Layout.prefix Layout.last app In];intros f member;repeat destruct member as [<-|member];try contradiction;
 unfold Frame.window;cbn [fst snd csize];right;unfold sp in *;lia.
Qed.
End Saved.
Section Mark.
Context {rc:runConstT} (F:actxA) (slot:N) (m mx:mem).
Let sp:=ac_s1 F. Let v:=V_A F.
Lemma marked_stack : actx_okA F -> ac_lo F<=sp -> (slot<16)%N -> munch [(v+192,v+576);(sp-16,sp)] m mx -> wmono psegsAUS m mx ->
 forall a cs,sp<=a -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs.
Proof.
 intros ok floor small changed mono a cs low cell. pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ok)) as below.
 eapply rw_cells_transport;[exact cell|exact changed|exact mono|]. cbn [disjoint_from];unfold SAU_V_SIZE in below;fold v in below;intuition lia.
Qed.
Lemma marked_block G R s LA LBL prior b : actx_siteA G -> V_A G=V_A F ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa G LA LBL) prior -> In b (ac_lb G++LA++LBL) ->
 ac_lo G<=sp-16 -> (slot<16)%N -> disjoint_from [(v+192,v+576);(sp-16,sp)] (ab3_addr b) (ab3_size b).
Proof.
 intros site vm heap inside floor small. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk AI G 0 R s LA LBL prior heap site b inside) as apart.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ G LA LBL prior b heap inside) as (_ & _ & limit).
 pose proof site as (_ & reserved & _);rewrite vm in apart;fold v in apart;unfold SAU_V_SIZE in apart.
 cbn [disjoint_from];intuition lia.
Qed.
Lemma marked_pointer c hn pv : VAT psegsAUS m v c -> (slot<16)%N -> nthN slot (pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.hsc_HS slot pv hn c)) 0=pv.
Proof.
 intros vat small. pose proof (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.VAT_lengthsA _ _ _ vat)) as size. rewrite VmCells.hbytes_length in size.
 assert (within:(N.to_nat slot<length (mv_h c))%nat) by lia.
 rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.pws_nthN_hppHS;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.hsc_HS,set_h;cbn [mv_h];[|rewrite KitFacts.length_set_nth;exact within].
 replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia. now rewrite KitFacts.nth_set_nth_same.
Qed.
End Mark.
