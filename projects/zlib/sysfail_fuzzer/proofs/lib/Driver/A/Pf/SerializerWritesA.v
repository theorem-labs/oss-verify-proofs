(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerRangesA SerializerContractA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AciCellsStatSA AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Module D:=SerializerRangesA.
Definition region F loc sp (a b:Z) :=
 (ac_lo F<=a /\ b<=sp) \/ (ac_sp F-160<=a /\ b<=ac_sp F-160+48) \/ (loc+24<=a /\ b<=loc+192) \/
 (shadow_of loc+3<=a /\ b<=shadow_of loc+24) \/ (G.slot F<=a /\ b<=G.slot F+20) \/ (AddrAS.d_ser_win<=a /\ b<=AddrAS.d_ser_win+32768).
Definition shadow_region F sp (a b:Z) := shadow_of(ac_lo F)<=a /\ b<=shadow_of sp.
Definition allowed F loc sp (a b:Z) := region F loc sp a b \/ shadow_region F sp a b.
Lemma away {A} (D:list (Z*Z)) (a len:Z) (pred:A->Z->Z->Prop) u :
 Forall (fun i:Z*Z=>pred u (fst i)(snd i)) D -> (forall l h, pred u l h -> a+len<=l \/ h<=a) -> disjoint_from D a len.
Proof. intros H P;induction H as [|[l h] D IN _ IH];[exact I|split;[exact(P _ _ IN)|exact IH]]. Qed.
Section Area.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(LB live:list ABase.ablock)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(PL:G.placement F LB fk loc sp live).
Local Ltac geometry :=
 unfold G.slot,SA_TR_SER,D.window,ARM_STACK_A,ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,SHB,HIGHMEM_LO in *;
 rewrite ?ShzArithA.shadow_of_div in *;unfold SHB in *;Z.div_mod_to_equations;lia.
Local Ltac bounds :=
 pose proof (proj1 CTX) as (M32 & LO & ROOM & AE & HI & _);
 pose proof (ASpKitFSA.spctx_speSA F K SPE CTX) as (_ & _ & SEHI);
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _);
 pose proof (@ATOP_lo rc) as TL;pose proof (@ATOP_hi rc) as TH;
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (GI & GQ & LOW & SL & WD & _ & _ & LHI).
Local Ltac cases H := destruct H as [[H|[H|[H|[H|[H|H]]]]]|H]; unfold shadow_region in H.
Local Ltac locate := destruct PL as [(-> & -> & -> & ->)|(-> & POS & M64 & AB & FI & FE & -> & ->)].
Lemma classify a b : allowed F loc sp a b -> G.small F loc a b \/ (G.slot F<=a /\ b<=G.slot F+20) \/ (AddrAS.d_ser_win<=a /\ b<=AddrAS.d_ser_win+32768).
Proof.
 intro H. bounds.
 cases H.
 - left;left;lia.
 - left;left;unfold ARM_STACK_A in *;lia.
 - left;right;right;left;lia.
 - left;right;right;right;lia.
 - right;left;exact H.
 - right;right;exact H.
 - left;right;left;geometry.
Qed.
Lemma client a b : allowed F loc sp a b -> AMalloc_iface.aclient_range (AMalloc_iface.aci AI) live (ATOP+4096) a (b-a).
Proof.
 intros H;destruct (classify a b H) as [S|[S|S]].
 - eapply G.client;eassumption.
 - bounds. left;left;destruct SE;geometry.
 - left;right;left. destruct AciCellsStatSA.cell_ser_winSA as (iv & IN & LO & HI).
   exists iv;split;[rewrite AInstanceFSA.AI_SA_aci;apply in_or_app;left;exact (AciLocaleSA.drv_img_rangesL_incl _ IN)|].
   lia.
Qed.
Lemma protect R st m a b x : EntryKitA.lb_ablk LB -> AMalloc_iface.AHEAP AI (ac_L F) R st live m ->
 allowed F loc sp a b -> 0<=x<2^64 -> A_serKeptA.ser_keptA LB (G.dict F) x -> ~(a<=x<b).
Proof.
 intros BK HA AL X Y. destruct (classify _ _ AL) as [S|[S|S]].
 - eapply G.protect;[exact CTX|exact PL|exact BK|exact HA|exact X| |exact S].
   eapply A_serKeptA.ser_kept_sub;[apply SerializerContractA.scope_subset|exact Y].
 - bounds. destruct Y as [O|[(B & I & Y)|(y & (cl & aa & n & I & Y) & ->)]].
   + unfold G.dict,G.base,A_vnvA.vnv_entW in O;cbn [outside app] in O;lia.
   + pose proof (BK _ I) as BND;geometry.
   + pose proof (BK _ I) as BND;cbn [ABase.ab_addr ABase.ab_size] in BND;geometry.
 - bounds. destruct Y as [O|[(B & I & Y)|(y & (cl & aa & n & I & Y) & ->)]].
   + cbn [G.dict outside] in O. lia.
   + pose proof (BK _ I) as BND;geometry.
   + pose proof (BK _ I) as BND;cbn [ABase.ab_addr ABase.ab_size] in BND;geometry.
Qed.
Lemma preserved a b : allowed F loc sp a b ->
 (ac_sp F-104+104<=a \/ b<=ac_sp F-104) /\ (fk<>0 -> loc+248+8<=a \/ b<=loc+248) /\
 (shadow_of(ac_sp F-160)+Z.of_nat(nshz (ac_sp F-160) 160)<=a \/ b<=shadow_of(ac_sp F-160)) /\
 (shadow_of (G.slot F)+3<=a \/ b<=shadow_of(G.slot F)).
Proof.
 intro H;bounds. rewrite ShzArithA.nshz_val by geometry. cases H;locate;repeat split;intros;geometry.
Qed.
Lemma child a b : region F loc sp a b -> let w:=D.window F sp in
 (shadow_of(sp-w)+Z.of_nat(nshz (sp-w) w)<=a \/ b<=shadow_of(sp-w)).
Proof.
 intros H w;unfold w. bounds. rewrite ShzArithA.nshz_val by geometry. destruct H as [H|[H|[H|[H|[H|H]]]]];locate;geometry.
Qed.
End Area.
