(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetCloseAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetCloseA InflateDictionaryRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hclearA LibRepAP A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase ABytes AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
Local Lemma set_same {T}:forall (i:nat) (xs:list T) value default,nth i xs default=value -> set_nth i xs value=xs.
Proof. induction i as [|i ih];intros [|x xs] v d eq;cbn in *;try reflexivity;[now subst|f_equal;now apply ih with d]. Qed.
Section Write.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (c:vmc) (LA LBL:list (aptrA*Z*Z)) (er:word)
 (ha:Z->option Z) (idx:N) (z:zstrm) (st:inflate_state) (hn pv:Z).
Let e:={|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z st);h_n:=hn|}.
Let own:=inf_blksA st.
Let X a:=fp_strmA pv a \/ fp_blksA (bmapA (d_blocks d) LBL) own a.
Let write:=[(pv,pv+12)].
Lemma restore : actx_siteA F -> MemInvAo LR HP AI F R d s m c LA LBL er -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) LA LBL ->
 (idx<16)%N -> nthN idx (d_h d) h_empty=e -> nthN idx (pws c) 0=pv -> CARS st ->
 munch write m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> (exists u v,rw_cells psegsAUS m' pv [C8 u;C4 v]) ->
 MemInvAc LR HP AI F R d s m' c /\ presFA AI F (winVA F) m m'.
Proof.
 intros site open0 di lib bound slot ptr cars mu wm mi (u & v & incells).
 apply DriverAstrSerializationFrameAU.opened in open0 as [open0 buffer].
 pose proof open0 as (_ & _ & _ & _ & _ & heap & _ & ef & _ & _ & _ & _ & _ & _ & _ & _ & _ & stk0 & _ & rt & _).
 pose proof lib as (_ & (_ & slots) & _). pose proof (slots (N.to_nat idx) ltac:(lia)) as sr;rewrite <-!nthN_nth,slot,ptr in sr.
 destruct sr as (_ & _ & (b & member & base & size) & sr).
 assert (inla:In b LA) by (apply In_lib_arenaA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub;exact member).
 assert (live:In b (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;now left).
 pose proof (blkA_range AI _ _ _ F LA LBL m b heap live) as (bk & _ & ceil).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ bk) as (img & _ & _ & h47).
 pose proof (@ATOP_hi rc). pose proof site as (_ & floor & depth & _).
 assert (same:forall x,0<=x<2^64 -> ~(pv<=x<pv+12) -> m' (Mem.wa x)=m (Mem.wa x)).
 { intros x xr ne;apply mu;rewrite Mem.wa_unsigned by lia;cbn [write outside];split;[lia|exact I]. }
 assert (kept:keepsA m m' (fun a=>(fp_strmA pv a /\ ~cur_ivlA pv a) \/ fp_blksA (bmapA (d_blocks d) LBL) own a \/
  exists x,X x /\ a=shadow_of x)).
 { intros a ar h;split;[|apply wm]. apply same;[exact ar|]. intro inside.
   destruct h as [[_ outside]|[(id & other & _ & loc & overlap)|(x & origin & ->)]].
   - apply outside;unfold cur_ivlA;lia.
   - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ loc) as in_other.
     apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateDictionaryRegionA.apart F R s m m LA LBL d pv (ac_sp F) [] own b heap base (fun _ _ _ _=>conj eq_refl (fun w=>w)) b other a (in_or_app _ _ _ (or_introl inla)) (in_or_app _ _ _ (or_intror in_other))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateDictionaryRegionA.distinct F R s m LA LBL heap b other inla in_other) ltac:(lia) overlap).
   - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateDictionaryRegionA.footprint_source LA LBL d pv own b member base size x origin) as (other & inc & at_other).
     pose proof (blkA_range AI _ _ _ F LA LBL m other heap (in_or_app _ _ _ (or_intror inc))) as (bkx & _ & _).
     pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ bkx) as (_ & bx & _ & tx).
     unfold shadow_of,SHB in inside;rewrite Z.shiftr_div_pow2 in inside by lia. change (2^3) with 8 in inside.
     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in bk;Z.div_mod_to_equations;lia. }
 assert (curs:exists a b c d, zs_curwA m' pv a b c d).
 { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.srep_infA_cur _ _ _ _ _ _ sr) as (ni & ai & no & ao & _ & _ & out1 & out2).
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS m' pv [C8 u] [C4 v]) incells) as (i0 & i1).
   exists u,v,no,ao;split;[now rewrite Z.add_0_r|]. split;[exact i1|]. split;
     eapply rw_cells_transport;first [exact out1|exact out2|exact mu|exact wm|cbn [write disjoint_from cells_size csize];split;[lia|exact I]]. }
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.srep_infA_cur_frame _ _ _ _ _ _ _ sr kept curs) as updated.
 assert (hp:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m').
 { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame;[exact heap|exact mu|exact wm|]. constructor;[|constructor].
   right;left;exists (to_ablock b);split;[apply In_LBa_l;exact live|]. destruct b as [[q a] k];unfold ab3_addr,ab3_size in *;cbn [fst snd] in *;cbn;lia. }
 assert (ef':aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d).
 { destruct ef as (q1 & q2 & q3 & rest & lh & q4);split;[|split;[|split;[|exists rest;split;[exact lh|]]]];
   eapply rw_cells_transport;first [exact q1|exact q2|exact q3|exact q4|exact mu|exact wm|unfold PAEF_BLOCK,PAEF_EXT,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;cbn [write disjoint_from cells_size csize];split;[lia|exact I]]. }
 assert (rt':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m').
 { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch;[exact rt|exact mu|exact wm|]. intros x atx;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in img;cbn [write outside];split;[lia|exact I]. }
 assert (stk':stk psegsAUS m' (ac_lo F) (ac_sp F)).
 { eapply stk_transport_disjoint;[exact stk0|exact mu|exact wm|]. cbn [write disjoint_from];split;[lia|exact I]. }
 assert (client:forall a,0<=a<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) (LBa F LA LBL) (ac_sp F) a -> ~X a ->
     m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
 { intros a ar _ no;split;[apply same;[exact ar|intros inside;apply no;left;unfold fp_strmA;lia]|apply wm]. }
 destruct (DriverAstrInflateResetCloseAU.close F R R d s s m m' c LA LBL er ha idx z z st st hn pv (ac_sp F) [] site
  ltac:(unfold ARM_STACK_A in depth;lia) ltac:(lia) open0 di lib bound slot ptr (fun _ i=>False_rect _ i) (Permutation_refl _)
  updated cars (or_intror eq_refl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl _ _) hp eq_refl ef' mi rt' stk' client buffer) as (result & _ & pres & _).
 split;[|exact pres]. cbn [bremsA] in result. rewrite set_nthN_set_nth in result.
 rewrite (set_same (N.to_nat idx) (d_h d) e h_empty ltac:(rewrite <-nthN_nth;exact slot)) in result.
 assert (eq:sd_h (sd_blocks d (d_blocks d)) (d_h d)=d) by (destruct d;reflexivity). now rewrite eq in result.
Qed.
End Write.
