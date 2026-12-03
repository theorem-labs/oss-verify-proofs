(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetRegionAU DriverAstrInputAU DriverAstrResetEntryAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmFrameKitSA SpillFrameAU A_hinsPfA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
Section Transport.
Context {rc:runConstT}.
Local Notation mfSA:=ArmKitPA.mfSA.
Variables (F:actxA)(FB:Z)(R R':footprint)(d0 d:DS)(s s':PStateA)(m m':mem)(c:vmc)(LA LBL:list (aptrA*Z*Z))
 (er:word)(HA:Z->option Z)(idx:N)(z z':zstrm)(st st':inflate_state)(n pv:Z)(fr:list N)(sv:list word)(lo mid:list BvBase.byte).
#[local] Abbreviation G:=(arm_ctxA F FB). #[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation e:=({|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z st);h_n:=n|}).
#[local] Abbreviation e':=({|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z' st');h_n:=n|}).
Let lb':=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA fr (d_blocks d) LBL.
Let bs:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA fr (d_blocks d).
Let raw:=sd_blocks d bs.
Let next:=sd_h raw (set_nthN idx (d_h d) e').
Let X a:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st) a.
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SAU_DS_FRAME) (bk:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) (len:length sv=13%nat)
 (fp:fpA F R)(inv:MemInvAo DriverAstrRepAU.rep HP AI G R d s m c LA LBL er) (rep:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
 (di:dinv d)(mf:mfSA 21 d0 d) (df:dframeA F FB lo mid sv m) (hw:rw_cells psegsAUS m (sp+112) [C8(wz n)]) (fk:dfkA FB m)
 (small:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx (pws c) 0=pv).
Hypotheses (layout:Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st) (fr++OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st'))
 (sr:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bs lb') HA pv z' st') (cars:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS st') (head:is_head st'=0 \/ is_head st'=is_head st)
 (grown:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R') (heap:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa G LA lb') m')
 (out:psa_so s'=psa_so s)(ef:aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' raw) (mi:mem_inv psegsAUS m') (rt:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
 (stack:stk psegsAUS m' (ac_lo F) sp) (zp:forall a,0<=a<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) (LBa G LA lb') sp a ->
 ~X a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Lemma transport : fpA F R' /\ MemInvAc DriverAstrRepAU.rep HP AI G R' next s' m' c /\ dframeA F FB lo mid sv m' /\
 rw_cells psegsAUS m' (sp+112) [C8(wz n)] /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m' /\ mfSA 23 d0 next /\ dinv next.
Proof.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx bk)) as site.
 pose proof ctx as (_ & floor & depth & high & max & _). unfold SAU_DS_FRAME,ARM_STACK_A in top,depth.
 assert (slo:ac_lo G<=sp) by (change (ac_lo F<=sp);lia). assert (shi:sp<=ac_sp G) by (change (sp<=ac_sp F);lia).
 assert (owned:incl fr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st)).
 { intros b inside. eapply Permutation_in;[exact (Permutation_sym layout)|apply in_or_app;now left]. }
 destruct (InflateResetCloseA.close G R R' d s s' m m' c LA LBL er HA idx z z' st st' n pv sp fr site slo shi (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) inv)) di rep small slot ptr owned layout sr cars head grown heap out ef mi rt stack zp) as (closed & di' & pres & above).
 split; [change (fpA G R');eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]|].
 split.
 { apply DriverAstrRepAU.cells. split;[exact closed|].
   apply DriverAstrSerializationFrameAU.opened in inv as [ordinary buffer].
   eapply DriverAstrStreamLawsAU.frame_buffer;[|exact buffer].
   pose proof ordinary as (_ & _ & _ & _ & _ & arena & _).
   pose proof rep as (_ & (_ & slots) & _).
   pose proof (slots (N.to_nat idx) ltac:(lia)) as stream.
   rewrite <-!nthN_nth,slot,ptr in stream. destruct stream as (_ & _ & (b & listed & base & size) & _).
   intros a bound in_dsl. assert (cov:exists iv,In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) by CoreCallsAU.operation_cell.
   destruct cov as (iv & in_ci & lo' & hi').
   eapply (DriverAstrInflateResetRegionAU.image_keep G R s m m' LA LBL d pv sp fr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st) b arena listed base size zp iv a in_ci);lia. }

 assert (cells:forall a cs,sp<=a -> a+Z.of_nat(cells_size cs)<=2^47 -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs).
 { intros a cs lb ub old. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact old|]. intros b atb;apply (proj1 (above b ltac:(lia))). }
 split.
 - apply cells;[lia| |exact df]. assert (size:forall xs:list word,length xs=13%nat -> cells_size (CB 96 lo::C8(wz FB)::CB 16 mid::map C8 xs)=224%nat).
   { intros xs h. do 13 (destruct xs as [|? xs];[discriminate h|]);destruct xs;[reflexivity|discriminate h]. }
   rewrite size by exact len;lia.
 - split; [eapply cells;[lia|cbn [csize cells_size];lia|exact hw]|]. split.
   + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA DriverAstrRepAU.rep HP AI F FB R d s m c LA LBL er ctx inv))|
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ bk)))|exact fk|exact pres].
   + split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros a h;right;exact h|].
     split;[|exact di']. destruct mf. unfold next,raw. destruct d;constructor;cbn in *;try assumption;lia.
Qed.
End Transport.
