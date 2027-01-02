(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateResetCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmFrameKitSA ArmSpillKitSA A_hinsPfA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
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
Let lb':=LibRepA.lremsA fr (d_blocks d) LBL.
Let bs:=LibRepA.bremsA fr (d_blocks d).
Let raw:=sd_blocks d bs.
Let next:=sd_h raw (set_nthN idx (d_h d) e').
Let X a:=LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA st) a.
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SA_DS_FRAME) (bk:ABase.ablk FB (FB+1024)) (len:length sv=13%nat)
 (fp:fpA F R)(inv:MemInvAo LR HP AI G R d s m c LA LBL er) (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
 (di:dinv d)(mf:mfSA 21 d0 d) (df:dframeA F FB lo mid sv m) (hw:rw_cells psegsAS m (sp+112) [C8(wz n)]) (fk:dfkA FB m)
 (small:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx (pws c) 0=pv).
Hypotheses (layout:Permutation (LibRepA.inf_blksA st) (fr++LibRepA.inf_blksA st'))
 (sr:ZiRepA.srep_infA m' (LibRepA.bmapA bs lb') HA pv z' st') (cars:LibRepA.CARS st') (head:is_head st'=0 \/ is_head st'=is_head st)
 (grown:AFpZone.fpk (ac_L F) R R') (heap:AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa G LA lb') m')
 (out:psa_so s'=psa_so s)(ef:aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' raw) (mi:mem_inv psegsAS m') (rt:RtCellsA.rt_cellsA m')
 (stack:stk psegsAS m' (ac_lo F) sp) (zp:forall a,0<=a<2^64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa G LA lb') sp a ->
 ~X a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a)<>None -> wview psegsAS m' (Mem.wa a)<>None)).
Lemma transport : fpA F R' /\ MemInvAc LR HP AI G R' next s' m' c /\ dframeA F FB lo mid sv m' /\
 rw_cells psegsAS m' (sp+112) [C8(wz n)] /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m' /\ mfSA 23 d0 next /\ dinv next.
Proof.
 pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ctx bk)) as site.
 pose proof ctx as (_ & floor & depth & high & max & _). unfold SA_DS_FRAME,ARM_STACK_A in top,depth.
 assert (slo:ac_lo G<=sp) by (change (ac_lo F<=sp);lia). assert (shi:sp<=ac_sp G) by (change (sp<=ac_sp F);lia).
 assert (owned:incl fr (LibRepA.inf_blksA st)).
 { intros b inside. eapply Permutation_in;[exact (Permutation_sym layout)|apply in_or_app;now left]. }
 destruct (InflateResetCloseA.close G R R' d s s' m m' c LA LBL er HA idx z z' st st' n pv sp fr site slo shi inv di rep small slot ptr owned layout sr cars head grown heap out ef mi rt stack zp) as (closed & di' & pres & above).
 split; [change (fpA G R');eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]|].
 split;[exact closed|].
 assert (cells:forall a cs,sp<=a -> a+Z.of_nat(cells_size cs)<=2^47 -> rw_cells psegsAS m a cs -> rw_cells psegsAS m' a cs).
 { intros a cs lb ub old. eapply A_hinsPfA.rw_cells_agreeA;[exact old|]. intros b atb;apply (proj1 (above b ltac:(lia))). }
 split.
 - apply cells;[lia| |exact df]. assert (size:forall xs:list word,length xs=13%nat -> cells_size (CB 88 lo::C8(wz FB)::C8(wz FB)::CB 16 mid::map C8 xs)=224%nat).
   { intros xs h. do 13 (destruct xs as [|? xs];[discriminate h|]);destruct xs;[reflexivity|discriminate h]. }
   rewrite size by exact len;lia.
 - split; [eapply cells;[lia|cbn [csize cells_size];lia|exact hw]|]. split.
   + eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[eapply (proj2 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c LA LBL er ctx inv))|
     exact (proj1 (proj2 (ABase.ablk_lin _ _ bk)))|exact fk|exact pres].
   + split;[eapply ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros a h;right;exact h|].
     split;[|exact di']. destruct mf. unfold next,raw. destruct d;constructor;cbn in *;try assumption;lia.
Qed.
End Transport.
