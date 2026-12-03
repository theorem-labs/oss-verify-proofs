(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrHsetFrameAU DriverAstrInputAU DriverAstrResetEntryAU DriverAstrResetSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_hwalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateSlotAU InflateResetBaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamSourceAU DeflateResetCallA DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpPresSAU ArmFrameKitSA A_hsiteS LibRepAP BlkFactsKA ShadowKitA ShzArithA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsSlotA LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require HsetFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A13_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateResetResultA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q:=InflateResetBaseAU.
Section Slot.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Lemma file F FB R d0 d s m c sv hw slot n z ist ptr num :
 Q.ctx15 resv F FB sv -> Q.st15c DriverAstrRepAU.rep HP AI F FB R (Q.hrefile15 d slot n z ist) s m c sv hw ->
 Q.room15 d0 23 (Q.hrefile15 d slot n z ist) -> (slot<16)%N -> nthN slot (pws c) 0=ptr -> 0<=num<2^64 ->
 VAT psegsAUS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAUS m (V_A F) VSIZE /\ mem_inv psegsAUS m /\
 0<V_A F /\ V_A F+648<=2^47 /\ 0<ptr<2^64 /\ SA_A15_hwalk.hfind4 (mv_h c) ptr=Some(N.to_nat slot) /\
 (forall m1, munch [(V_A F+192,V_A F+576);(ac_s1 F-16,ac_s1 F)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
 VAT psegsAUS m1 (V_A F) (InflateSlotAU.inf_record slot ptr num c) ->
 Q.st15 DriverAstrRepAU.rep HP AI F FB R (Q.hrefile15 d slot num z ist) s m1 sv hw /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1 /\
 Q.room15 d0 23 (Q.hrefile15 d slot num z ist)).
Proof.
 intros (ok & top & bk & len & reserve) (fp & inv & ((lo & mid & df) & out) & fk)
 (room & gz & mf & di) small <- numr.
 set (old:=Q.hrefile15 d slot n z ist) in *. set (ptr:=nthN slot (pws c) 0) in *.
 assert (at_slot:nthN slot (d_h old) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z ist);h_n:=n|}).
 { unfold old,Q.hrefile15;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.d_h_sd_hA;apply ArmHsetSA.nthN_setHS_same.
   pose proof (vw_h_len _ (di_wf _ di)) as hl. unfold old,Q.hrefile15 in hl. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.d_h_sd_hA,KitFacts.length_set_nthN in hl;lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & _).
  pose proof (InflateSlotAU.hset_openSA DriverAstrRepAU.rep HP AI ltac:(exact (DriverAstrRepAU.kinds)) ltac:(exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_nzA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full))
    ltac:(exact DriverAstrResetSlotAU.words_apart) (arm_ctxA F FB) R old s m c slot z ist n site fp inv small at_slot)
    as (vat & wf & vsh & mi & vpos & vu & va & vmem & vr & vsr & pr & hn & found & physical).
 repeat (split;[assumption|]);intros m1 mu mono mi1 vnew.
 set (c':=InflateSlotAU.inf_record slot ptr num c). set (next:=Q.hrefile15 d slot num z ist).
 destruct (InflateSlotAU.hset_close_genSA DriverAstrRepAU.rep HP AI DriverAstrHsetFrameAU.reframe
  (arm_ctxA F FB) R old s m c slot z ist n num m1 (ac_s1 F)
  ltac:(pose proof ok as (_ & _ & floor & _);change (ac_lo F+4096<=ac_s1 F-16);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia)
  ltac:(change (ac_s1 F<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia) site inv small at_slot numr
  ltac:(intros LA LBL [lib buffer];split;[|exact buffer];eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsSlotSetA.LR_INF_HN_SET_lawA_ok;first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.rep_lawsA_full|eassumption]) mu mono mi1 vnew) as (inv' & pr').
 assert (sameSlot:InflateSlotAU.inf_slot old slot z ist num=next).
 { unfold InflateSlotAU.inf_slot,old,next,Q.hrefile15. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.d_h_sd_hA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.sd_h_sd_hA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.set_nthN_twiceA;reflexivity. }
 change (MemInvAc DriverAstrRepAU.rep HP AI (arm_ctxA F FB) R (InflateSlotAU.inf_slot old slot z ist num) s m1 c') in inv'. rewrite sameSlot in inv'.
  assert (apart:FB+1024<=V_A F \/ V_A F+SAU_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff DriverAstrRepAU.rep HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA DriverAstrRepAU.rep HP AI F FB R old s m c LA LBL er ok opened)). }
  assert (lo0:0<=ac_s1 F).
  { pose proof ok as (_ & a & b & _). pose proof (@ATOP_lo rc). unfold SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (same:forall a, ac_s1 F<=a<2^64 -> m1 (Mem.wa a)=m (Mem.wa a)).
  { intros a ha. apply mu. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by lia.
    pose proof (QueryStackAU.v_belowA (arm_ctxA F FB) site) as bound. change (V_A F+SAU_V_SIZE<=ac_lo F) in bound.
    pose proof ok as (_ & _ & floor & _). unfold ARM_STACK_A,SAU_DS_FRAME,SAU_V_SIZE in *;split;[lia|split;[lia|exact I]]. }
  destruct (DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m1 apart pr' same df fk) as (df' & fk').
  assert (out':rw_cells psegsAUS m1 (ac_s1 F+112) [C8 hw]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact out|]. pose proof (rw_cells_bound _ _ _ _ out) as bound. intros a ha;apply same;lia. }
  split;[exists c';exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) out') fk')))|].
  split;[apply ArmHsetSA.presFA_winArmHS;exact pr'|].
  assert (nextWF:vm_wf next).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff DriverAstrRepAU.rep HP AI _ _ _ _ _ _) inv') as (LA & LB & er & _ & _ & wf' & _);exact wf'. }
  split;[exact room|]. split;[exact gz|]. split.
  - rewrite <-sameSlot. unfold InflateSlotAU.inf_slot;clear -mf;destruct old;destruct mf;constructor;cbn in *;assumption.
  - rewrite <-sameSlot. apply deflateReset_siteSA_proof.dinv_set_hDR;[exact di| | | |].
      * change (length (d_h (InflateSlotAU.inf_slot old slot z ist num))=16%nat). now rewrite sameSlot;apply vw_h_len.
      * change (Forall (fun e=>0<=h_kind e<=64 /\ 0<=h_n e<2^64) (d_h (InflateSlotAU.inf_slot old slot z ist num))). now rewrite sameSlot;apply vw_h.
      * rewrite KitFacts.set_nthN_set_nth. apply ArmHsetSA.Forall_set_nthHS;[exact (di_h0 _ di)|cbn [h_kind];discriminate].
      * rewrite KitFacts.set_nthN_set_nth. apply ArmHsetSA.Forall_set_nthHS;[exact (di_bytes _ di)|intros bs [e|e];discriminate].
Qed.
End Slot.
