(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr RunConst Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU DsFrameSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Local Ltac img_below :=
  match goal with
  | VIM : AddrAUS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmIcptVuKitSA LibLawsFdSlotA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A34_fd SA_A34_forget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ForgetScanAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitTDSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_S08_TD_bodies.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ChangedHandlesAU ForgetFdModelAU SAU_A54_cl.
Section Rows.
 Context {rc:runConstT}.
 Lemma restore_with {oldrep} F FB R d s m mx c lo mid sv i :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
   MemInvAc oldrep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
   0<=i<16 -> 
   let c' := set_h c (HclearListS.hclear_list (mv_h c) (Z.to_nat i)) in
   (forall LA LBL, oldrep m d (pws c) LA LBL -> librep m (ArmSpecSA.hclr (Z.to_N i) d) (pws c') LA LBL) ->
   VAT psegsAUS mx (V_A F) c' -> munch [(V_A F+24*i+192,V_A F+24*i+192+24)] m mx ->
   wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
   MemInvAc librep hp AI (arm_ctxA F FB) R (ArmSpecSA.hclr (Z.to_N i) d) s mx c' /\
   dframeA F FB lo mid sv mx /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
 Proof.
   intros OK ESP BK LEN MC DF DK IR c' CLEAR VAT' MU WM MI'.
   set (C:=arm_ctxA F FB) in *.
   set (W:=[(V_A F+24*i+192,V_A F+24*i+192+24)]) in *.
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff oldrep hp AI C R d s m c) MC) as (LA & LBL & er & MO).
   pose proof MO as (VAT0 & REL & WF & CH & SCR & HP & LR & AEF & SO & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & _ & _ & _ & _ & _ & _ & SYS & SB & GZ).
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE. fold C in SITE.
   pose proof SITE as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & UZ2 & UZ1 & RV & VIM & VAB & ATR).
   pose proof (QueryStackAU.v_belowA C SITE) as VB.
   change (V_A F) with (V_A C) in W, VAT'.
   assert (WA:warmA C W []) by (unfold W;apply warmA_cons_V;[lia|unfold SAU_V_SIZE;lia|apply warmA_nil]).
   assert (SI:scr_ivsA LA []) by (intros iv []).
   assert (HR:hs_rel hp (d_h d) (mv_h c)) by (unfold vm_rel in REL;tauto).
   pose proof (vw_h_len _ WF) as DL. pose proof (hs_rel_length hp _ _ HR) as HL.
   assert (IL:(Z.to_nat i<length (mv_h c))%nat) by lia.
   assert (P0:librep m (ArmSpecSA.hclr (Z.to_N i) d) (pws c') LA LBL).
   { exact (CLEAR LA LBL LR). }
   assert (PX:librep mx (ArmSpecSA.hclr (Z.to_N i) d) (pws c') LA LBL).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.librep_frame_armA with (F:=C) (RNG:=R) (s:=s) (m:=m) (W:=W) (S:=[]) (loc:=false) (FB:=0);
       first [eassumption|operation_frame|discriminate|eapply arena_chain_blocks_ofA;exact CH]. }
   assert (PR:presFA AI C (winVA C) m mx).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.presF_armA; eassumption. }
   assert (IM: forall a n,a+n<=AddrAUS.img_hi -> disjoint_from W a n).
   { intros a n B;unfold W;cbn [disjoint_from];split;[left;lia|exact I]. }
   assert (BL:forall b,In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)).
   { intros b IN. assert (IN':In b (ac_lb C++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;exact IN).
     assert (AP:ab3_addr b+ab3_size b<=V_A C \/ V_A C+SAU_V_SIZE<=ab3_addr b)
       by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.VL_apart_blk; eassumption).
     unfold W;cbn [disjoint_from];unfold SAU_V_SIZE in *;tauto || intuition lia. }
   assert (AM:ASpKitSAU.win_amem W).
   { unfold W;constructor;[|constructor]. unfold amem_rng in *;cbn [fst snd];unfold SAU_V_SIZE in RV;intuition lia. }
   assert (ST':stk psegsAUS mx (ac_lo C) (ac_sp C)).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact ST|unfold SAU_V_SIZE in VB;lia|exact WM]. }
   assert (SZ':stk_shz0 psegsAUS mx (ac_sp C) ARM_STACK_A).
   { unfold stk_shz0 in *. eapply ASpKitSAU.shz0_munch_band;[exact SZ|exact MU|exact AM| | |];
     pose proof (@ATOP_lo rc);unfold ARM_STACK_A,HIGHMEM_LO in *;lia. }
   assert (SC':scratch_okA mx (ArmSpecSA.hclr (Z.to_N i) d) LA).
   { eapply ASpKitSAU.scratch_okA_munchD;[exact SCR|reflexivity|exact MU| | | | |exact BL];apply IM;vm_compute;discriminate. }
   assert (SO':stdout_file mx (psa_so s)).
   { eapply ASpPresSAU.stdout_file_munchA;[exact SO|exact MU| |]; apply IM;vm_compute;discriminate. }
   assert (IMG:disjoint_from W AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)) by (apply IM;lia).
   split.
   - eapply (ChangedHandlesAU.close false C 0 R d (ArmSpecSA.hclr (Z.to_N i) d) s s m mx W [] c c' LA LBL er);
       first [exact MO|exact SITE|discriminate|exact MU|exact WM|exact WA|exact SI|exact MI'|exact ST'|exact SO'|reflexivity|exact SZ'|exact SC'|exact VAT'|exact PX|
       eapply ASpKitTDSAU.vm_rel_hclrA;[intro;reflexivity|exact REL|lia|exact IL]|
       apply ASpKitTDSAU.vm_wf_hclrA;exact WF|eapply ASpPresSAU.sys_cells_imgSAU;eassumption|
       eapply ASpPresSAU.sbufs_cellsA_img;eassumption|apply SA_S08_TD_bodies.gz_bound_hclrSA;assumption].
   - split.
     + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact LEN|exact DF|exact MU|exact WM|].
       unfold W;cbn [disjoint_from]. split;[right|exact I]. change (V_A C+24*i+192+24<=ac_s1 C).
       unfold SAU_V_SIZE in VB. change (ac_sp C=ac_s1 C+SAU_DS_FRAME) in ESP. unfold SAU_DS_FRAME,ARM_STACK_A in *;lia.
     + split;[eapply SAU_A54_cl.dfk_client54;eassumption|].
       eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PR]. intros a H;right;exact H.
 Qed.
 Lemma restore F FB R d s m mx c lo mid sv i fd :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
   MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
   0<=i<16 -> h_p (nth (Z.to_nat i) (d_h d) h_empty)=Some(ZO_fd fd) ->
   let c' := set_h c (HclearListS.hclear_list (mv_h c) (Z.to_nat i)) in
   VAT psegsAUS mx (V_A F) c' -> munch [(V_A F+24*i+192,V_A F+24*i+192+24)] m mx ->
   wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
   MemInvAc librep hp AI (arm_ctxA F FB) R (ArmSpecSA.hclr (Z.to_N i) d) s mx c' /\
   dframeA F FB lo mid sv mx /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
 Proof.
   intros OK ESP BK LEN MC DF DK IR PAY c' VT MU WM MI.
   eapply restore_with;[exact OK|exact ESP|exact BK|exact LEN|exact MC|exact DF|exact DK|exact IR| |exact VT|exact MU|exact WM|exact MI].
   intros LA LBL LR. unfold c'. rewrite ASpKitTDSAU.pws_hclearA.
   - unfold ArmSpecSA.hclr;rewrite KitFacts.set_nthN_set_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
     exact (ForgetFdModelAU.drop m d (pws c) LA LBL (Z.to_nat i) fd LR PAY).
   - destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (? & ? & ? & _ & R0 & WF & _).
     assert (HR:hs_rel hp (d_h d) (mv_h c)) by (unfold vm_rel in R0;tauto).
     pose proof (hs_rel_length hp _ _ HR); pose proof (vw_h_len _ WF);lia.
 Qed.
End Rows.
