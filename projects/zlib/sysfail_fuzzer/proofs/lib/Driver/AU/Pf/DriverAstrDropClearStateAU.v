(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame StackA StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import OpenFrameAU ShzArithA ArmReadLemA A_minvA ASpKitSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ArmStmtSAUx kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA A_hinsPfA ASpKitTDSAU DropClearRelA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Definition cell c i := set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i)).
Definition writes F i sp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws (V_A F + VH_OFF + 24*i) sp.

Section Entry.
Context {rc:runConstT}.
Lemma restore F FB R (d:DS) s m m' c sv lo mid LA LBL er i kd pv n sp :
 actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
 MemInvAo LR HP AI (arm_ctxA F FB) R d s m c LA LBL er -> dframeA F FB lo mid sv m -> dfkA FB m ->
 ac_lo F + 8192 + 4096 <= sp <= ac_s1 F -> sp mod 16 = 0 -> 0<=i<16 ->
 nth_error (mv_h c) (Z.to_nat i) = Some (kd,pv,n) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclr_mem (V_A F) i sp (ac_lo F) c m m' ->
 ArmStmtSAUx.MemInvKcA LR HP AI (arm_ctxA F FB) R (Z.to_N i) pv d s m' (cell c i) LA LBL /\
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
 (forall X n, sp <= X -> X+n<=2^47 -> disjoint_from (writes F i sp) X n).
Proof.
 intros ok top fake len inv df fk space align slot row (vat & mu & wm & mi & smallstk & smallsh).
 pose proof (proj1 (arm_site_ofSA F FB ok fake)) as site.
 pose proof inv as (v0 & rel & wf & _ & scr & heap & _ & _ & so & _ & _ & _ & _ & _ & _ & _ & _ & stack & _ & _ & z0 & _).
 pose proof ok as (_ & low & long & ab & ab47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & vr & img & _).
 pose proof (@ATOP_lo rc) as al. pose proof (@ATOP_hi rc) as ah.
 assert (vt:V_A F+SAU_V_SIZE<=ATOP) by exact (A_sitesA.zV_top AI _ R s LA LBL m site heap).
 pose proof (arm_fb_apartSA LR HP AI F FB R d s m c LA LBL er ok inv) as (_ & fbapart).
 pose proof fake as fbt. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in fbt.
 unfold ARM_STACK_A in long. unfold SAU_DS_FRAME in top.
 assert (s512:Z.of_nat (nshz (sp-4128) 4096)=512) by (rewrite nshz_val by lia;Z.div_mod_to_equations;lia).
 assert (s516:Z.of_nat (nshz (sp-4128) 4128)=516) by (rewrite nshz_val by lia;Z.div_mod_to_equations;lia).
 assert (wa:warmA (arm_ctxA F FB) (writes F i sp) []).
 { unfold writes,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws. apply warmA_cons_V; [change (V_A F<=V_A F+VH_OFF+24*i); unfold VH_OFF;lia|change (V_A F+VH_OFF+24*i+24<=V_A F+SAU_V_SIZE);unfold VH_OFF,SAU_V_SIZE;lia|].
   apply warmA_cons_stk; [change (ac_lo F+4096<=sp-4128);lia|change (sp<=ac_sp F);lia|].
   apply warmA_cons_stksh; [| |apply warmA_nil];change (shadow_of (ac_lo F+4096)<=shadow_of (sp-4128)) || change (shadow_of (sp-4128)+Z.of_nat (nshz (sp-4128) 4096)<=shadow_of (ac_sp F));
   rewrite ?s512, !shadow_of_div; Z.div_mod_to_equations;lia. }
 assert (si:scr_ivsA LA []) by (intros iv []).
 assert (shband : SHB <= shadow_of (sp-4128) /\ shadow_of (sp-4128)+512 <= HIGHMEM_LO).
 { rewrite shadow_of_div;unfold SHB,HIGHMEM_LO;Z.div_mod_to_equations;lia. }
 assert (sep : forall X n, (X+n<=V_A F \/ V_A F+SAU_V_SIZE<=X) -> (X+n<=sp-4128 \/ sp<=X) ->
   (X+n<=shadow_of (sp-4128) \/ shadow_of (sp-4128)+512<=X) -> disjoint_from (writes F i sp) X n).
 { intros. unfold writes,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws. rewrite s512. cbn [disjoint_from]. unfold VH_OFF,SAU_V_SIZE in *. repeat split;lia. }
 assert (djimg:forall X n, 0<=X -> X+n<=AddrAUS.img_hi -> disjoint_from (writes F i sp) X n).
 { intros. apply sep; [left;lia|left;lia|left;assert (AddrAUS.img_hi<SHB) by (apply Z.ltb_lt;vm_compute;reflexivity);lia]. }
 assert (above:forall X n, sp<=X -> X+n<=2^47 -> disjoint_from (writes F i sp) X n).
 { intros. apply sep; [right;lia|right;lia|right;unfold HIGHMEM_LO in *;lia]. }
 assert (stk':stk psegsAUS m' (ac_lo F) (ac_sp F)) by (eapply A_dkitF.stk_wmonoA;[exact stack|lia|exact wm]).
 assert (so':stdout_file m' (psa_so s)) by (eapply ASpPresSAU.stdout_file_munchA; [exact so|exact mu|apply djimg;lia..]).
 assert (z0':stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
 { unfold stk_shz0,shz0,u8ro in smallsh,z0 |- *. eapply A_hinsPfA.bytes_at_zero_patchA;[exact z0|exact smallsh|exact mu|].
   intros x hx hn. rewrite s516 in hn.
   assert (range: SHB<=x<HIGHMEM_LO) by (eapply (A_hinsPfA.stk_shadow_bandA (ac_sp F) x);[unfold HIGHMEM_LO;lia|lia|exact hx]).
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws. rewrite s512. cbn [outside]. unfold VH_OFF,amem_rng,SAU_V_SIZE in *. unfold HIGHMEM_LO in *. repeat split;lia. }
 assert (sc':scratch_okA m' d LA).
 { eapply scratch_okA_munchD;[exact scr|reflexivity|exact mu|apply djimg;lia..|].
   intros b incl. assert (inall:In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app;right;apply in_or_app;left;exact incl).
   pose proof (V_apart_blk AI _ 0 R s LA LBL m heap site b inall) as bv.
   pose proof (blkA_range AI _ R (psa_m s) (arm_ctxA F FB) LA LBL m b heap inall) as (bounds & b0 & bt).
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in bounds. apply sep;[exact bv|left;lia|].
   destruct bounds as [bounds|bounds];[left|right]; unfold SHB,HIGHMEM_LO in *;lia. }
 pose proof inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sys & sb & _).
 assert (outside_img : forall x,0<=x<OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside (writes F i sp) x).
 { intros x hx. eapply disjoint_outside with (a:=x) (n:=1);[apply djimg;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;lia|lia]. }
 destruct (statics_keepSA m m' (writes F i sp) _ mu wm outside_img sys sb) as (sys' & sb').
 split.
 - eapply (DropClearRelA.minvK_closeA LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
       ltac:(CoreCallsAU.operation_cell) ltac:(CoreCallsAU.operation_cell) _ R d s m m' (writes F i sp) c (cell c i) LA LBL er (Z.to_N i) pv
       inv site mu wm wa mi stk' so' z0' sc' vat).
   + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.vm_rel_hclrA HP ltac:(intro;reflexivity) (arm_ctxA F FB) d c i rel);[lia|].
     pose proof (vw_h_len d wf). pose proof rel as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hrel&_).
     pose proof (hs_rel_length _ _ _ hrel);lia.
   + reflexivity.
   + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.pws_hclear_restoreA c i kd pv n row);lia.
   + exact sys'.
   + exact sb'.
 - split;[eapply dframeA_keepSA;[exact len|exact df|exact mu|exact wm|apply above;lia]|].
   split;[eapply dfkA_keepSA;[exact fk|exact mu|exact wm|apply sep;[lia|left;lia|destruct fbt;[left|right];unfold SHB,HIGHMEM_LO in *;lia]|]|].
   + apply sep;[|left;rewrite shadow_of_div;unfold SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia|left;rewrite !shadow_of_div; Z.div_mod_to_equations;lia].
     destruct vr as [vr|vr]; unfold SAU_V_SIZE in vr |- *; [right|left]; rewrite shadow_of_div; unfold SHB,HIGHMEM_LO in *; Z.div_mod_to_equations;lia.
   + split;[|exact above]. eapply presFA_weakenSA;[|exact (presF_armA AI (arm_ctxA F FB) R s LA LBL m m' _ _ heap site mu wm wa si)].
     intros x inside;now right.
Qed.
End Entry.
