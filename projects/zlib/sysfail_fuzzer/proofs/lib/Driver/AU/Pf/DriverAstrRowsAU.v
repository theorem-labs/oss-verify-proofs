(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU RowMemoryAU GzipPrintfPreservationAU.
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
Local Notation librep := DriverAstrRepAU.rep.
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
   intros ok sp fake len mc stack fk index payload c' cells writes mono valid.
   apply DriverAstrRepAU.cells in mc as [old buffer].
   destruct (RowMemoryAU.restore F FB R d s m mx c lo mid sv i fd ok sp fake len old stack fk index payload cells writes mono valid)
     as (next & frame & fake' & kept).
   split; [| exact (conj frame (conj fake' kept))]. apply DriverAstrRepAU.cells; split; [exact next|].
   eapply GzipPrintfPreservationAU.outside_writes; [exact writes|exact mono| |exact buffer].
   assert (img : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in ok; tauto).
   assert (bound : GzipPrintfPreservationAU.end_address <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
   cbn [disjoint_from fst snd]. split; [left;fold GzipPrintfPreservationAU.end_address;lia|exact I].
 Qed.
End Rows.
