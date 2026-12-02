(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrModeReturnAU DriverAstrRepAU GzipPrintfPreservationAU.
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
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmReadA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ForgetFrameAU ForgetCalleeAU ForgetFdModelAU RowMemoryAU FdCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CloseSelection.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CloseReturnAU GzHeapCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Section Forget.

 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop) (FR:bvmap 5 word) (fc:bv 32).
 Variables (ra gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word).
 Local Notation regs := (ForgetFrameAU.scratch R Q FR fc ra gp tp s0 (wz (ac_s1 F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6).
 Lemma call d s m c LA0 LBL0 lo mid sv slot tag pv t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
   DriverAstrModeReturnAU.pending (arm_ctxA F FB) R d s m c LA0 LBL0 slot -> dframeA F FB lo mid sv m -> dfkA FB m ->
   0<zlength (d_prog d) -> 0<=pv<2^64 -> CloseSelection.selected c slot tag pv -> (slot<16)%N ->
   (forall mx c', MemInvAc DriverAstrRepAU.rep hp AI (arm_ctxA F FB) R (ArmSpecSA.hclr slot d) s mx c' ->
    dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    forall z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4,
      regs (ret_pc ra) mx (wz (ac_s1 F)) z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4) ->
   regs (wz AddrAUS.f_slot_forget) m (wz (ac_s1 F)) t0 t1 t2 (wz (V_A F)) (wz 5) (wz pv) a3 a4 a5 a6 a7 t3 t4.
 Proof.
   intros OK ESP BK LEN FP [[MO0 LR0] buffer] DF DK PL PR SEL BOUND K.
   set (C:=arm_ctxA F FB) in *.
   set (delayed:=fun m d ps LA LBL => librep m (ArmSpecSA.hclr slot d) (set_nthN slot ps 0) LA LBL).
   assert (MC:MemInvAc delayed hp AI C R d s m c).
   { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff delayed hp AI C R d s m c)).
     exists LA0,LBL0,(wz (zt_errno (d_t d))). eapply GzHeapCloseAU.change_rep;[exact MO0|exact LR0]. }
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE. fold C in SITE.
   destruct (ArmReadA.rd_pre_ofA delayed hp AI C R d s m c SITE MC PL) as (WFC & _ & _ & SHB0 & SZV & _ & VR & _).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff delayed hp AI C R d s m c) as [OPEN _].
   destruct (OPEN MC) as (LA & LBL & er & MO).
   pose proof MO as (VT & REL & WF & _ & _ & _ & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _).
   pose proof (QueryStackAU.v_belowA C SITE) as VB.
   pose proof OK as (A32 & LOW & ROOM & SPLO & SPHI & FR32 & _ & TOP & _).
   change (V_A F+SAU_V_SIZE<=ac_lo F) in VB. unfold SAU_V_SIZE in VB.
   pose proof (@ATOP_lo rc) as AT.
   assert (SL:ac_lo F+4096<=ac_s1 F-16 /\ HIGHMEM_LO<=ac_s1 F-16 /\ ac_s1 F<=2^47) by (unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN,HIGHMEM_LO in *;lia).
   assert (S8:ac_s1 F mod 8=0 /\ V_A F mod 8=0) by (unfold V_A,SAU_V_OFF,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia).
   pose proof FP as (RS & _ & RI & _ & _ & RV & RSH & _).
   pose proof (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(unfold SAU_DS_FRAME in ESP;lia))) as ST0.
   destruct (proj2 (stk_carve psegsAUS m (ac_lo F) (ac_s1 F) 8%nat ST0 ltac:(lia))) as (j & J).
   apply FdCellsAU.word8 in J.
   eapply (ForgetCalleeAU.call R Q m FR fc (V_A F) 5 pv (ac_s1 F) c ra gp tp s0 (wz (ac_s1 F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6);
     [exact VR|lia|unfold VSIZE;lia|lia|lia|lia|lia|exact PR|exact MI|exact J|exact SHB0|exact SZV|exact VT|exact WFC|exact RI| |exact RV|exact RSH|].
   - eapply rng_sub;[exact RS|lia|unfold SAU_DS_FRAME in ESP;lia].
   - intros m1 mx M1 W1 I1 RES.
     assert (ST1:stk psegsAUS m1 (ac_lo F) (ac_s1 F)).
     { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact ST0| |exact W1].
       destruct SITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
       change (AddrAUS.img_hi<=V_A F) in VIM;lia. }
     destruct (QueryStackAU.arm_minv_stackSA delayed hp AI
       ltac:(intros mm mm' dd ps la lbl lr ag ab;unfold delayed in *;eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_frameA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full);eassumption)
       ltac:(intros mm dd dd' ps la lbl lr ht tt bb ar;unfold delayed in *;eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_vmA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full);
         [exact lr|cbn [ArmSpecSA.hclr sd_h d_h];now rewrite ht|exact tt|exact bb|exact ar]) ltac:(operation_frame)
       ltac:(operation_cell) ltac:(operation_cell) F FB R d s m m1 c lo mid sv 8 OK ESP BK LEN FP MC DF DK ltac:(lia) ltac:(lia) M1 W1 I1 ST1) as (MC1 & DF1 & DK1 & P1).
     destruct RES as [(-> & N)|(i & n & IR & PRE & NTH & VAT' & MU & WM & MI')].
     + exfalso. apply (N (Z.of_N slot) tag ltac:(lia)).
       replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia. exact (proj1 SEL).
     + assert (I:Z.to_N i=slot).
       { pose proof ((proj2 SEL) (Z.to_nat i) n ltac:(lia) NTH). lia. }
       destruct (RowMemoryAU.restore_with F FB R d s m1 mx c lo mid sv i OK ESP BK LEN MC1 DF1 DK1 IR) as (MC2 & DF2 & DK2 & P2).
       * intros la lbl lr. unfold delayed in lr. rewrite ASpKitTDSAU.pws_hclearA, I.
         -- rewrite KitFacts.set_nthN_set_nth in lr. replace (Z.to_nat i) with (N.to_nat slot) by lia;exact lr.
         -- pose proof (wf_h_len c WFC). unfold NHANDLES in *;lia.
       * exact VAT'.
       * exact MU.
       * exact WM.
       * exact MI'.
       * rewrite I in MC2.
         assert (first : KeepDefsSAU.astr_okSAU m1).
         { eapply GzipPrintfPreservationAU.outside_writes; [exact M1|exact W1| |exact buffer].
           pose proof (GzipPrintfPreservationAU.stack_bound _ OK ESP).
           cbn [disjoint_from fst snd];split;[left;fold GzipPrintfPreservationAU.end_address;lia|constructor]. }
         assert (last : KeepDefsSAU.astr_okSAU mx).
         { eapply GzipPrintfPreservationAU.outside_writes; [exact MU|exact WM| |exact first].
           assert (img : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in OK; tauto).
           assert (bound : GzipPrintfPreservationAU.end_address <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
           cbn [disjoint_from fst snd];split;[left;fold GzipPrintfPreservationAU.end_address;lia|constructor]. }
         pose proof (proj2 (DriverAstrRepAU.cells _ _ _ _ _ _) (conj MC2 last)) as strong.
         eapply K;[exact strong|exact DF2|exact DK2|eapply ASpPresSAU.presFA_trans;eassumption].
 Qed.
End Forget.
