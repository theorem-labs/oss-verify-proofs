(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmReadA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ForgetFrameAU ForgetCalleeAU ForgetFdModelAU DriverAstrRowsAU FdCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Forget.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop) (FR:bvmap 5 word) (fc:bv 32).
 Variables (ra gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word).
 Local Notation regs := (ForgetFrameAU.scratch R Q FR fc ra gp tp s0 (wz (ac_s1 F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6).
 Lemma call d s m c lo mid sv fd t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
   MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
   0<zlength (d_prog d) -> 0<=fd+1<2^64 -> rw_cells psegsAUS m (ac_s1 F+112) [C8 (wz fd)] ->
   (forall mx c', MemInvAc librep hp AI (arm_ctxA F FB) R (sd_h d (forget_fd fd (d_h d))) s mx c' ->
    (ArmSpecSA.dinv d -> ArmSpecSA.dinv (sd_h d (forget_fd fd (d_h d)))) ->
    dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    rw_cells psegsAUS mx (ac_s1 F+112) [C8 (wz fd)] ->
    forall z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4,
      regs (ret_pc ra) mx (wz (ac_s1 F)) z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4) ->
   regs (wz AddrAUS.f_slot_forget) m (wz (ac_s1 F)) t0 t1 t2 (wz (V_A F)) (wz 6) (wz (fd+1)) a3 a4 a5 a6 a7 t3 t4.
 Proof.
   intros OK ESP BK LEN FP MC DF DK PL PR FD K.
   set (C:=arm_ctxA F FB) in *.
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE. fold C in SITE.
   destruct (ArmReadA.rd_pre_ofA librep hp AI C R d s m c SITE MC PL) as (WFC & _ & _ & SHB0 & SZV & _ & VR & _).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI C R d s m c) as [OPEN _].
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
   eapply (ForgetCalleeAU.call R Q m FR fc (V_A F) 6 (fd+1) (ac_s1 F) c ra gp tp s0 (wz (ac_s1 F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6);
     [exact VR|lia|unfold VSIZE;lia|lia|lia|lia|lia|exact PR|exact MI|exact J|exact SHB0|exact SZV|exact VT|exact WFC|exact RI| |exact RV|exact RSH|].
   - eapply rng_sub;[exact RS|lia|unfold SAU_DS_FRAME in ESP;lia].
   - intros m1 mx M1 W1 I1 RES.
     assert (ST1:stk psegsAUS m1 (ac_lo F) (ac_s1 F)).
     { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact ST0| |exact W1].
       destruct SITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
       change (AddrAUS.img_hi<=V_A F) in VIM;lia. }
     destruct (QueryStackAU.arm_minv_stackSA librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
       ltac:(operation_cell) ltac:(operation_cell) F FB R d s m m1 c lo mid sv 8 OK ESP BK LEN FP MC DF DK ltac:(lia) ltac:(lia) M1 W1 I1 ST1) as (MC1 & DF1 & DK1 & P1).
     assert (FD1:rw_cells psegsAUS m1 (ac_s1 F+112) [C8(wz fd)]).
     { eapply rw_cells_transport;[exact FD|exact M1|exact W1|];cbn [disjoint_from cells_size csize];intuition lia. }
     assert (HR:hs_rel hp (d_h d) (mv_h c)) by (unfold vm_rel in REL;tauto).
     pose proof (vw_h_len _ WF) as DL.
     destruct RES as [(-> & N)|(i & n & IR & PRE & NTH & VAT' & MU & WM & MI')].
     + pose proof (ForgetFdModelAU.miss m d c LA LBL fd (proj1 LR) HR DL N) as EQ.
       assert (E:sd_h d (forget_fd fd (d_h d))=d) by (rewrite EQ;destruct d;reflexivity).
       eapply K;[rewrite E;exact MC1|rewrite E;trivial|exact DF1|exact DK1|exact P1|exact FD1].
     + destruct (ForgetFdModelAU.hit m d c LA LBL fd i n (proj1 LR) HR DL IR PRE NTH) as (EQ & PAY).
       assert (E:sd_h d (forget_fd fd (d_h d))=ArmSpecSA.hclr (Z.to_N i) d)
         by (unfold ArmSpecSA.hclr;rewrite EQ;unfold forget_slot;replace (N.of_nat (Z.to_nat i)) with (Z.to_N i) by lia;reflexivity).
       destruct (DriverAstrRowsAU.restore F FB R d s m1 mx c lo mid sv i fd OK ESP BK LEN MC1 DF1 DK1 IR PAY VAT' MU WM MI') as (MC2 & DF2 & DK2 & P2).
       eapply K;[rewrite E;exact MC2|rewrite E;apply ASpKitTDSAU.dinv_clear_slotA|exact DF2|exact DK2|eapply ASpPresSAU.presFA_trans;[exact P1|exact P2]|].
       eapply rw_cells_transport;[exact FD1|exact MU|exact WM|]. cbn [disjoint_from cells_size csize]. intuition lia.
 Qed.
End Forget.
