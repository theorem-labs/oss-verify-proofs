(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRealHandleAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA A_u16f A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_take ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileHeapAU RealOutFrameAU RealHandleAU SAU_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileTakeModelA SA_A28_proof.
Module AKM:=ArmKitM1SA. Module O:=SA_A28_proof.
Section Take.
 Context {rc:runConstT}.
 Theorem take_call : TAKE29_stmt librep hp AI.
 Proof.
   intros F FB R d0 d s m c sv rcw t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
     (OK & ESP & BK & LEN) (FP & MC & DF & DK) (ROOM & GZ & MF) FRM.
   assert (LP:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF);exact (proj2 ROOM)).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available librep hp AI F FB R d s m c OK ESP BK FP MC LP) as IN.
   destruct IN as (V & RO & MI & PRE & ST & H16 & ATP & SEP & END & PL & SHB0 & SHV & SHP & RV & RP & VI & RS & RI & RVC & RVS & RPC & RPS & REL & WF).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m DF) as (sold & FR0).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRealHandleAU.cell F FB R d s m c sv sold OK ESP FP MC FR0) as (C & AL8 & _ & _ & FO & FOS).
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
   pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
   change (shz0 psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A) in SZ0.
   pose proof OK as (A32 & LO & DEP & AB & HI & _ & _ & TOP & _).
   pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
   pose proof (PlanMemoryAU.v_belowA F (actx_okA_site F OK)) as VB.
   assert (SZO:shz0 psegsAUS m (ac_s1 F+112) 8).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub;[ | | | | |exact SZ0];unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia. }
   set (bs:=to_bytes (d_prog d)) in *.
   apply (implMDA_run29 R _ (AKM.takeDA SC_FILE));[apply AKM.dsl_take_runA|].
   unfold arm_regsSAU. eapply ExecF.evtF_mono.
   { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.dsl_take_specA R (ac_s1 F) (V_A F) (ac_s1 F+112) c bs 65536 (ac_lo F) sold m);
       first [assumption|right; unfold VSIZE,SAU_V_SIZE,ARM_STACK_A,SAU_DS_FRAME in *;lia|
         unfold amem_rng,SHB,HIGHMEM_LO,VSIZE,SAU_V_SIZE,ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia]. }
   intros ms (ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & MU & WM & MI' & V' & RO' & ST' & OUT & _).
   replace (ret_pc (wz SA29_RET_TAKE)) with (wz SA29_RET_TAKE) by (apply bv_eq;vm_compute;reflexivity).
   change (SC_FILE) with 65536%N in *.
   pose proof (FileTakeModelA.take_sim_max hp (ac_pay F) (ac_cfg F) 65536%N d c REL WF ltac:(lia)) as (SBY & SR & SW & SK).
   set (pc:=u16_pc c bs) in *. set (w:=H_take.take_w c bs 65536) in *.
   set (pt:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.take_ptrA c bs) in *. set (x:=pc+w).
   change (VAT psegsAUS mx (V_A F) (set_pc c x)) in V'.
   set (e:=fst (AKM.takeDA 65536 d)) in *.
   assert (D2:snd (AKM.takeDA 65536 d)=sd_pc d x).
   { rewrite O.takeDA_sdpc28A at 1. destruct SR as (_ & _ & EQ & _). change (x=d_pc (snd (AKM.takeDA 65536 d))) in EQ. rewrite <- EQ. reflexivity. }
   pose proof (vw_cur _ SW) as CUR2. rewrite D2 in CUR2. rewrite ?O.d_pc_sd_pc28A,?O.d_fe_sd_pc28A,?O.d_op_off_sd_pc28A in CUR2. assert (XR:d_op_off d<=x<=d_fe d) by lia.
   pose proof FR0 as (lo & j & PRE0 & _ & TAIL).
   assert (MUS:munch [(V_A F+16,V_A F+24);(ac_s1 F+120-184,ac_s1 F+120)] m mx).
   { refine (munch_weaken _ _ _ _ _ MU). intros a (VWIN & SWIN & _). cbn [outside] in *. repeat split;try exact I;lia. }
   replace (ac_s1 F+112+8) with (ac_s1 F+120) in MU by lia.
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.keep_after F FB R d s m mx c sv sold (wz w) 64 OK ESP BK LEN ltac:(lia) (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC)) DK FR0 MU WM OUT)
     as (FR' & DK' & PR).
   pose proof FR' as (lo' & j' & PX & CX & TX).
   assert (ST120:stk psegsAUS mx (ac_lo F) (ac_s1 F+120)).
   { pose proof (stk_of_rw_cells psegsAUS mx _ _ PX) as XA.
     change (Z.of_nat (cells_size (PlanMemoryAU.dframe_pre28A FB lo' j'))) with 112 in XA.
     pose proof (stk_of_rw_cells psegsAUS mx _ _ OUT) as XO. change (Z.of_nat (cells_size [C8 (wz w)])) with 8 in XO.
     replace (ac_s1 F+112+8) with (ac_s1 F+120) in XO by lia.
     exact (stk_merge _ _ _ (ac_s1 F) _ ST' (stk_merge _ _ _ (ac_s1 F+112) _ XA XO ltac:(lia)) ltac:(lia)). }
   assert (MC':MemInvAc librep hp AI (arm_ctxA F FB) R (sd_pc d x) s mx (set_pc c x)).
   { eapply PlanMemoryAU.minv_callstepA with (d:=d) (m:=m) (c:=c) (sp:=ac_s1 F+120) (k:=184);try DriverAstrCallsAU.operation_frame;try operation_cell;try assumption;
      try (change (ac_lo (arm_ctxA F FB)) with (ac_lo F); unfold SAU_DS_FRAME,ARM_STACK_A in *;lia);
      try (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in *;lia);try lia. }
   pose proof PRE as (WFC & ALC & VP & VB' & PL' & PCFE & FEPL & PP & SEPC).
   pose proof (H_u16.u16_bounds (mv_frame_end c) bs (mv_pc c) ltac:(lia)) as (UV & UP).
   assert (PCR: mv_pc c<=pc<=mv_frame_end c) by (unfold pc,u16_pc;lia).
   pose proof (wf_pc c WFC) as RPC0. unfold zu64 in RPC0.
   assert (WR: 0<=w<=65536 /\ (0<w -> pc+w<=mv_frame_end c)).
   { unfold w,H_take.take_w. cbv zeta. fold pc. destruct (Z.ltb_spec pc (mv_frame_end c));[|lia].
     pose proof (Z.mod_pos_bound (u16_val c bs) (65536+1) ltac:(lia)). lia. }
   assert (PTE:0<w -> pt=mv_prog c+pc).
   { intros WP. unfold pt,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.take_ptrA. cbv zeta; fold pc. destruct (Z.ltb_spec pc (mv_frame_end c));[reflexivity|]. specialize (proj2 WR WP);lia. }
   assert (BY:Forall (fun b=>0<=b<256) e) by (apply AKM.takeD_bytes;exact (vw_prog _ WF)).
   assert (LE:Z.of_nat (length e)=w).
   { assert (E:length (to_bytes e)=Z.to_nat w).
     { rewrite SBY. unfold H_stage.take_src. cbn [fst]. rewrite length_firstn,length_skipn.
       change (Z.of_N 65536) with 65536. fold bs pc w. destruct (Z.eq_dec w 0) as [->|NZ];[reflexivity|].
       specialize (proj2 WR ltac:(lia));lia. }
     unfold to_bytes in E. rewrite length_map in E. lia. }
   assert (BAT:bytes_at psegsAUS mx pt (to_bytes e)).
   { destruct (Z.eq_dec w 0) as [W0|NW].
     - assert (e=[]) as -> by (destruct e;cbn in LE;[reflexivity|lia]).
       apply bytes_at_nil. unfold pt,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.take_ptrA;cbv zeta;fold pc.
       destruct (Z.ltb_spec pc (mv_frame_end c));[unfold amem_rng in RP;unfold SHB,HIGHMEM_LO in *;lia|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.A_EMPTY_STR;lia].
     - rewrite PTE by lia. rewrite SBY. unfold H_stage.take_src;cbn [fst]. apply PlanMemoryAU.bytes_at_firstn28A.
       pose proof (PlanMemoryAU.bytes_at_skipn28A mx (mv_prog c) bs (Z.to_nat pc) RO') as SL.
       replace (Z.of_nat (Nat.min (Z.to_nat pc) (length bs))) with pc in SL by lia. exact SL. }
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC') as (LA' & LBL' & err' & MO').
   pose proof MO' as (_ & _ & _ & _ & _ & HP' & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
   pose proof SITE as (_ & _ & _ & _ & _ & _ & SINB & _).
   destruct (ac_buf (arm_ctxA F FB)) as [[pb Ab] nb] eqn:EB.
   assert (INH:In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb) (LBa (arm_ctxA F FB) LA' LBL')).
   { apply in_or_app;left;apply in_map_iff;exists (pb,Ab,nb);split;[reflexivity|apply in_or_app;left;exact SINB]. }
   unfold ab3_addr,ab3_size in IB1,IB3. cbn [fst snd] in IB1,IB3.
   change (d_prog (sd_pc d x)) with (d_prog d) in *.
   pose proof REL as (Q1 & Q2 & _). change (mv_prog c=ac_pay (arm_ctxA F FB)) in Q1.
   assert (ZCF:0<=zlength (d_cfg (sd_pc d x))) by (unfold zlength;lia).
   assert (SLB:0<w -> Ab<=pt /\ pt+w<=Ab+nb).
   { intros WP. rewrite PTE by exact WP. pose proof (proj2 WR WP) as PW. unfold zlength,Prelim.zlength in *. lia. }
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ mx pb Ab nb HP' INH) as (_ & (ABK & _ & _ & _) & _).
   assert (PTB:0<pt<2^64).
   { unfold pt,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.take_ptrA;cbv zeta;fold pc. destruct (Z.ltb_spec pc (mv_frame_end c)).
     - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ ABK) as (_ & AA & TT & _). unfold zlength,Prelim.zlength in *;lia.
     - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.A_EMPTY_STR;lia. }
   assert (WIN:src_win29 F R mx pt w).
   { destruct (Z.eq_dec w 0) as [->|NZ];[split;left;reflexivity|]. destruct (SLB ltac:(lia)) as [LOW HIGH].
     exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileHeapAU.heap_window F FB R s LA' LBL' mx pb Ab nb pt w OK ESP HP' INH LOW HIGH (proj1 WR)). }
   cbn [fst snd]. rewrite D2. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|]. exists pt,fc,mx,(set_pc c x). split.
   { exists ra,t0,t1,t2,b1,b2,b3,b4,b5,b6,b7,t3,t4,t5,t6,FR. reflexivity. }
   split;[exact FRM|]. split;[exact (conj FP (conj MC' (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.pack _ _ _ _ _ FR') DK')))|].
   split;[exact PR|]. split.
   - exact (conj ROOM (conj GZ (ArmKitPA.mf_transA 0 0 _ _ _ MF (SA_A29_proof.mf_sd_pc29 0 d x ltac:(lia) ltac:(pose proof REL as (_ & _ & EC & _);unfold x;lia)) ltac:(lia) ltac:(lia)))).
   - fold e. rewrite LE. split;[exact OUT|]. split;[exact BY|]. split;[unfold SysState.FILE_MAX;lia|]. exact (conj PTB (conj BAT WIN)).
 Qed.
End Take.
