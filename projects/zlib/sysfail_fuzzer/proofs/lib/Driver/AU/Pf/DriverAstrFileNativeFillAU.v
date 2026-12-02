(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileFillSiteAU DriverAstrFileWindowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA A_fillF A_fillFW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileFillSiteAU FileWindowAU FileArrayCellsAU FileStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill H_stageSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation buf:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_file.
Section NativeFill.
 Context {rc:runConstT}.
 Lemma fill F FB R (d:DS) s m c sv (n:Z) t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc :
   ctx29 F FB sv -> st29c librep hp AI F FB R d s m c sv -> 0<zlength (d_prog d) -> 0<n<65536 ->
   cnt29 F m n -> mv_rng c=d_rng d ->
   let e:=H_fill.fb_list (Z.to_nat n) (d_rng d) in let x:=H_fill.fb_last (Z.to_nat n) (d_rng d) in
   ExecF.evtF psegsAUS R (fun ms=>exists r mx,
      ret29 F FB (wz 1) SA29_FILLED r (wz buf) s7 s8 s9 s10 (wz (V_A F)) fc mx ms /\
      st29c librep hp AI F FB R (sd_rng d x) s mx (set_rng c x) sv /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ cnt29 F mx n /\ bytes_at psegsAUS mx buf (to_bytes e) /\ src_win29 F R mx buf n)
   (MS (arm_regsSAU F FB (wz 1) (wz SA29_FILLED) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz buf) (wz n)
       a3 a4 a5 a6 a7 (wz buf) s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_fill) fc None m (seg_rom psegsAUS)).
 Proof.
   intros CTX ST LP N CNT ER. cbv zeta. pose proof CTX as (OK & ESP & BK & LEN).
   destruct ST as (FP & MC & (lo & mid & DF) & DK).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available librep hp AI F FB R d s m c OK ESP BK FP MC LP)
     as (V & P & MI & PRE & ST & DEP & ATP & SEP & END & PL & SB & SZ & SP & VR & PR & VI & FS & FI & FV & FVS & FRP & FPHS & REL & WF).
   pose proof PRE as (WFC & VAL & _). pose proof OK as (AL & LO & ROOM & AB & HI & _).
   pose proof (@ATOP_lo rc) as AT. unfold ARM_STACK_A,SAU_DS_FRAME in ROOM,ESP.
   destruct (proj1 (MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
   assert (BUFS:sbufs_cellsA m) by (unfold MemInvAo in MO;tauto).
   destruct BUFS as (_ & (fb & FBW) & _).
   set (nn:=Z.to_nat n). assert (NE:Z.of_nat nn=n) by (unfold nn;lia).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileArrayCellsAU.rw_cells_CB_split3_29 m buf 65536 0 nn fb ltac:(change (Z.to_nat n<=Z.to_nat 65536)%nat;apply Z2Nat.inj_le;lia) FBW) as (_ & QW & _).
   change (rw_cells psegsAUS m buf [CB nn (firstn nn (skipn 0 fb))]) in QW.
   destruct (DriverAstrFileWindowAU.window F FB R d s m c n OK ESP FP MC ltac:(lia)) as (SZ0 & [Z0|(SZB & WIN & SFR & DR)] & AP);[lia|].
   pose proof FP as (_ & _ & _ & SHI & _).
   assert (SFR0:ExecF.rng R (shadow_of buf) (Z.of_nat (nshz buf n))).
   { eapply ExecF.rng_sub';[exact SHI|]. unfold nshz,shadow_of.
     rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold SHB. Z.div_mod_to_equations;lia. }
   unfold arm_regsSAU. eapply ExecF.evtF_mono.
   { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillFW.dsl_fill_above_shadow_cells R (ac_s1 F) (V_A F) c buf n (firstn nn (skipn 0 fb)) (ac_lo F) m FR fc);
       first [assumption|left;unfold VSIZE,SAU_V_SIZE in *;lia|right;unfold VSIZE,SAU_V_SIZE in *;lia|
         intros POS;exact (conj DR SFR0)|intros POS;repeat split;try exact SZB;unfold amem_rng,SHB,HIGHMEM_LO;lia|lia]. }
   intros ms (ra & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & mx & -> & MU & WM & MI' & V' & NEW & _).
   assert (RE:ret_pc (wz SA29_FILLED)=wz SA29_FILLED) by (apply bv_eq;vm_compute;reflexivity). rewrite RE.
   set (x:=H_fill.fb_last nn (d_rng d)). set (e:=H_fill.fb_list nn (d_rng d)).
   rewrite ER in V',NEW. fold nn x e in NEW,V' |- *.
   pose proof (vw_rng _ WF) as RR. assert (XR:0<=x<2^64) by (apply H_stageSU.fb_last_range;exact RR).
   destruct (DriverAstrFileFillSiteAU.filled F FB R d s m mx c n x (to_bytes e) OK ESP BK MC N XR MU WM MI' V' NEW) as (MC' & PRES).
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
   pose proof (PlanMemoryAU.v_belowA F (actx_okA_site F OK)) as VB.
   assert (DI:forall a k, ac_s1 F<=a -> 0<=k -> disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA (ac_s1 F) (V_A F) buf n) a k).
   { intros a k LOW KL. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA;cbn [disjoint_from];unfold SAU_V_SIZE in VB;repeat split;try exact I;lia. }
   assert (DF':dframeA F FB lo mid sv mx).
   { eapply rw_cells_transport;[exact DF|exact MU|exact WM|apply DI;lia]. }
   assert (CW:cnt29 F mx n).
   { eapply rw_cells_transport;[exact CNT|exact MU|exact WM|apply DI;lia]. }
   assert (DK':dfkA FB mx).
   { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK) as (IL & F0 & FT & _).
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB R d s m c LA LBL err OK MO) as (_ & APF).
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dfkA_keepSA;[exact DK|exact MU|exact WM| |];unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA;cbn [disjoint_from].
     - change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=FB) in IL. change (FB+1024<=ATOP) in FT. unfold SAU_V_SIZE in APF. repeat split;try exact I;lia.
     - change (FB+1024<=ATOP) in FT. pose proof (@ATOP_hi rc) as ATH.
       assert (SBD:SHB<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of FB /\
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of FB+108<=HIGHMEM_LO).
       { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
         unfold SHB,HIGHMEM_LO;Z.div_mod_to_equations;lia. }
       unfold amem_rng,VSIZE in VR. unfold HIGHMEM_LO,SHB,ATOP_MIN in *.
       repeat split;try exact I;lia. }
   destruct (DriverAstrFileWindowAU.window F FB R (sd_rng d x) s mx (set_rng c x) n OK ESP FP MC' ltac:(lia)) as (_ & BUF & AP').
   exists b0,mx. split.
   { exists ra,u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,t4,t5,t6,FR;reflexivity. }
   split;[exact (conj FP (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
   split;[exact PRES|]. split;[exact CW|]. split;[|exact (conj BUF AP')].
   pose proof (proj2 (proj1 NEW)) as BAT. cbn [cells_bytes cbytes] in BAT. rewrite app_nil_r in BAT. exact BAT.
 Qed.
End NativeFill.
