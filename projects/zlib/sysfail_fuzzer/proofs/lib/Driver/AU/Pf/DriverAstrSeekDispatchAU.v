(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.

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

Local Notation librep := DriverAstrRepAU.rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzStateAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferHeapPostAU BufferMachineAU GzErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl2 GzReadOperationsAU GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_model SA_A50_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrSeekTellAU SeekSelectAU SeekTailWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation off_for hn wh x mag g := (ArmsGz4951S.gz_seek_off hn wh (Z.to_N x mod 6)%N mag (GzqS.gztell_m g)).
Section Dispatch.
 Context {rc:runConstT}.
 Lemma dispatch F FB R (d:DS) s m c sv i g p hn b x mag (Q:machine_state->Prop) (FR:bvmap 5 word) fc
  (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x25 x26 x27 x28 x29 x30 x31:word) :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  0<p<2^64 -> (i<16)%N -> h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) -> nthN i (pws c) 0=p ->
  0<=hn<2^64 -> rw_cells psegsAUS m (ac_s1 F+112) [C8 (wz hn)] ->
  0<=b<256 -> 0<=x<256 -> 0<=mag<65536 ->
  let wh:=b mod 4 in let off:=off_for hn wh x mag g in
  (forall m' (u13 u14:word), MemInvAc librep hp AI (arm_ctxA F FB) R d s m' c ->
    (exists lo mid,dframeA F FB lo mid sv m') -> dfkA FB m' -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
    ExecF.evtF psegsAUS R Q (MS (mkR (wz SA50_RET_SEEK) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz p) (wz off) (wz wh)
        u13 u14 x15 x16 x17 (wz FB) x19 x20 (wz p) (wz off) (wz (FB+96)) (wz wh) x25 x26 x27 x28 x29 x30 x31)
        FR (wz AddrAUS.f_gzseek) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz mag) x11 x12 x13 x14 x15 x16 x17
      (wz FB) x19 x20 (wz p) x22 (wz x) (wz b) x25 x26 x27 x28 x29 x30 x31) FR (wz pc_index) fc None m (seg_rom psegsAUS)).
 Proof.
 intros OK ESP BK LEN FP MC DF DK DI PR SL HG PW HN CW BR XR MR. cbv zeta;intro K.
 pose proof (SA_A50_proof.off50_cases hn (b mod 4) x mag (GzqS.gztell_m g) XR) as (C0 & C1 & C2 & C3 & C4 & C5).
 pose proof OK as (_ & LO & ROOM & TOP & HIGH & _ & _ & CEILING & _). pose proof (@ATOP_lo rc) as ATL. unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *.
 assert (SR:0<=ac_s1 F<2^47) by lia. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_numA FB BK) as (FB0 & FB1 & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (la & lb & er & MO).
 pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
 pose proof FP as (RS & _ & RI & _).
 eapply (reduce_offset _ R (ac_s1 F) FB hn x);[exact XR|exact HN|exact SR|lia|exact MI|exact CW|eapply ExecF.rng_sub;[exact RS|lia|lia]|exact RI|].
 intros v11 v13. eapply (fold_index _ R (x mod 6) (if hn =? 2 then 1 else 0) b);
 [apply Z.mod_pos_bound;lia|destruct (hn=?2);[right|left];reflexivity|exact BR|].
 set (k:=SA_A50_walk.sa50_os (x mod 6) (if hn=?2 then 1 else 0)) in *.
 assert (KR:0<=k<=5) by (apply SA_A50_walk.sa50_os_range;apply Z.mod_pos_bound;lia).
 eapply (pick _ R k);[lia|exact MI|exact RI|]. intros v10 v11'.
 assert (PR0:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m) by (intros a P H;split;[reflexivity|auto]).
 assert (CASES:k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5) by lia.
 destruct CASES as [E|[E|[E|[E|[E|E]]]]];rewrite E;cbn [case_pc].
 - eapply sa50_s6. rewrite (C0 E) in K. exact (K _ _ _ MC DF DK PR0).
 - eapply sa50_o1,sa50_s6. rewrite (C1 E) in K. exact (K _ _ _ MC DF DK PR0).
 - eapply sa50_o2,sa50_s6. rewrite (C2 E) in K. exact (K _ _ _ MC DF DK PR0).
 - rewrite (C3 E) in K.
   eapply (sa50_o3 _ R (b mod 4));[apply Z.mod_pos_bound;lia| |].
   + intros NE u10. rewrite (proj2 (Z.eqb_neq _ _) NE) in K. cbn in K.
     eapply sa50_s6. exact (K _ _ _ MC DF DK PR0).
   + intros EQ. eapply (DriverAstrSeekTellAU.tell F FB R d s m c sv i g p);
       [exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|exact DF|exact DK|exact DI|lia|exact SL|exact HG|exact PW|].
     intros y11 y12 y13 y14 mx (FPx & MCx & DFx & DKx) PRES RANGE.
     rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SA50_RET_TELL ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;reflexivity)).
     rewrite (proj2 (Z.eqb_eq _ _) EQ) in K. cbn [andb] in K.
     eapply (sa50_o3b _ R (GzqS.gztell_m g));[exact RANGE| |].
     * intros LE. rewrite (proj2 (Z.ltb_ge _ _) LE) in K. eapply sa50_s6. exact (K _ _ _ MCx DFx DKx PRES).
     * intros GT t. rewrite (proj2 (Z.ltb_lt _ _) GT) in K. eapply sa50_s6. exact (K _ _ _ MCx DFx DKx PRES).
 - eapply sa50_o4;[exact MR|]. eapply sa50_s6. rewrite (C4 E) in K. exact (K _ _ _ MC DF DK PR0).
 - eapply sa50_o5;[exact MR|]. eapply sa50_s6. rewrite (C5 E) in K. exact (K _ _ _ MC DF DK PR0).
 Qed.
End Dispatch.
