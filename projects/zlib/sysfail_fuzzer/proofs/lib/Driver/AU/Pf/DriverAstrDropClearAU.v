(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrDropClearStateAU DriverAstrDropKillAU DriverAstrKillAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA SpillFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DropStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DropClearStateA DropAfterA DriverKillA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU RTlsA.
#[local] Abbreviation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DropClearNativeA DropKillA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeInsertionProofA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
Section Clear.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (i:N) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (LA LBL:list ablk3) (er:word) (sv:list word) (lo mid:list BvBase.byte).
Variables (ra s0 s1 s2:word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F-DriverAstrDropKillAU.depth).
#[local] Abbreviation slot := (Z.of_N i).
#[local] Abbreviation save m := (DropStackAU.saved (ac_s1 F) ra s0 s1 s2 m).
Variable resv:list (Z*Z).
#[local] Abbreviation kill := (DslZlibDS.z_killS (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Variables t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 : word.
Lemma run (Q:unit*DS->PStateA->ExecF.footprint->machine_state->Prop) FR fc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 MemInvAo LR HP AI G R d s m c LA LBL er -> dframeA F FB lo mid sv m -> dfkA FB m -> save m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 frm0 fc -> dinv d -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> (i<16)%N -> 0<zlength (d_prog d) ->
 h_kind (nthN i (d_h d) h_empty)=3 \/ h_kind (nthN i (d_h d) h_empty)=4 ->
 (forall dk s' R' FR' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' -> fpA F R' -> frm0 fc' -> MemInvAc LR HP AI G R' dk s' m' (DriverAstrDropClearStateAU.cell c slot) ->
   dframeA F FB lo mid sv m' -> dfkA FB m' -> save m' -> presFA AI G (winArmSAU F FB) m m' ->
   dinv dk -> kill_frame (hclr i d) dk ->
   Q (tt,dk) s' R' (DriverAstrDropKillAU.returned F ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 FR' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslPrimD.dsl_hclear kill i d) s Q
 (MS (mkR (wz DriverAstrDropKillAU.back) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 ss0 ss1 (wz (V_A F)) (wz slot) a2 a3 a4 a5 a6 a7 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_hclear) fc None m (seg_rom psegsAUS)).
Proof.
 intros ok top fake len fp inv df fk saved kit fr di ticks small prog kind next.
 pose proof inv as (_ & rel & wf & _ & _ & _ & rep & _).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.slot_factsA LR HP DriverAstrRepAU.kinds G d c m (pws c) LA LBL slot rel wf rep ltac:(lia))
   as (kd & pv & n & row & kd_eq & ptr & pbound & num & def & inf & _).
 rewrite !N2Z.id in kd_eq,def,inf. assert (k:kd=3 \/ kd=4) by lia.
 assert (closed:MemInvAc LR HP AI G R d s m c) by (apply MemInvAc_iff;now exists LA,LBL,er).
 pose proof ok as (al & _ & room & _). unfold ARM_STACK_A in room. pose proof top as t;unfold SAU_DS_FRAME in t.
 unfold DslPrimD.dsl_hclear.
 apply (RuntimeInsertionProofA.implMDA_run_bind R _ (fun d0:DS=>(nthN i (d_h d0) h_empty,d0)));[intros;reflexivity|]. cbn [fst snd].
 rewrite (proj2 (Z.eqb_neq (h_kind (nthN i (d_h d) h_empty)) 0) ltac:(lia)).
 apply RuntimeInsertionProofA.implMDA_modify_bind.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 eapply (DropClearNativeA.run _ F FB R d s m c sp slot kd pv n FR fc);
    first [exact ok|exact top|exact fake|exact fp|exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) closed))|exact prog|exact k|exact row|solve [unfold DriverAstrDropKillAU.depth,ARM_STACK_A;Z.div_mod_to_equations;lia]|idtac].
 intros m1 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 clear1. apply ExecF.evtF_done.
 destruct k as [D|I].
 - destruct (proj1 def D) as (z & ds & obj). unfold DslZlibDS.z_killS. rewrite obj,D. cbn [DropClearNativeA.entry Z.eqb].
   eapply (DriverAstrDropKillAU.run F FB i R d s m m1 c LA LBL er sv lo mid ra s0 s1 s2 pv 3 n _ _
       v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 Q FR fc);
       first [exact (DriverAstrKillAU.deflate resv G d i z ds pv obj)|assumption|now rewrite <- D].
 - destruct (proj1 inf I) as (z & st & obj). unfold DslZlibDS.z_killS. rewrite obj,I. cbn [DropClearNativeA.entry Z.eqb].
   eapply (DriverAstrDropKillAU.run F FB i R d s m m1 c LA LBL er sv lo mid ra s0 s1 s2 pv 4 n _ _
       v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 Q FR fc);
       first [exact (DriverAstrKillAU.inflate resv G d i z st pv obj)|assumption|now rewrite <- I].
Qed.
End Clear.
