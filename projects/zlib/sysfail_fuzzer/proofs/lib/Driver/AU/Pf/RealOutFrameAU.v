(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation KGZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSlotCallSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gz_defrep := GzRepsCAU.gz_defrepCA.
Local Notation gz_infrep := GzRepsCAU.gz_infrepCA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PlanMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA QueryStackAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module O:=PlanMemoryAU.
Section RealSlot.
  Context {rc:runConstT}.
  Definition frame F FB sv m word :=
    exists lo j, rw_cells psegsAUS m (ac_s1 F) (O.dframe_pre28A FB lo j)
      /\ rw_cells psegsAUS m (ac_s1 F+112) [C8 word] /\ rw_cells psegsAUS m (ac_s1 F+120) (map C8 sv).
  Lemma open_frame F FB sv m :
    (exists lo mid,dframeA F FB lo mid sv m) -> exists w, frame F FB sv m w.
  Proof.
    intros (lo & mid & DF). destruct (O.dframe_oc28A F FB lo mid sv m DF) as (j & w & FR).
    destruct (proj1 (rw_cells_app _ _ _ _ _) FR) as (P & S).
    destruct (proj1 (rw_cells_app _ _ _ _ _) S) as (C & T).
    exists w,lo,j. split;[exact P|]. split;[exact C|].
    change (rw_cells psegsAUS m (ac_s1 F+112+8) (map C8 sv)) in T.
    replace (ac_s1 F+120) with (ac_s1 F+112+8) by lia. exact T.
  Qed.
  Lemma pack F FB sv m w : frame F FB sv m w -> exists lo mid,dframeA F FB lo mid sv m.
  Proof.
    intros (lo & j & P & C & T). exists lo. apply (O.dframe_pack28A F FB lo j w sv m).
    apply (proj2 (rw_cells_app _ _ _ _ _)). split;[exact P|]. apply (proj2 (rw_cells_app _ _ _ _ _)). split;[exact C|].
    change (rw_cells psegsAUS m (ac_s1 F+112+8) (map C8 sv)). replace (ac_s1 F+112+8) with (ac_s1 F+120) by lia. exact T.
  Qed.
  Lemma update F FB sv m m' W w w' : length sv=13%nat -> frame F FB sv m w -> munch W m m' -> wmono psegsAUS m m' ->
    disjoint_from W (ac_s1 F) 112 -> disjoint_from W (ac_s1 F+120) 104 ->
    rw_cells psegsAUS m' (ac_s1 F+112) [C8 w'] -> frame F FB sv m' w'.
  Proof.
    intros LEN (lo & j & P & _ & T) MU WM LP LS C. exists lo,j. split.
    - eapply rw_cells_transport;[exact P|exact MU|exact WM|exact LP].
    - split;[exact C|]. eapply rw_cells_transport;[exact T|exact MU|exact WM|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A28_proof.cells_size_map_C8_28A,LEN. exact LS.
  Qed.
  Definition windows F (depth:Z) := [(V_A F+16,V_A F+24);(ac_s1 F+112,ac_s1 F+120);(ac_s1 F-depth,ac_s1 F)].
  Lemma keep_after F FB RNG d s m m' c sv w w' depth :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> 0<=depth<=64 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m -> frame F FB sv m w ->
    munch (windows F depth) m m' -> wmono psegsAUS m m' -> rw_cells psegsAUS m' (ac_s1 F+112) [C8 w'] ->
    frame F FB sv m' w' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros OK SP BK LEN DEP MC DK FR MU WM C.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE & _).
    pose proof (QueryStackAU.v_belowA F (actx_okA_site F OK)) as VB.
    pose proof OK as (A32 & LO & ROOM & AB & HI & _ & _ & _ & _ & FKA & (cf & CF & CS) & _).
    pose proof (FKA _ CF) as VBK. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VBK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK) as (_ & FB0 & FT & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_disj_band _ _ VBK) as VBAND.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL er OK MO) as (_ & AP).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold ARM_STACK_A,SAU_DS_FRAME in *. split.
    - eapply update;[exact LEN|exact FR|exact MU|exact WM| | |exact C];
        unfold windows;cbn [disjoint_from];unfold SAU_V_SIZE in VB;repeat split;try exact I;lia.
    - split.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dfkA_keepSA;[exact DK|exact MU|exact WM| |]; unfold windows;cbn [disjoint_from].
        * unfold SAU_V_SIZE in AP. repeat split;try exact I;lia.
        * unfold V_A,SAU_V_OFF,SAU_V_SIZE,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,SHB,HIGHMEM_LO,ATOP_MIN in *;rewrite shadow_of_div;unfold SHB.
          Z.div_mod_to_equations;repeat split;try exact I;lia.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' (windows F depth) [] HEAP SITE MU WM)].
        * intros a H. right;exact H.
        * unfold windows. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_cons_V;[unfold V_A;cbn [arm_ctxA push_fkA ac_fr];lia|unfold V_A,SAU_V_SIZE;cbn [arm_ctxA push_fkA ac_fr];lia|].
          do 2 (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_cons_stk;[cbn [arm_ctxA push_fkA ac_lo];lia|cbn [arm_ctxA push_fkA ac_sp];lia|]). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_nil.
        * intros iv [].
  Qed.
End RealSlot.
