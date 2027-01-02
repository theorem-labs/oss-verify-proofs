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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gz_defrep := GzRepsCAU.gz_defrepCA.
Local Notation gz_infrep := GzRepsCAU.gz_infrepCA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StringCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeI6a CalleeF6a AsanCalleeF6a GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA A_zallocA ShadowKitA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MessageStringAU DriverAstrSlotOutputAU DriverAstrSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A57_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module EF := ExecF.
Section StringCall.
  Context {rc:runConstT}.
  Lemma ready_with P F FB RNG (d:DS) (s:PStateA) m c a str :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA (arm_ctxA F FB) RNG ->
    MemInvAc P hp AI (arm_ctxA F FB) RNG d s m c -> MessageStringAU.string_data RNG m a str ->
    exists slack, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m (ac_s1 F) a (map (Z_to_bv 8) str) slack.
  Proof.
    intros AOK ESP FP MC (P0 & BY & slack & BA & PAD & TOP & SHZ & WIN & RSTR & RSH).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff P hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & STK & _ & RTC & SZ0 & _).
    pose proof FP as (FSTK & _ & FIMG & _).
    change (ac_lo F) with (ac_lo (arm_ctxA F FB)) in *.
    cbn [arm_ctxA push_fkA ac_sp ac_lo ac_L] in HP,STK,SZ0,FSTK.
    pose proof AOK as (A32 & LO & DEPTH & AB & HI & _ & _ & TOPL & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    exists slack. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA. split.
    { replace (length (map (Z_to_bv 8) str)+S (length slack))%nat with
        (length (map (Z_to_bv 8) str++Z_to_bv 8 0::slack)) by (rewrite length_app;reflexivity).
      pose proof (bytes_at_rdn psegsAUS m a _ 0 _ BA (le_n _)) as R.
      cbn [skipn] in R. rewrite firstn_all,Z.add_0_r in R. exact R. }
    rewrite length_map. unfold zlength in *. unfold SAU_DS_FRAME, ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK,HIGHMEM_LO,ATOP_MIN in *.
    split;[apply SU_A57_proof.nonul57;exact BY|]. split;[replace (a+Z.of_nat (length str)+1) with (a+(Z.of_nat (length str)+1)) by lia;exact PAD|].
    split;[lia|]. split;[lia|]. split;[exact SHZ|]. split;[exact WIN|]. split;[exact RTC|].
    split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobRelroHeapA.rtsl_heapA AI _ _ _ _ _ HP)|]. split;[exact MI|]. split;[lia|]. split;[lia|].
    split.
    { unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F-131072) 131072);[| | | | |exact SZ0];lia. }
    split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped;[exact STK|lia|lia|lia]|]. split;[left;lia|]. split;[exact FIMG|].
    split;[eapply EF.rng_sub;[exact FSTK|lia|lia]|]. split;[exact RSTR|exact RSH].
  Qed.
  Lemma ready F FB RNG (d:DS) (s:PStateA) m c a str :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA (arm_ctxA F FB) RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> MessageStringAU.string_data RNG m a str ->
    exists slack, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m (ac_s1 F) a (map (Z_to_bv 8) str) slack.
  Proof. apply ready_with. Qed.
  Lemma call F FB RNG (d:DS) (s:PStateA) m c sv off sb w a str ret (Q:machine_state->Prop)
    (rcw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) FR fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> off mod 8=0 -> LK.slot_okA off 4 (off/8) 1 ->
    DriverAstrSlotAU.at_slot F FB RNG d s c sv off m sb w -> MessageStringAU.string_data RNG m a str ->
    (forall m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,
      DriverAstrSlotAU.at_slot F FB RNG d s c sv off m' sb w -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
      munch [(ac_s1 F-4096,ac_s1 F);(shadow_of (ac_s1 F-4096),shadow_of (ac_s1 F-4096)+512)] m m' -> wmono psegsAUS m m' ->
      EF.evtF psegsAUS RNG Q (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2
        (wz (zlength str)) b1 b2 b3 b4 b5 b6 b7 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) FR (wz ret) fc None m' (seg_rom psegsAUS))) ->
    EF.evtF psegsAUS RNG Q (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz a) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f___wrap_strlen) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RA OK ESP BK LSV O8 SLOT E DATA K. pose proof E as (FP & MC & _).
    destruct (ready F FB RNG d s m c a str OK ESP FP MC DATA) as (sl & R & NN & PAD & A0 & A1 & SHZ & WIN & RT & REAL & MI & S0 & S1 & SS & MAPPED & SEP & FRNG & SRNG & STR & SH).
    pose proof OK as (A32 & LO & DEPTH & AB & HI & _). pose proof (@ATOP_lo rc) as AL.
    assert (US:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
    unfold arm_regsSAU. eapply EF.evtF_cut.
    { eapply (AsanCalleeF6a.strlen_run6aF_ok RNG);rewrite ?US;try eassumption;try reflexivity. }
    cbv beta. intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & AG & SZ & GROW & MI').
    rewrite US in AG,SZ. rewrite RA,length_map.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE & _).
    destruct (StringCloseAU.strlen_closeNMS librep hp AI ltac:(first [DriverAstrCallsAU.operation_frame|operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|operation_cell])
      ltac:(first [DriverAstrCallsAU.operation_frame|operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|operation_cell]) (arm_ctxA F FB) RNG d s m m' c LA LBL er
      (ac_s1 F) SITE MO (conj AG (conj SZ (conj GROW MI'))) ltac:(unfold SAU_DS_FRAME in ESP;Z.div_mod_to_equations;lia)
      ltac:(cbn [arm_ctxA push_fkA ac_sp];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia) ltac:(cbn [arm_ctxA push_fkA ac_sp];unfold SAU_DS_FRAME in *;lia)) as (MC' & PV & MU & WM).
    assert (KP:forall x, ac_s1 F<=x<2^64 -> m' (wa x)=m (wa x)).
    { intros x D. apply MU. rewrite wa_unsigned by (unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
      cbn [outside]. rewrite shadow_of_div. unfold SHB,ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *. repeat split;Z.div_mod_to_equations;lia. }
    destruct (DriverAstrSlotOutputAU.output F FB RNG RNG d d s s m m' c c sv off sb w OK ESP BK LSV O8 SLOT E
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl _ _) MC' PV WM KP) as (E' & PR). apply K;assumption.
  Qed.
End StringCall.
