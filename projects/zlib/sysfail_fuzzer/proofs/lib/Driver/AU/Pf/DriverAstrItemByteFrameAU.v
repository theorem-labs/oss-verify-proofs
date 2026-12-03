(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32 A_u32F A_vop_libA A_u16f AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LawsGlueA ShzArithA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU DsFrameSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA A_zallocA ArmReadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_take ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_rkzsiteS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PlanMemoryAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module U8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation M := (MemInvAc LR HP AI).

Lemma read_byte_frame {rc : runConstT} (F : actxA) (FB : Z) (RNG : EF.footprint) (d : dstate aptrA zt zobj)
    (s : PStateA) (m : mem) c (sv : list word)
    (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
  actx_okA F -> ac_sp F=ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F RNG -> M (arm_ctxA F FB) RNG d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  0<zlength (d_prog d) ->
  (forall m1 (u1 z11 z12 z13 z14 z15 : word),
    M (arm_ctxA F FB) RNG (sd_pc d (U8.u8_pc c)) s m1 (set_pc c (U8.u8_pc c)) ->
    (exists lo mid,dframeA F FB lo mid sv m1) -> dfkA FB m1 -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1 ->
    munch [(V_A F+16,V_A F+24);(ac_s1 F-16,ac_s1 F)] m m1 ->
    EF.evtF psegsAUS RNG Q (MS (mkR u1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (U8.u8_val c (to_bytes (d_prog d)))) z11 z12 z13 z14 z15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m1 (seg_rom psegsAUS))) ->
  EF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)).
Proof.
  intros AOK SPEQ ABLK LSV FP MC REAL DFK PLP POST.
  pose proof (actx_site_pushA F FB AOK ABLK) as ASITE.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadA.rd_pre_ofA LR HP AI (arm_ctxA F FB) RNG d s m c ASITE MC PLP)
      as (WFC & PRE & RO & SHB0 & SZV & SZP & RV & RP & VIM & PLP').
    pose proof MC as MCo. apply MemInvAc_iff in MCo. destruct MCo as (LA & LBL & errv & MO).
    pose proof MO as (V0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PlanMemoryAU.prog_rngA LR HP AI (arm_ctxA F FB) RNG d s m c ASITE MC PLP) as (RPR & RPS).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _).
    pose proof AOK as (_ & LOW & ROOM & SPAB & AB47 & _ & _ & SPTOP & _). unfold ARM_STACK_A in ROOM.
    change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in *.
    change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in *.
    assert (SP224 : ac_sp F = ac_s1 F + 224) by exact SPEQ.
    pose proof (v_belowA (arm_ctxA F FB) ASITE) as VLOW.
    change (V_A (arm_ctxA F FB)) with (V_A F) in VLOW.
    change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in VLOW.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PlanMemoryAU.prog_belowA LR HP AI (arm_ctxA F FB) RNG d s m c ASITE MC) as PLO.
    change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in PLO.
    destruct (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST0 ltac:(lia)) as [STLOW STHIGH].
    assert (RLOW8 : EF.rng RNG (ac_lo F) (ac_s1 F - ac_lo F)) by (eapply EF.rng_sub'; [exact FP1|lia]).
    eapply EF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m);
        first [ eassumption | right; unfold VSIZE, SAU_V_SIZE in *; lia | lia ]. }
    intros ms1 (u1 & z11 & z12 & z13 & z14 & z15 & m1 & -> & MU1 & WM1 & MI1 & V1 & RO1 & ST1 & SHBASE1 & SZV1 & SZP1).
    pose proof MO as (_ & REL & WF & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    assert (MC1 : MemInvAc LR HP AI (arm_ctxA F FB) RNG (sd_pc d (U8.u8_pc c)) s m1 (set_pc c (U8.u8_pc c))).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PlanMemoryAU.minv_callstepA LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell) (arm_ctxA F FB) RNG d s m m1 c (U8.u8_pc c) (ac_s1 F) 16 ASITE MC PLP);
        first [exact (proj1 (choice_pc28A d c E3 E5 WF))|exact MU1|exact WM1|exact MI1|exact ST1|exact V1|change (ac_lo (arm_ctxA F FB)) with (ac_lo F); lia|change (ac_sp (arm_ctxA F FB)) with (ac_sp F);lia|lia]. }

    pose proof MO as (_ & _ & _ & _ & _ & HH & _).
    assert (PR : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m1).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PlanMemoryAU.presF_callA LR HP AI (arm_ctxA F FB) RNG d s m m1 c (ac_s1 F) 16 ASITE MC);
        first [exact MU1|exact WM1| change (ac_lo (arm_ctxA F FB)) with (ac_lo F);lia|change (ac_sp (arm_ctxA F FB)) with (ac_sp F);lia|lia]. }
    apply POST.
    - exact MC1.
    - destruct REAL as (lo & mid & DF). exists lo, mid.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA; [exact LSV|exact DF|exact MU1|exact WM1|].
      cbn [disjoint_from]. unfold SAU_V_SIZE, VSIZE in VLOW. repeat split; first [exact I|lia].
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PlanMemoryAU.dfk_presA AI F FB RNG _ _ m m m1 AOK HH PR DFK).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken; [exact PR|]. intros a Ha. right;exact Ha.
    - exact MU1.
Qed.
