(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma gz_blocks_armA : forall (LB LA LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA (LB ++ LA) LBL FK = map to_ablock (LB ++ LA ++ LBL) ++ FK.
Proof.
  intros LB LA LBL FK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA. rewrite <- app_assoc.
  f_equal.
Qed.



Definition zlift_exitA (d d' : DS) : Prop :=
  d' = sd_alloc_n (sd_t (sd_blocks d (d_blocks d'))
                        (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d')))
                                               (DslZlibS.zt_errno (d_t d'))))
                  (d_alloc_n d').

 
Lemma sys_below_atopA {rc : runConstT} :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= ATOP
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP + 4 <= ATOP
  /\ 164 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP < 2 ^ 64
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP + (-164) = RERRNO_A.
Proof.
  pose proof (@ATOP_range rc) as AR.
  assert (H1 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <=? ATOP_MIN) = true)
    by (vm_compute; reflexivity).
  assert (H2 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP + 4 <=? ATOP_MIN) = true) by (vm_compute; reflexivity).
  assert (H3 : (164 <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) = true) by (vm_compute; reflexivity).
  assert (H4 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP <? 2 ^ 64) = true) by (vm_compute; reflexivity).
  assert (H5 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP + (-164) =? RERRNO_A) = true) by (vm_compute; reflexivity).
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.ltb_lt in H4. apply Z.eqb_eq in H5.
  repeat split; lia.
Qed.

 
Lemma errno_apart_sysA :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= RERRNO_A
  \/ RERRNO_A + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent.
Proof.
  assert (H : ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <=? RERRNO_A)
               || (RERRNO_A + 4 <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent))%bool = true)
    by (vm_compute; reflexivity).
  apply orb_true_iff in H. destruct H as [H|H]; [left| right]; apply Z.leb_le; exact H.
Qed.

 
Lemma errno_in_imgA : AddrAUS.img_lo <= RERRNO_A /\ RERRNO_A + 4 <= AddrAUS.img_hi.
Proof.
  assert (H1 : (AddrAUS.img_lo <=? RERRNO_A) = true) by (vm_compute; reflexivity).
  assert (H2 : (RERRNO_A + 4 <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity).
  apply Z.leb_le in H1. apply Z.leb_le in H2. split; assumption.
Qed.

Section GzArmCallA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  

  Variable rt_cellsS : mem -> Prop.
  Hypothesis H_RTC : forall m : mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> rt_cellsS m.

   
  Definition LR_BLKS_lawSA : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3), librep m d ps LA LBL ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lbl_relA (d_blocks d) LBL.

   
  #[local] Abbreviation GZPREA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
       (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_repSAU zt zobj) rauxv_okA
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre psegsAUS AddrAUS.d_fabsent)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent)
       (fun tp : word => bv_unsigned tp + (-164)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP
       rt_cellsS glob_shzSAU atraces_okA
       (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV)).

  

  Definition minv_gz_call_pre_stmtA : Prop :=
    forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (sp D TICKS : Z) (ra : word) (fc : bv 32),
      actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
      LR_BLKS_lawSA -> dinv d -> d_alloc_n d + TICKS < 2 ^ 31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      0 < D -> ac_sp F - ARM_STACK_A + D <= sp -> sp <= ac_s1 F -> sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzLocaleP.LOCALE_OK psegsAUS m
        (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) ->
      GZPREA D TICKS (ac_L F) RNG m s d (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB)) ra (Z_to_bv 64 sp)
        (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) fc (ac_lo F) (ac_ab F).

  Lemma minv_gz_call_preA : minv_gz_call_pre_stmtA.
  Proof.
    unfold minv_gz_call_pre_stmtA.
    intros F FB RNG d s m c LA LBL errv sp D TICKS ra fc AOK ASP FP MI LRB DI RMT RSV D0 DLO DHI SP16 RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & LR & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & MEMI & ST & AUX
                    & RTC & SHZ & SHW & VSZ & GSZ & VH & PENV & EV & SYSC & SB & GZB).
    subst errv.
    unfold arm_ctxA, push_fkA in *.
    cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L] in *.
    unfold SAU_DS_FRAME in *.
    destruct AOK as (A32 & ALO & AROOM & AAB & AB47 & AFR & INB & ATOPL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ATR).
    destruct FP as (FP1 & FP2 & FP3 & FP4 & _).
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    destruct (@sys_below_atopA rc) as (SYSB & ATPB & ATPR & ATPE).
    pose proof errno_apart_sysA as EAS. pose proof errno_in_imgA as EIMG.
    assert (SPR : 0 <= sp < 2 ^ 64) by lia.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia))
      as [STL _].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_call_preA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_dpreA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xpreA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.errno_pre.
    cbv beta.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit sp) by exact SPR.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP)
      by exact ATPR.
    rewrite ATPE.
    split.
    -  
      split; [rewrite gz_blocks_armA; exact HP|].
      split; [exact (LRB _ _ _ _ _ LR)|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split.
      { split; [exact SYSC|]. split; [exact STL|]. split; [lia|]. split; [exact MEMI|].
        split; [left; lia| lia]. }
      split.
      { split; [exact ERR|]. split; [left; lia| exact EAS]. }
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_repSAU; exact AEF|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_PAGE; lia|].
      split; [exact MEMI|].
      split; [exact (H_RTC m RTC)|].
      split; [exact GSZ|].
      split.
      { unfold stk_shz0 in *. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m
          (ac_sp F - ARM_STACK_A) ARM_STACK_A (sp - D) D); [lia| lia| lia| lia| lia| exact SHZ]. }
      split.
      { unfold stk_shw in *. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub psegsAUS m
          (ac_sp F - ARM_STACK_A) ARM_STACK_A (sp - D) D); [lia| lia| lia| lia| lia| exact SHW]. }
      split.
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_fp0A. exact (conj FP1 (conj FP2 (conj FP3 FP4))). }
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact FP3| lia| lia].
    -  
      split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [exact RMT|].
      split; [exact WC|].
      split; [exact IDS|].
      split; [lia|].
      split; [exact ATR| exact RSV].
  Qed.
End GzArmCallA.
