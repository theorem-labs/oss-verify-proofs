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

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation rt := RtCellsA.rt_cellsA.
Local Notation footprint := ExecF.footprint.
Local Notation ivl := Frame.ivl.
Module G := GzCallInstSAU.
Section Leaf.
  Context {rc : runConstT}.
  Definition call_pre := @GzCallAU.gz_dpreA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi
    (AMalloc_iface.AHEAP AI) (@SchedRepSAU.sched_repSAU zt zobj) rauxv_okA G.gzc_sys_preA
    G.gzc_errno_preA G.gzc_errno_addrA rt glob_shzSAU.
  Definition call_post := @GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI)
    (@G.gzc_apresA rc AI) (@SchedRepSAU.sched_repSAU zt zobj) SchedRepSAU.sched_fpSAU rauxv_okA
    G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA rt glob_shzSAU.
  Lemma make_pre (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (sp D : Z) :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG ->
    A_minvA.MemInvAo LR HP AI (arm_ctxA F FB) RNG d s m c LA LBL errv -> dinv d ->
    0 < D -> ac_sp F - ARM_STACK_A + D <= sp -> sp <= ac_s1 F ->
    call_pre D (ac_L F) RNG m s d (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB))
      (Z_to_bv 64 sp) (Z_to_bv 64 ABase.ATP) (ac_lo F) (ac_ab F).
  Proof.
    intros AOK ASP FP MI DI D0 DLO DHI.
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
    unfold call_pre, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_dpreA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xpreA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.errno_pre.
    cbv beta.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit sp) by exact SPR.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP)
      by exact ATPR.
    rewrite ATPE.
    
      split; [rewrite gz_blocks_armA; exact HP|].
      split; [destruct LR as (ha & _ & _ & LB & _); exact LB|].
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
      split; [exact RTC|].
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
  Qed.

  Lemma runtime_write : GzCallAU.GZA_RT_WR psegsAUS (AMalloc_iface.AHEAP AI) rt.
  Proof.
    unfold GzCallAU.GZA_RT_WR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (G.gzc_wr_magree AI L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (G.gzc_wr_outside AI L RNG s LBs m lo sp W HH LA WR) as OUT.
    assert (AO : MemRel.agree_out (G.gzc_fr W) m m').
    { intros x NI. apply MU. apply G.gzc_fr_outside. exact NI. }
    unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha; left;
                  match type of Ha with _ <= _ < ?Bd =>
                    let HB := fresh "HB" in assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply G.gzc_outside_fr; apply OUT; left;
              match type of Hx with _ <= _ < ?Bd =>
                let HB := fresh "HB" in assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate); lia end
            | vm_compute; discriminate | vm_compute; discriminate ]).
  Qed.

  Lemma write_post (D : Z) (L : ABase.alayout) RNG (m m' : mem) (st : PStateA) (d : DS)
      (LB LBL : list ablk3) (FK : list ABase.ablock) (sp : word) (fc : bv 32)
      (lo B : Z) (X : Z -> Prop) (W : list ivl) :
    call_pre D L RNG m st d LB LBL FK sp (Z_to_bv 64 ABase.ATP) lo B ->
    B <= 2^47 -> frm0 fc -> GzCallAU.gz_ids_okA (d_blocks d) (d_alloc_n d) ->
    Frame.munch W m m' -> Frame.wmono psegsAUS m m' ->
    GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp) W ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W ->
    mem_inv psegsAUS m' -> Frame.stk psegsAUS m' lo (bv_unsigned sp) ->
    call_post D sp (Z_to_bv 64 ABase.ATP) L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
      X5 X4 X11 MU WM WOK WX MI' ST'.
    set (tp := Z_to_bv 64 ABase.ATP) in *. assert (X1 : tp = Z_to_bv 64 ABase.ATP) by reflexivity.
    destruct (G.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC & _ & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    destruct (G.gzc_stksh_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W D P13 P14 P1 P9 S47 LD MU WM WOK) as (K1 & K2).
    unfold call_post, GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [exact (G.gzc_rauxv_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W B P4 P1 P9 S47 P5 MU WM WOK)|].
    split; [exact (G.gzc_aheap_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W P1 P9 S47 MU WM WOK)|].
    split; [exact P2|].
    split.
    { apply (G.gzc_apres_wr_lawA AI _ lo (bv_unsigned sp) _ W m m' LA);
        [intros b Hb; exact (proj2 (proj2 (G.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 Hb))) | exact MU | exact WM |].
      eapply Forall_impl; [| exact WX].
      intros iv [H|H]; [left; exact H | right; intros a Ha; left; exact (H a Ha)]. }
    split; [exact (G.gzc_sys_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W _ SC P1 P9 S47 MU WM WOK)|].
    split; [exact (G.gzc_errno_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W tp _ (G.gzc_errno_cell_lawA _ _ _ _ _ P7) P1 P9 S47 X1 MU WM WOK)|].
    split; [exact (G.gzc_sched_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W d P8 P1 P9 S47 MU WM WOK)|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact (runtime_write L RNG _ _ m m' lo (bv_unsigned sp) W P11 P1 P9 S47 MU WM WOK)|].
    split; [exact (G.gzc_glob_wrA AI L RNG _ _ m m' lo (bv_unsigned sp) W P12 P1 P9 S47 MU WM WOK)|].
    split; [exact K1 | exact K2].
  Qed.
End Leaf.
