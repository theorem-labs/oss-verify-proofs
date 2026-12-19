(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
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

Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LblNoDupA LibRepAP GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA GzStateA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferHeapPostA BufferMachineA GzErrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS.

From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RewindEffectsA RewindMachineA RewindRepresentationA GzipRestoreA GzArmCallSA GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RewindSpecA ZliftSRefileA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RewindNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DirectEffectsA DirectRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDirectRun GzArmRdF2 GzReadRun GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDirectFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDirectSA GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
Definition look_depth := ARM_STACK_A - SA_DS_FRAME - 32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
Definition runtime := GzipRuntimePinA.pin DASImg.psegsAS AciLocaleSA.LOCP_SA.

Section Direct.
  Context {rc:runConstT}.
  Lemma call_at resv F FB RNG (d:DS) (s:PStateA) (m:mem) c sv i e g p (FR:bvmap 5 word) (fc:bv 32)
     (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    GzipDirect.Spec.contract (GzipDirect.Asan.selected resv look_depth runtime p g d s) ->
OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.pointer m ->
    SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
    1 <= d_steps d -> GzBoundS.gz_runU (d_steps d - 1) g -> d_alloc_n d + 4 < 2^31 ->
    actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> ShadowGzipHandle.source d c i e g p ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> bv_unsigned x1 mod 2=0 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LocPin0SA.gz_locale_pin0A psegsAS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AciLocaleSA.LOCP_SA m (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>GzqM.gzdirect_hm hk g) d) s
      (fun r s' R' ms' => let '((v,g'),d'):=r in let d4:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzSlotUpdatesA.store d' i g' in
        exists m' (FR':bvmap 5 word) (fc':bv 32) (u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31:word),
        ms'=MS (mkR x1 (wz (ac_s1 F)) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) u5 u6 u7 x8 x9 (wz v) u11 u12 u13 u14 u15 u16 u17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 u28 u29 u30 u31) FR' (ret_pc x1) fc' None m' (seg_rom psegsAS)
        /\ frm0 fc' /\ (-2^31 <= v < 2^31) /\ d_h d'=d_h d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG R'
        /\ fpA F R' /\ MemInvAc librep hp AI (arm_ctxA F FB) R' d4 s' m' c
        /\ (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m'
        /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' /\ dinv d4 /\ mfSA 4 d d4
        /\ h_p (nthN i (d_h d4) h_empty)=Some (ZO_gz g'))
      (MS (mkR x1 (wz (ac_s1 F)) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_gzdirect) fc None m (seg_rom psegsAS)).
  Proof.
    intros Service live FILE ABS ST RUNB AC OK ESP BK LEN FP MC DF DK DI SRC RSV R2 FC locale_zero.
    pose proof (proj1 locale_zero) as LOC.
    pose proof SRC as (PV & SL & HN & HK & HG & HE & PW). rewrite <-HE in HK,HG.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    assert (EER:er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto). subst er.
    pose proof MO as (_ & _ & WF & _ & _ & HH & LR & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL (ac_fk (arm_ctxA F FB))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HH)) as NDP.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA m d (pws c) LA LBL i g LR SL
      (proj2 (di_ids _ DI)) NDP HG) as (HI & IH).
    rewrite PW in HI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA _ _ _ _ _ LR) as (PB & LB).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA _ _ _ _ _ LR) as ZT.
    pose proof OK as (SP32 & LO & ROOM & SPT & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. unfold ATOP_MIN in AL.
    pose proof (vw_alloc_n _ WF) as AN. set (depth:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDirectSA.GZDIRECT_STACK_SA look_depth).
    assert (RM:0<depth /\ ac_sp F-ARM_STACK_A+depth<=ac_s1 F) by
      (unfold depth,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDirectSA.GZDIRECT_STACK_SA,look_depth;unfold SA_DS_FRAME,ARM_STACK_A in *;lia).
    assert (SP16:ac_s1 F mod 16=0) by (unfold SA_DS_FRAME in ESP; Z.div_mod_to_equations;lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipRestoreA.entry resv F FB RNG d s m c LA LBL _ (ac_s1 F) depth 4 x1 fc OK ESP FP MO
      (fun mm dd ps la lb H => proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA mm dd ps la lb H)) DI ltac:(lia) RSV
      (proj1 RM) (proj2 RM) ltac:(lia) SP16 R2 FC (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_locale_pin_okA _ _ m _ LOC)) as PRE.
    assert (RD:gz_mode g=GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g) by (intros M;exact (proj1 (proj1 (proj2 HI) M))).
    assert (PTR:bv_unsigned (wz p)=p) by (apply Mem.wa_unsigned;lia).
    assert (steps : 1 <= d_steps d <= 65536).
    { pose proof (vw_steps _ WF). pose proof (vw_budget _ WF). pose proof (vw_step_max _ WF). lia. }
    assert (small : GzBoundS.gz_bndU g).
    { apply (GzipDirectFacts.gz_bndU_of_runU55 (d_steps d - 1) g); [lia|exact RUNB]. }
    assert (msg : GzReadRun.gz_msgok g) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.DirectRepresentationA.message; exact (proj1 HI)).
    assert (SW : SysState.sys_wf (zt_sys (d_t d))).
    { eapply SysCellsP.sys_cells_wf. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO.
      match type of MO with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells ?m ?sy] =>
        let sc := fresh in assert (sc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m sy) by tauto; exact sc end. }
    assert (errno : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in ZT; tauto).
    assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipRuntimePinA.make_pin _ _ m _ locale_zero
      (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_s0kit.pfx_of_penv RNG m (proj1 env) (proj2 env)))) as pinned.
    pose proof (GzipDirect.Asan.lower resv look_depth runtime p g d s Service) as GZD.
    specialize (GZD (ac_L F) RNG x1 (wz (ac_s1 F)) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc m (ac_lb F++LA) LBL (ac_fk (arm_ctxA F FB))
      pinned (ac_lo F) (ac_ab F) PTR (proj1 PV) (proj1 HI) IH).
    specialize (GZD RD).
    assert (f2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzReadSAW2.rd_f2sA g d) by (split; [exact (GzArmRdF2.rd_f2_of_guard _ _ FILE ABS)|exact (conj SW errno)]).
    assert (extra : gz_mode g = GZ_READ ->
      GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\
      (gz_how g = COPY -> gz_avail_in g = 0) /\ GzBoundS.gz_lowU g /\
      GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzReadSAW2.rd_f2sA g d /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_locale_pinA psegsAS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AciLocaleSA.LOCP_SA m (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP)).
    { intros mr. destruct (proj1 (proj2 HI) mr) as (_ & W & U & B & C).
      destruct small as [low sum]. refine (conj W (conj U (conj msg (conj B (conj C (conj low (conj _ (conj f2 LOC)))))))). unfold GzBoundS.GZ_STEP. lia. }
    assert (rt : GzCallInstSA.gzc_rt_cellsA m).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.runtime;[exact live|exact HH|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO; tauto. }
    pose proof (GZD extra ltac:(destruct PRE as [(a & b & cc & dd & ee & ff & gg & hh & ii & jj & rr & rest) xp];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_call_preA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_dpreA; repeat first [eassumption|split])) as CAL.
    pose proof (proj1 HI) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & p1 & p2 & z1 & z2 & SELF & _).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.DirectEffectsA.facts resv RNG d s i g _ _ DI HG PB AC SW); [intro mr; destruct (proj1 (proj2 HI) mr) as (R & W & _); exact (conj R W)|exact msg|exact errno|exact CAL]. }
    intros [[v g'] d'] s' R' ms' (POST & EQ & GV & ZE & TK & ER' & SO & RF). cbn [fst snd] in *.
    assert (VR : -2^31 <= v < 2^31) by (rewrite EQ; pose proof (GzipDirectFacts.gzdirect_m_range55 g'); lia).
    destruct POST as (u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & FR' & fc' & m' & LBL' & -> &
      POST & REP & IHP & RRD & KEEP & MAPS & BYTES & REX).
    pose proof (f_equal d_h ZE) as DH. cbn [d_h sd_alloc_n sd_t sd_blocks] in DH.
    pose proof (f_equal d_steps ZE) as DS'. cbn [d_steps sd_alloc_n sd_t sd_blocks] in DS'.
    assert (HI' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStateA.gz_handle_invA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_whinvA psegsAS) m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d') LBL') p g').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.DirectRepresentationA.handle _ _ _ _ _ _ _ GV HI REP RRD); [intro mr; destruct (REX mr) as (W & U & msg' & B & C & _); exact (conj W (conj U (conj B C)))|exact MAPS|intro nolook; exact (proj1 (BYTES nolook))]. }
    assert (BND : GzBoundS.gz_runU (d_steps d') g') by (rewrite DS'; exact (GzipDirectRun.bound _ _ _ steps RUNB GV RRD)).
    assert (WIO:exists bs,rw_cells psegsAS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io [CB 0 bs]).
    { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at; split;[lia|]. split;[cbn;lia|intros j Hj;cbn in Hj;lia]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipRestoreA.restore F FB RNG R' d d' s s' m m' c LA LBL LBL' i g _ p depth fc' (GzStateBlkA.gzfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) p g) 4 0 sv
      OK ESP BK FP LEN DF DK MO DI SL HK HG PW SELF IH RF ZE ltac:(lia) SO ER'
      (GzipDirectRun.mode _ _ GV) BND HI' KEEP ltac:(intros;now left) ltac:(lia) WIO (proj1 RM) (proj2 RM) ltac:(destruct POST as [(a & b & cc & dd & ee & ff & gg & hh & ii & jj & kk & rtpost & rest) xp];
        destruct rtpost as (base & _); unfold GzHeapWriteA.call_post,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_call_postA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_dpostA;
        repeat first [eassumption|split]))
      as (FP' & MC' & DF' & DK' & PR & DI' & _).
    exists m',FR',fc',u5,u6,u7,u11,u12,u13,u14,u15,u16,u17,u28,u29,u30,u31.
    split;[reflexivity|]. split;[exact (proj1 (proj2 POST))|]. split;[exact VR|]. split;[exact DH|]. split;[exact (proj1 (proj1 POST))|].
    split;[exact FP'|]. split;[exact MC'|]. split;[exact DF'|]. split;[exact DK'|]. split;[exact PR|]. split;[exact DI'|]. split.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipRestoreA.model_frame _ _ _ _ ZE);[lia|pose proof (vw_cur _ WF);lia|lia].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzSlotUpdatesA.store,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.gz_refile_h. cbn [d_h sd_h]. rewrite nthN_nth,set_nthN_set_nth,nth_set_nth_same;
        [reflexivity|rewrite DH,(vw_h_len _ WF);lia].
  Qed.

End Direct.
