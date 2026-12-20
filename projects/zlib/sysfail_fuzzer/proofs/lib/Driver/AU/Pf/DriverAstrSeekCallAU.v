(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require PositionCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrGzipAU DriverAstrSerializationFrameAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferHeapPostAU BufferMachineAU GzErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS.

From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SeekEffectsAU SeekRepresentationAU GzipRestoreAU GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RewindSpecAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SeekNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A50_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A50_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Clear.
  Context {rc:runConstT}.
  Lemma call resv F FB RNG (d:DS) (s:PStateA) (m:mem) c sv i e g p off wh (FR:bvmap 5 word) (fc:bv 32)
     (x1 x3 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> ShadowGzipHandle.source d c i e g p ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> bv_unsigned x1 mod 2=0 -> frm0 fc ->
    1<=d_steps d<=65536 -> GzBoundS.gz_runU (d_steps d-1) g -> -2^63<=off<2^63 -> 0<=wh<4 ->
    (off<=2^20 \/ (off=GzSeekM.GZ_OFF_MAX /\ wh=SysState.SEEK_CUR /\ 0<GzqS.gztell_m g)) ->
    GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU m (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>GzSeekM.gzseek_m hk g off wh) d) s
      (fun r s' R' ms' => let '((v,g'),d'):=r in let d4:=GzSlotUpdatesA.store d' i g' in
        exists m' (FR':bvmap 5 word) (fc':bv 32) (u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31:word),
        ms'=MS (mkR x1 (wz (ac_s1 F)) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) u5 u6 u7 x8 x9 (wz v) u11 u12 u13 u14 u15 u16 u17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 u28 u29 u30 u31) FR' (ret_pc x1) fc' None m' (seg_rom psegsAUS)
        /\ frm0 fc' /\ (-2^63<=v<2^63) /\ d_h d'=d_h d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG R'
        /\ fpA F R' /\ MemInvAc librep hp AI (arm_ctxA F FB) R' d4 s' m' c
        /\ (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m'
        /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ dinv d4 /\ dinv d' /\ mfSA 0 d d' /\ mfSA 0 d d4
        /\ h_p (nthN i (d_h d4) h_empty)=Some (ZO_gz g'))
      (MS (mkR x1 (wz (ac_s1 F)) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) x5 x6 x7 x8 x9 (wz p) (wz off) (wz wh) x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzseek) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK ESP BK LEN FP MC DF DK DI SRC RSV R2 FC STEPS RB OFF WH OC LOC.
    pose proof SRC as (PV & SL & HN & HK & HG & HE & PW). rewrite <-HE in HK,HG.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    pose proof MO as strong.
    apply (proj1 (DriverAstrSerializationFrameAU.opened OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI _ _ _ _ _ _ _ _ _)) in MO as [old buffer].
    rename old into MO.
    assert (EER:er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto). subst er.
    pose proof MO as (_ & _ & WF & _ & _ & HH & LR & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL (ac_fk (arm_ctxA F FB))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HH)) as NDP.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA m d (pws c) LA LBL i g LR SL
      (proj2 (di_ids _ DI)) NDP HG) as (HI & IH).
    rewrite PW in HI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA _ _ _ _ _ LR) as (PB & LB).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA _ _ _ _ _ LR) as ZT.
    pose proof OK as (SP32 & LO & ROOM & SPT & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. unfold ATOP_MIN in AL.
    pose proof (vw_alloc_n _ WF) as AN. set (depth:=(SeekNativeAU.GZSEEK64_STACK_SAU (80+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK))).
    assert (RM:0<depth /\ ac_sp F-ARM_STACK_A+depth<=ac_s1 F) by
      (change depth with 8352;unfold SAU_DS_FRAME,ARM_STACK_A in *;lia).
    assert (SP16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in ESP; Z.div_mod_to_equations;lia).
    pose proof (GzipRestoreAU.entry resv F FB RNG d s m c LA LBL _ (ac_s1 F) depth 0 x1 fc OK ESP FP MO
      (fun mm dd ps la lb H => proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA
        GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA mm dd ps la lb H)) DI ltac:(lia) RSV
      (proj1 RM) (proj2 RM) ltac:(lia) SP16 R2 FC (GzCallAU.gz_locale_pin_okA _ _ m _ LOC)) as PRE.
    assert (RD:gz_mode g=GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g) by (intros M;exact (proj1 (proj1 (proj2 HI) M))).
    assert (PTR:bv_unsigned (wz p)=p) by (apply Mem.wa_unsigned;lia).
    pose proof (PositionCombined.lower resv (ac_L F) RNG x1 _ x3 _ x5 x6 x7 x8 x9 (wz p) (wz off) (wz wh) x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc m s d (ac_lb F++LA) LBL (ac_fk (arm_ctxA F FB)) p g off wh
      (ac_lo F) (ac_ab F) (S_A50_proof.bv_signed_lit50 off OFF) (S_A50_proof.bv_signed_lit50 wh ltac:(lia))
         ltac:(unfold gz_s32;lia) LOC (conj PTR (conj (proj1 PV) (conj (proj1 HI) (conj IH (conj RD (conj (proj2 (proj2 HI)) PRE)))))) (GzBoundS_proof.gz_runU_bnd (d_steps d-1) g ltac:(unfold GzBoundS.GZ_STEPS_MAX;lia) RB)) as CAL.
    pose proof (proj1 HI) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & p1 & p2 & z1 & z2 & SELF & _ & _ & _ & _ & _ & (HV & _) & _).
    assert (ER0:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in ZT;tauto).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact (SeekEffectsAU.facts _ _ _ _ i g off wh _ _ DI HG PB (proj2 AN) ER0 CAL)|].
    intros [[v g'] d'] s' R' ms' (POST & GV & VR & ZE & TK & ER' & SO & RF). cbn [fst snd] in *.
    destruct POST as (u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & FR' & fc' & m' & LBL' & -> &
      POST & REP & IHP & KEEP & RRD & WWR).
    pose proof (f_equal d_h ZE) as DH. cbn [d_h sd_alloc_n sd_t sd_blocks] in DH.
    pose proof (f_equal d_steps ZE) as DS'. cbn [d_steps sd_alloc_n sd_t sd_blocks] in DS'.
    pose proof (SeekRepresentationAU.handle _ _ _ _ _ _ off wh _ GV HI REP RRD WWR) as HI'.
    assert (BND:GzBoundS.gz_runU (d_steps d') g').
    { rewrite DS'. destruct (SU_A50_proof.seek_grow50 g off wh g' (d_steps d-1) ltac:(lia) RB HV
        (fun MW=>proj1 (proj2 (proj2 HI) MW)) OFF OC GV) as [LOW SUM].
      replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;[lia|exact RB|exact LOW|exact SUM]. }
    assert (WIO:exists bs,rw_cells psegsAUS m' AddrAUS.d_sc_io [CB 0 bs]).
    { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at; split;[lia|]. split;[cbn;lia|intros j Hj;cbn in Hj;lia]. }
    destruct (DriverAstrGzipAU.restore F FB RNG R' d d' s s' m m' c LA LBL LBL' i g _ p depth fc' (GzStateBlkA.gzfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) p g) 0 0 sv
      OK ESP BK FP LEN DF DK strong DI SL HK HG PW SELF IH RF ZE ltac:(rewrite TK;exact AN) SO ER'
      (SU_A50_proof.seek_mode50 g off wh _ GV) BND HI' KEEP ltac:(intros;now left) ltac:(lia) WIO (proj1 RM) (proj2 RM) POST)
      as (FP' & MC' & DF' & DK' & PR & DI' & DI3).
    exists m',FR',fc',u5,u6,u7,u11,u12,u13,u14,u15,u16,u17,u28,u29,u30,u31.
    split;[reflexivity|]. split;[exact (proj1 (proj2 POST))|]. split;[exact VR|]. split;[exact DH|]. split;[exact (proj1 (proj1 POST))|].
    split;[exact FP'|]. split;[exact MC'|]. split;[exact DF'|]. split;[exact DK'|]. split;[exact PR|]. split;[exact DI'|]. split;[exact DI3|]. split.
    - assert (copy : sd_h d' (d_h d') = d') by (destruct d';reflexivity).
      rewrite <-copy. apply (GzipRestoreAU.model_frame _ _ _ _ ZE);[lia|pose proof (vw_cur _ WF);lia|lia].
    - split.
      + apply (GzipRestoreAU.model_frame _ _ _ _ ZE);[lia|pose proof (vw_cur _ WF);lia|lia].
      + unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h. cbn [d_h sd_h]. rewrite nthN_nth,set_nthN_set_nth,nth_set_nth_same;
        [reflexivity|rewrite DH,(vw_h_len _ WF);lia].
  Qed.
End Clear.
