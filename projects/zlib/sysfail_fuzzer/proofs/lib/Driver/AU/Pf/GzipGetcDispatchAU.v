(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCAU LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLocaleAU GzArmCallSAU GzipRestoreAU.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipGetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzipGetcMacroAU
  GzipGetcMacroPostAU GzipGetcRepresentationAU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Module Site := GzipGetcSiteAU.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).

Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcPublicBufferedAU GzipGetcRouteAU GzipGetcNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcMacroSiteAU GzipGetcPublicSiteAU GzipGetcMacroStepsAU CharNativeRepresentationAU GzipGetcOperationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
Module Pub := GzipGetcPublicSiteAU.
Module Route := GzipGetcRouteAU.
Module DO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverOperationsA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Definition slow_case g := gz_mode g=GZ_READ /\ (gz_again g<>0 \/ (gz_have g=0 /\ GzReadM.gz_serious g=false)).
Section Dispatch.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition slow_with (scope:SysState.sysS->list (DslState.handle zobj)->Prop) (cases:gzst->Prop) := forall F FB R (d:DS) s m (c:vmc) sv idx e g p bit
   (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> 0<=bit<2 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> scope (zt_sys (d_t d)) (d_h d) ->
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  (bit=0 -> gz_have g=0) -> cases g ->
  impl R (Site.read resv (Z.to_N bit) g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p bit)
    (MS (arm_regsSAU F FB (wz bit) (wz (Pub.return_address bit)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
     (wz p) s7 s8 (Pub.saved9 F bit s9) (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_gzgetc) fc None m (seg_rom image)).
Definition slow_on (files:SysState.sysS->Prop) := slow_with (fun sys _=>files sys).
Definition slow := slow_on Site.capped slow_case.
Theorem call_with scope (read_slow:slow_with scope slow_case) : Site.call_with resv scope.
Proof.
  intros F FB R d s m c sv idx e g p bit ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ok stack block len fp mem frame fake inv cursor room frm choice src steps run cap reserved kit.
  pose proof src as (pv & slot & n & kind & payload & selected & ptr).
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof (GzWriteIdlePfAU.gzwi_cellsA gd gi _ _ _ _ (proj1 (proj1 hand))) as (_ & _ & gzblk & ranges & modes).
  pose proof (proj1 ranges) as have_ok. unfold gz_u32 in have_ok.
  pose proof (GzBoundS_proof.gz_runU_mono (d_steps d-1) (d_steps d) g ltac:(lia) run) as bound.
  assert (public:forall y1 y2, (bit=0 -> gz_have g=0) ->
    impl R (Site.read resv (Z.to_N bit) g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p bit)
      (MS (arm_regsSAU F FB (wz bit) (wz (Pub.return_address bit)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) y1 y2 a3 a4 a5 a6 a7
        (wz p) s7 s8 (Pub.saved9 F bit s9) (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_gzgetc) fc None m (seg_rom image))).
  { intros y1 y2 empty. destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong].
    2: { eapply Pub.pure;try eassumption;left;left;exact wrong. }
    destruct (Z.eq_dec (gz_again g) 0) as [again|retry].
    2: { eapply (read_slow F FB R d s m c sv idx e g p bit t0 t1 t2 y1 y2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);try eassumption;split;[exact read|left;exact retry]. }
    destruct (Z.eq_dec (gz_have g) 0) as [none|some].
    2: { eapply Pub.pure;try eassumption;right;split;[exact read|split;[exact again|lia]]. }
    destruct (GzReadM.gz_serious g) eqn:error.
    - eapply Pub.pure;try eassumption;left;right;auto.
    - eapply (read_slow F FB R d s m c sv idx e g p bit t0 t1 t2 y1 y2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);try eassumption;split;[exact read|right;auto]. }
  destruct (Z.eq_dec bit 0) as [zero|one].
  - subst bit. cbn [Z.eqb Z.to_N] in *. destruct (Z.eq_dec (gz_have g) 0) as [empty|pending].
    2: { assert (read:gz_mode g=GZ_READ) by (destruct modes as [read|write];[exact read|exfalso;apply pending;apply (proj1 (proj2 (proj2 (proj1 hand)) write))]).
         eapply GzipGetcMacroSiteAU.pending;try solve [eassumption|lia]. }
    eapply ITreeAU2.implF_evtF;[|intros current result;exact result]. unfold arm_regsSAU.
    pose proof opened as (_ & _ & _ & _ & _ & heap & _). rewrite <-GzArmCallSAU.gz_blocks_armA in heap.
    pose proof (CharNativeRepresentationAU.footprint _ _ _ _ _ _ _ _ _ _ hand heap) as gzfp.
    pose proof (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & z1 & z2 & self & cells & _).
    unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells. rdk_split_groups cells [1;32]%nat. rewrite empty in *.
    eapply GzipGetcMacroStepsAU.select with (have:=0);try solve [eassumption|lia|intros;lia]. intros _.
    apply Route.empty_call,ExecF.evtF_done. apply public;reflexivity.
  - assert (bit=1) by lia. subst bit. cbn [Z.eqb Z.to_N] in *. eapply ITreeAU2.implF_evtF;[|intros current result;exact result].
    unfold arm_regsSAU. apply Route.public_call,ExecF.evtF_done. apply public;lia.
Qed.
Theorem call_at files (read_slow:slow_on files slow_case) : Site.call_at resv files.
Proof. exact (call_with (fun sys _=>files sys) read_slow). Qed.
Theorem call (read_slow:slow) : Site.call resv.
Proof. exact (call_at Site.capped read_slow). Qed.
Theorem getc (read_slow:slow) : DO.operation resv 41%N.
Proof. apply GzipGetcOperationAU.getc,call,read_slow. Qed.
End Dispatch.
