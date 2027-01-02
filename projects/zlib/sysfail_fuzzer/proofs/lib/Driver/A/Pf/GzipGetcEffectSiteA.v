(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCA LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLocaleA GzArmCallSA GzipRestoreA.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipGetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcCallerA GzipGetcIdleA GzipGetcMacroA
  GzipGetcMacroPostA GzipGetcRepresentationA GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Module Site := GzipGetcSiteA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi rh).

Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcPublicBufferedA GzipGetcRouteA GzipGetcNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcPublicSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRetryEmptyA GzipGetcRetryPendingA GzipGetcNoRetryA GzipGetcReplayA GzipGetcFiledA GzipGetcInvokeA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0kit DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState GzRdSFuel.
Local Notation depth := DriverCloseDepthA.depth.
Local Notation saved9 := GzipGetcPublicSiteA.saved9.
Local Notation return_address := GzipGetcPublicSiteA.return_address.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word) (idx:N) (e:DslState.handle zobj) (g:gzst) (p bit:Z)
  (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation ret := (wz (return_address bit)).
Local Notation X lib := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation regs r x0 v0 v1 v2 x1 x2 x3 x4 x5 x6 x7 v3 v4 v5 v6 :=
  (arm_regsSA F FB (wz 2) r (wz (ac_gp F)) (wz RATP_A) v0 v1 v2 x0 x1 x2 x3 x4 x5 x6 x7
    (wz p) s7 s8 (saved9 F bit s9) s10 (wz ShadowA.SHB) v3 v4 v5 v6).
Local Notation after := (Site.after F FB R d m sv idx (DslState.h_n e) p bit).
Hypotheses (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SA_DS_FRAME) (block:B.ablk FB (FB+1024))
  (len:length sv=13%nat) (fp:fpA F R) (mem:MemInvAc lr hp AI (arm_ctxA F FB) R d s m c)
  (frame:exists lo mid,dframeA F FB lo mid sv m) (fake:dfkA FB m) (inv:dinv d) (cursor:d_pc d<=d_fe d)
  (room:d_alloc_n d+ARM_TICKS_MAX<2^31) (frm:frm0 fc) (src:ShadowGzipHandle.source d c idx e g p) (choice:0<=bit<2).
Definition returned la lib (r:((Z*gzst)*DS)) sx Rx ms :=
  let '((val,g'),dx):=r in
  exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mm lib',
    ms=MS (regs ret (wz val) i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6) fr' (ret_pc ret) fc' None mm (seg_rom image) /\
    GzipGetcIdleA.native_post depth (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      (X lib) (ac_lo F) m sx dx mm lib' fc' (ac_ab F) Rx /\ handle mm dx lib' p g' /\ gz_mode g'=GZ_READ /\
      -1<=val<256 /\ GzCallA.gz_lkeepA d dx lib lib'.
Lemma join la lib ms :
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  impl R (Site.read resv 1 g d) s (returned la lib) ms ->
  impl R (Site.read resv 1 g d) s after ms.
Proof.
  intros opened hand mode steps run native.
  pose proof src as (pv & slot & n & kind & payload & selected & ptr). rewrite <-selected in payload.
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Law.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Law.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as zt.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in zt;tauto).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  assert (bounded:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact run].
    pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm).
    unfold GzBoundS.GZ_STEPS_MAX;lia. }
  apply D_DISPATCH_proofSA.implMDA_evtF_postSA. eapply IK.implMDA_mono.
  - eapply (GzipGetcReplayA.lift resv R m d lib p g idx s ms (returned la lib));try eassumption. unfold ARM_TICKS_MAX in room;lia.
  - intros [[val g'] dx] sx Rx mx (at_return & filed & exit & so & ticks & low & grow & err).
    destruct at_return as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr' & fc' & mm & lib' &
      -> & post & after_hand & reading & range & kept).
    eapply GzipGetcFiledA.returned with (la:=la) (lib:=lib) (D:=depth);try solve [eassumption|congruence|lia|unfold depth,ARM_STACK_A,SA_DS_FRAME;lia].
Qed.
Lemma prepare la lib :
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> H.aresv_ok (ac_L F) resv ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetcCallerA.pre resv depth GzReadPW2.GZREAD_TICKS_W (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    ret (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  O.sm_free (ac_L F) (GzCallA.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))) 0 /\
  GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA m (wz RATP_A).
Proof.
  intros opened reserved kit.
  assert (even:bv_unsigned ret mod 2=0) by (unfold return_address;destruct (bit=?0);reflexivity).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc depth GzReadPW2.GZREAD_TICKS_W ok stack fp opened inv
     ltac:(unfold depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(unfold ARM_TICKS_MAX,GzReadPW2.GZREAD_TICKS_W in *;lia) frm even reserved kit) as (pre & free).
  assert (pinned:GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA m (wz RATP_A)).
  { destruct kit as (old & runtime & keeps). assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA R m) by (unfold M.MemInvAo in opened;tauto).
    apply GzipRuntimePinA.make_pin.
    - exact (GzipLocaleA.pin0_after _ _ _ _ keeps (proj1 runtime)).
    - exact (proj1 (SA_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
     }
  exact (conj pre (conj free pinned)).
Qed.
Lemma environment la lib :
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) -> GzBoundS.gz_bndU g /\ GzReadSAW2.rd_f2sA g d.
Proof.
  intros opened steps run cap absent.
  assert (bounded:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact run].
    pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm).
    unfold GzBoundS.GZ_STEPS_MAX;lia. }
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Law.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as zt.
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in zt;tauto).
  assert (dpre:GzReadSAW2.rd_f2sA g d).
  { split;[|split;[exact (SysCellsP.sys_cells_wf _ _ _ _ sc)|exact errno]].
    intros desc. unfold SysState.sysm_file_size in cap. rewrite (proj1 absent (gz_fd g) desc) in cap;exact cap. }
  exact (conj bounded dpre).
Qed.
Theorem refill_from eligible child_depth :
  GzipGetcInvokeA.service resv child_depth eligible -> 0<child_depth<=depth-112 ->
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  (SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
  gz_mode g=GZ_READ -> gz_again g=0 -> gz_have g=0 -> GzReadM.gz_serious g=false -> eligible g ->
  impl R (Site.read resv (Z.to_N bit) g d) s after
    (MS (regs ret (wz p) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros read fits reserved kit steps run [cap absent] mode again empty normal fresh.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  assert (equivalent:Site.read resv (Z.to_N bit) g=Site.read resv 1 g).
  { unfold Site.read. f_equal. apply (GzipGetc.Results.select_empty g (Z.to_N bit)
      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)). intro zero. exact empty. }
  rewrite equivalent. eapply (join la lib);try eassumption.
  destruct (prepare la lib opened reserved kit) as (pre & free & pinned).
  destruct (environment la lib opened steps run cap absent) as [bounded dpre].
  pose proof src as (pos & _). unfold Site.read,arm_regsSA. cbn [N.eqb].
  eapply (GzipGetcNoRetryA.public_from resv eligible depth child_depth GzReadPW2.GZREAD_TICKS_W);try solve [eassumption|lia|unfold depth;lia|apply wa_unsigned;lia|reflexivity].
  intros val g' dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mm lib' post updated reading range kept _.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr',fc',mm,lib'. repeat first [exact post|exact updated|exact reading|exact kept|exact range|reflexivity|split].
Qed.
Theorem refill child_depth :
  GzipGetcInvokeA.specification resv child_depth -> 0<child_depth<=depth-112 ->
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  (SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
  gz_mode g=GZ_READ -> gz_again g=0 -> gz_have g=0 -> GzReadM.gz_serious g=false -> (gz_size g=0 -> gz_how g=LOOK) ->
  impl R (Site.read resv (Z.to_N bit) g d) s after
    (MS (regs ret (wz p) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros native fits reserved kit steps run cap mode again empty normal fresh. eapply (refill_from GzipGetcInvokeA.conditions child_depth);
    first [apply GzipGetcInvokeA.from_contract;exact native|assumption|apply GzipGetcInvokeA.no_retry;assumption|apply GzipGetcInvokeA.clear;exact conditions].
Qed.
Theorem retry_empty_from eligible child_depth :
  GzipGetcInvokeA.service resv child_depth eligible -> GzStackDepthsSA.GZERROR_STACK_SA<=child_depth<=depth-112 ->
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  (SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
  gz_mode g=GZ_READ -> gz_again g<>0 -> gz_have g=0 -> eligible (gz_error_m g 0 None None) ->
  impl R (Site.read resv (Z.to_N bit) g d) s after
    (MS (regs ret (wz p) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros read fits reserved kit steps run [cap absent] mode again empty conditions.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  assert (equivalent:Site.read resv (Z.to_N bit) g=Site.read resv 1 g).
  { unfold Site.read. f_equal. apply (GzipGetc.Results.select_empty g (Z.to_N bit)
      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)). intro zero. exact empty. }
  rewrite equivalent. eapply (join la lib);try eassumption.
  destruct (prepare la lib opened reserved kit) as (pre & free & pinned).
  destruct (environment la lib opened steps run cap absent) as [bounded dpre].
  pose proof src as (pos & _). unfold Site.read,arm_regsSA. cbn [N.eqb].
  eapply (GzipGetcRetryEmptyA.public_from resv eligible depth child_depth GzReadPW2.GZREAD_TICKS_W);try solve [eassumption|lia|unfold depth;lia|apply wa_unsigned;lia|reflexivity].
  intros val g' dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mm lib' post updated reading range kept.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr',fc',mm,lib'. repeat first [exact post|exact updated|exact reading|exact kept|exact range|reflexivity|split].
Qed.
Theorem retry_empty child_depth :
  GzipGetcInvokeA.specification resv child_depth -> GzStackDepthsSA.GZERROR_STACK_SA<=child_depth<=depth-112 ->
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  (SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
  gz_mode g=GZ_READ -> gz_again g<>0 -> gz_have g=0 -> GzipGetcInvokeA.conditions g ->
  impl R (Site.read resv (Z.to_N bit) g d) s after
    (MS (regs ret (wz p) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros native fits reserved kit steps run cap mode again empty conditions. eapply (retry_empty_from GzipGetcInvokeA.conditions child_depth);
    first [apply GzipGetcInvokeA.from_contract;exact native|assumption|apply GzipGetcInvokeA.no_retry;assumption|apply GzipGetcInvokeA.clear;exact conditions].
Qed.
Theorem retry_pending :
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  bit<>0 -> gz_mode g=GZ_READ -> gz_again g<>0 -> 0<gz_have g ->
  impl R (Site.read resv (Z.to_N bit) g d) s after
    (MS (regs ret (wz p) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros reserved kit steps run direct mode again pending.
  assert (one:bit=1) by lia. rewrite one at 1. cbn [Z.to_N].
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  eapply (join la lib);try eassumption.
  destruct (prepare la lib opened reserved kit) as (pre & free & pinned).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf. pose proof src as (pos & _).
  unfold Site.read,arm_regsSA. cbn [N.eqb].
  eapply (GzipGetcRetryPendingA.public_read resv depth GzReadPW2.GZREAD_TICKS_W);try solve
    [eassumption|lia|unfold depth,GzStackDepthsSA.GZERROR_STACK_SA,GzOpenS.GZERROR_TICKS,GzReadPW2.GZREAD_TICKS_W;lia|apply wa_unsigned;lia|reflexivity].
  intros val g' dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mm lib' post updated reading range kept.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr',fc',mm,lib'. repeat first [exact post|exact updated|exact reading|exact kept|exact range|reflexivity|split].
Qed.
End Public.
