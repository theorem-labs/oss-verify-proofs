(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcPublicSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
Local Notation saved9 := GzipGetcPublicSiteAU.saved9.
Local Notation return_address := GzipGetcPublicSiteAU.return_address.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word) (idx:N) (e:DslState.handle zobj) (g:gzst) (p bit:Z)
  (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation ret := (wz (return_address bit)).
Local Notation X lib := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation regs r x0 v0 v1 v2 x1 x2 x3 x4 x5 x6 x7 v3 v4 v5 v6 :=
  (arm_regsSAU F FB (wz bit) r (wz (ac_gp F)) (wz RATP_A) v0 v1 v2 x0 x1 x2 x3 x4 x5 x6 x7
    (wz p) s7 s8 (saved9 F bit s9) (wz ShadowA.SHB) (wz (V_A F)) v3 v4 v5 v6).
Local Notation after := (Site.after F FB R d m sv idx (DslState.h_n e) p bit).
Hypotheses (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:B.ablk FB (FB+1024))
  (len:length sv=13%nat) (fp:fpA F R) (mem:MemInvAc lr hp AI (arm_ctxA F FB) R d s m c)
  (frame:exists lo mid,dframeA F FB lo mid sv m) (fake:dfkA FB m) (inv:dinv d) (cursor:d_pc d<=d_fe d)
  (room:d_alloc_n d+ARM_TICKS_MAX<2^31) (frm:frm0 fc) (src:ShadowGzipHandle.source d c idx e g p) (choice:0<=bit<2).
Theorem returned la lib val g' dx sx Rx mm lib' D fc' fr' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 :
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> handle m d lib p g ->
  0<D<=ARM_STACK_A-SAU_DS_FRAME -> GzBoundS.gz_runU (d_steps d-1) g -> 1<=d_steps d ->
  ZliftSRefileA.gz_refile_facts d dx idx g g' 9 -> GzArmCallSAU.zlift_exitA d dx -> psa_so sx=psa_so s ->
  d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 -> GzBoundS.gz_lowU g' -> GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP ->
  ZtInvU.ZT_ERRNO_RANGE dx -> gz_mode g'=gz_mode g -> handle mm dx lib' p g' -> GzCallAU.gz_lkeepA d dx lib lib' ->
  GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib
    (ac_fk (arm_ctxA F FB)) (X lib) (ac_lo F) m sx dx mm lib' fc' (ac_ab F) Rx -> -2^31<=val<2^31 ->
  ExecF.evtF image Rx (after ((val,g'),dx) sx Rx)
    (MS (regs ret (wz val) i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6) fr' (ret_pc ret) fc' None mm (seg_rom image)).
Proof.
  intros opened (h0 & members) fits before steps filed exit so alloc low growth errno mode updated lkeep post width.
  pose proof src as (pv & slot & n & kind & payload & selected & ptr). rewrite <- selected in kind,payload.
  pose proof h0 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & self & _) & _).
  assert (hand:GzBoundS.gz_runU (d_steps dx) g').
  { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds. replace (d_steps d) with (d_steps d-1+1) by lia.
    eapply GzBoundS_proof.gz_runU_step;eassumption || lia. }
  assert (scratch:exists b,rw_cells image mm AddrAUS.d_sc_io [CB 0 b]).
  { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j hj;cbn in hj;lia]. }
  assert (al:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));unfold ARM_TICKS_MAX in room;lia).
  pose proof (GzipRestoreAU.restore F FB R Rx d dx s sx m mm c la lib lib' idx g g' p D fc' (X lib) 9 0 sv
    ok stack block fp len frame fake opened inv slot kind payload ptr self members filed exit al so errno mode hand (proj1 updated) lkeep
    (fun a hit=>or_introl hit) ltac:(lia) scratch (proj1 fits) ltac:(lia)
    (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & memory & frame' & fake' & kept & valid & valid0).
  assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
  assert (same:ShadowGzipHandle.store idx (DslState.h_n e) g' dx=GzSlotUpdatesA.store dx idx g') by
    (unfold ShadowGzipHandle.store,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
  rewrite <- same in memory,valid. pose proof (proj1 (proj1 post)) as growing. pose proof (proj1 (proj2 post)) as form.
  assert (located:DslState.h_p (DslBytes.nthN idx (d_h (ShadowGzipHandle.store idx (DslState.h_n e) g' dx)) DslState.h_empty)=Some (ZO_gz g')).
  { rewrite same,(GzSlotUpdatesA.get_stored _ _ _ valid0 slot),dh,selected;reflexivity. }
  assert (ticks:ArmKitPA.mfSA 9 d (ShadowGzipHandle.store idx (DslState.h_n e) g' dx)) by
    (eapply GzipRestoreAU.model_frame;[exact exit|exact alloc|exact cursor|lia]).
  assert (cases:bit=0 \/ bit=1) by lia. destruct cases as [zero|one];rewrite ?zero,?one in *;unfold saved9,return_address;
    cbn [Z.eqb];unfold arm_regsSAU.
  - replace (ret_pc _) with (pc 0x3950) by (apply bv_eq;vm_compute;reflexivity).
    apply GzipGetcRouteAU.empty_return, ExecF.evtF_done. unfold Site.after.
    exists 9,c,mm,fc',fr',(pc 0x3950),i0,i1,i2,(wz val),y1,y2,y3,y4,y5,y6,y7,s8,s9,(wz ShadowA.SHB),(wz (V_A F)),i3,i4,i5,i6.
    split;[reflexivity|]. split;[exact form|]. split;[exact width|]. split;[exact growing|].
    do 6 (split;[assumption|]). split;[lia|]. exact (conj valid (conj located ptr)).
  - replace (ret_pc _) with (pc 0x3154) by (apply bv_eq;vm_compute;reflexivity).
    apply GzipGetcRouteAU.public_return, ExecF.evtF_done. unfold Site.after.
    exists 9,c,mm,fc',fr',(pc 0x3154),i0,i1,i2,(wz val),y1,y2,y3,y4,y5,y6,y7,s8,s9,(wz ShadowA.SHB),(wz (V_A F)),i3,i4,i5,i6.
    split;[reflexivity|]. split;[exact form|]. split;[exact width|]. split;[exact growing|].
    do 6 (split;[assumption|]). split;[lia|]. exact (conj valid (conj located ptr)).
Qed.
End Public.
