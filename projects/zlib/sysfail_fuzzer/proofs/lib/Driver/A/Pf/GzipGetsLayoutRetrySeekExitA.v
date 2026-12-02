(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_walk GzipGetsOneInputsA GzipGetsPublicEntryA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzCallInstSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryEntryA GzipGetsRetryCallA GzipGetsNativeFetchA
  GzipGetcIdleA GzipGetcCallerA SA_A43_proof.
Import ListNotations.
Local Open Scope Z_scope.

Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation back := (wz (AddrAS.f_gzgets+264)).
Local Notation thread := (wz RATP_A).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryTraceA GzipGetsSkipTraceA GzipFetchCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
Module Saved := GzipFetchCallerFrameA.
Module Trace := GzipGetsSkipTraceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryActionA GzipGetsRetryFrameA GzipGetsFetchFrameA GzipUngetcCallA GzipReadCallFrameA.
Module Action := GzipGetsRetryActionA.
Module Frame := GzipGetsFetchFrameA.
Module Entry := GzipGetsRetryEntryA.
Module Call := GzipGetsRetryCallA.
Module Fetch := GzipGetsNativeFetchA.
Module C := GzCallInstSA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation pre := GzipGetcCallerA.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryPreparedA GzipGetsRetryNextA GzipGetsLayoutLineResumeA GzipGetsSeekFrameA GzipGetsSeekEntryA GzipReadBufferLoopFrameA.
Module Prepared := GzipGetsRetryPreparedA.
Module Line := GzipGetsLayoutLineResumeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSeekWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSzPf GzBoundS GzRdSFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetrySeekEntryA GzipGetsLayoutSkipRunA GzipGetsSkipReturnA GzipGetsLayoutSkipInvokeA GzipGetcInvokeA.
Module Head := GzipGetsRetrySeekEntryA.
Module Skip := GzipGetsLayoutSkipRunA.
Module Return := GzipGetsSkipReturnA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsFetchFiledA GzipGetsSkipErrorA GzipGetsLayoutRetrySeekRunA GzipGetsRetryNextA GzSkipWalkA GzipGetsSkipSiteA.
Module Run := GzipGetsLayoutRetrySeekRunA.
Module Filed := GzipGetsFetchFiledA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
Local Notation window d lib p g n := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a).
Theorem finish {rc:runConstT} resv D child F FB R d s m c p g n fc dx h code v dy sy Ry ms :
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 0<child<=D-176 -> child mod 8=0 ->
  4528<=D -> 0<p<2^64 -> 1<=n<=32768 -> gz_pos h+gz_skip h<=GzBoundS.GZ_BND ->
  Run.result resv D (if n=?1 then 0 else 15) F FB R d s m c p g n fc dx h ((code,v),dy) sy Ry ms ->
  impl Ry (lift resv (gzgets_siteP_prefix.RESTm n fuel (code,v)) dy) sy (Filed.witness F FB R d m p n g D s c) ms.
Proof.
  intros fetch layout fits align depth pointer width maxpos (trace & rh & files & state).
  set (T:=if n=?1 then 0 else 15) in *.
  destruct state as (la & lib & libx & old & junk & s9 & s10 & opened & hand & before & tracked & parent & pinned & updated &
    saved & data & topw & pc).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  unfold Run.physical,GzipGetsLayoutSkipInvokeA.pc_result in pc. destruct (code=?0) eqn:check.
  - apply Z.eqb_eq in check;subst code.
    destruct pc as (cleared & rs & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & live & machine).
    assert (at_read:Line.ready resv D 1 T F FB R d s m c p g n fc v dy sy Ry ms).
    { exists la,lib,libx,old,junk,s9,s10. refine (conj opened (conj hand (conj before (conj tracked (conj parent
        (conj pinned (conj updated (conj saved (conj data (conj topw _)))))))))).
      exists link,t0,t1,t2,(GzSkipWalkA.r_s0 rs),(GzSkipWalkA.r_s1 rs),a0,a1,a2,a3,a4,a5,a6,a7,
        (GzSkipWalkA.r_s5 rs),(GzSkipWalkA.r_s7 rs),(GzSkipWalkA.r_s8 rs),(GzSkipWalkA.r_s9 rs),(GzSkipWalkA.r_s10 rs),
        (GzSkipWalkA.r_s11 rs),t3,t4,t5,t6,fr.
      rewrite machine. destruct live as [l|l];subst rs;reflexivity. }
    pose proof trace as (_ & _ & _ & _ & [_ low] & position & stationary & _).
    assert (up:gz_pos v+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.GZ_STEP;lia).
    destruct (Z.eq_dec n 1) as [one|long].
    + subst n. unfold T in at_read;change (1=?1) with true in at_read.
      eapply (Line.one resv D 1 F FB R d s m c p g fc v dy sy Ry);[lia|exact at_read].
    + unfold T in at_read;rewrite (proj2 (Z.eqb_neq n 1) long) in at_read.
      eapply (Line.read resv D child 1 F FB R d s m c p g n fc v dy sy Ry);first [eassumption|lia].
  - destruct pc as [failed [_ ended]]. subst code.
    pose proof tracked as [(somefc & aggregate) (_ & kept & _)].
    pose proof parent as [_ (_ & _ & _ & frm & _)].
    assert (total:GzipGetcIdleA.native_post D sp thread L R lb lib fk (window d lib p g n) lo m sy dy mf libx fcx B Ry)
      by exact (conj (proj1 aggregate) (conj frm (proj2 (proj2 aggregate)))).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Ry _ ZHooksD.G0 _ (None,v) dy sy).
    + reflexivity.
    + destruct saved as (_ & (cells & stack & validx & geometry & area) & _).
      eapply evtF_mono.
      * exact (GzipGetsSkipErrorA.run Ry mf p n top lo (wz (ac_gp F)) thread junk ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
        (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) ms geometry area cells validx stack ended).
      * intros final (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & eqn & _).
      exists la,lib;split;[exact opened|];split;[exact hand|]. exists mf,libx,(ms_fcsr ms),s9,s10,(wz SHB),old.
      refine (conj total (conj kept (conj updated (conj Logic.I (conj data _))))).
      unfold Op.ret43,arm_regsSA. replace (ret_pc ret) with ret in eqn by (apply bv_eq;reflexivity).
      exists ret,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact eqn.
Qed.
