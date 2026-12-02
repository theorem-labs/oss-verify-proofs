(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame GzHandleSAU ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsOneInputsAU GzipGetsPublicEntryAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryEntryAU GzipGetsRetryCallAU GzipGetsNativeFetchAU
  GzipGetcIdleAU GzipGetcCallerAU BufferContractAU.
Import ListNotations.
Local Open Scope Z_scope.

Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsAU.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation back := (wz (AddrAUS.f_gzgets+268)).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryTraceAU GzipGetsSkipTraceAU GzipFetchCallerFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Module Saved := GzipFetchCallerFrameAU.
Module Trace := GzipGetsSkipTraceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryActionAU GzipGetsRetryFrameAU GzipGetsFetchFrameAU GzipReadBufferLoopEndAU GzipReadFieldsAU.
Module Action := GzipGetsRetryActionAU.
Module Frame := GzipGetsFetchFrameAU.
Module Entry := GzipGetsRetryEntryAU.
Module Call := GzipGetsRetryCallAU.
Module Fetch := GzipGetsNativeFetchAU.
Module C := GzCallInstSAU.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation pre := GzipGetcCallerAU.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryPreparedAU GzipGetsRetryNextAU GzipGetsLayoutLineResumeAU GzipGetsSeekFrameAU GzipReadBufferLoopFrameAU.
Module Prepared := GzipGetsRetryPreparedAU.
Module Line := GzipGetsLayoutLineResumeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSzPf GzBoundS GzRdSFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetrySeekEntryAU GzipGetsLayoutSkipRunAU GzipGetsSkipReturnAU GzipGetsLayoutSkipInvokeAU GzipGetcInvokeAU.
Module Head := GzipGetsRetrySeekEntryAU.
Module Skip := GzipGetsLayoutSkipRunAU.
Module Return := GzipGetsSkipReturnAU.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFiledAU GzipGetsSkipErrorAU GzipGetsLayoutRetrySeekRunAU GzipGetsRetryNextAU BufferContractAU.
Module Run := GzipGetsLayoutRetrySeekRunAU.
Module Filed := GzipGetsFetchFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
Local Notation window d lib p g n := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
Theorem finish {rc:runConstT} resv D child F FB R d s m c p g n fc dx h code v dy sy Ry ms :
  GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 0<child<=D-144 -> child mod 8=0 ->
  4528<=D -> 0<p<2^64 -> 1<=n<=32768 -> gz_pos h+gz_skip h<=GzBoundS.GZ_BND ->
  Run.result resv D (if n=?1 then 0 else 15) F FB R d s m c p g n fc dx h ((code,v),dy) sy Ry ms ->
  impl Ry (lift resv (gzgets_siteP_prefix.RESTm n fuel (code,v)) dy) sy (Filed.witness F FB R d m p n g D s c) ms.
Proof.
  intros fetch layout fits align depth pointer width maxpos (trace & rh & files & state).
  set (T:=if n=?1 then 0 else 15) in *.
  destruct state as (la & lib & libx & old & junk & s9 & opened & hand & before & tracked & parent & pinned & updated &
    saved & data & topw & pc).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  destruct pc as (outcome & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
  destruct outcome as [failed|[success cleared]];[|subst code].
  2: { apply BufferContractAU.implMDA_prefix37. rewrite machine. eapply evtF_mono.
       - exact (GzipGetsRetryNextAU.after_success Ry mf p top (wz(AddrAUS.f_gzgets+304)) (wz(ac_gp F)) thread t0 t1 t2 n a1 a2 a3 a4 a5 a6 a7
          (wz(shadow_of FB)) (wz FB) (wz p) (wz(FB+208)) s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6 fr fcx).
       - intros at_head ->.
         let last:=match goal with |- impl _ _ _ _ ?z=>z end in
           assert (at_read:Line.ready resv D 1 T F FB R d s m c p g n fc v dy sy Ry last).
         { exists la,lib,libx,old,junk,s9. refine (conj opened (conj hand (conj before (conj tracked (conj parent
             (conj pinned (conj updated (conj saved (conj data (conj topw _)))))))))).
           exists (wz(AddrAUS.f_gzgets+304)),t0,t1,t2,(wz(-1)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. reflexivity. }
    pose proof trace as (_ & _ & _ & _ & [_ low] & position & stationary & _).
    assert (up:gz_pos v+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.GZ_STEP;lia).
    destruct (Z.eq_dec n 1) as [one|long].
    + subst n. unfold T in at_read;change (1=?1) with true in at_read.
      eapply (Line.one resv D 1 F FB R d s m c p g fc v dy sy Ry);[lia|exact at_read].
    + unfold T in at_read;rewrite (proj2 (Z.eqb_neq n 1) long) in at_read.
      eapply (Line.read resv D child 1 F FB R d s m c p g n fc v dy sy Ry);first [eassumption|lia].
  }
  subst code.
  pose proof tracked as [(somefc & aggregate) (_ & kept & _)].
  pose proof parent as [_ (_ & _ & _ & frm & _)].
  assert (total:GzipGetcIdleAU.native_post D sp thread L R lb lib fk (window d lib p g n) lo m sy dy mf libx fcx B Ry)
    by exact (conj (proj1 aggregate) (conj frm (proj2 (proj2 aggregate)))).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Ry _ ZHooksD.G0 _ (None,v) dy sy).
  - reflexivity.
  - destruct saved as (_ & (cells & stack & validx & geometry & area) & _).
    rewrite machine. eapply evtF_mono.
    + exact (GzipGetsSkipErrorAU.run Ry mf p n top lo (wz (ac_gp F)) thread junk ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
        (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of FB)) (wz FB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        t3 t4 t5 t6 fr fcx geometry area cells validx stack).
    + intros final [eqn _]. exists la,lib;split;[exact opened|];split;[exact hand|]. exists mf,libx,fcx,s9,(wz SHB),old.
      refine (conj total (conj kept (conj updated (conj Logic.I (conj data _))))).
      unfold BufferContractAU.ret37,arm_regsSAU. replace (ret_pc ret) with ret in eqn by (apply bv_eq;reflexivity).
      exists ret,t0,t1,t2,(wz (-1)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact eqn.
Qed.
