(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells FP Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzDpostSeqAU GzDpostMonoAU GzCallInstSAU ZliftSKitA GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsPublicEntryAU BufferContractAU GzRdOpsNrLeafPfAU GzipGetsSeekHeadAU GzipGetsRefillEntryAU
  GzipGetsFetchFiledAU GzipGetsSeekFrameAU GzipGetsLayoutSeekLoopAU GzipGetsLayoutEmptyFetchAU GzipGetsNativeFetchAU GzipReadFieldsAU CharNativeRepresentationAU GzipGetcCallerAU GzipGetcIdleAU GzipReadBufferLoopFrameAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Open Scope Z_scope. Import ListNotations.
Module Op := SA_A43_proof.
Module C := GzCallInstSAU.
Local Notation io := AddrAUS.d_sc_io.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation window d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io n a).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation post := GzipGetcIdleAU.native_post.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFrameAU GzipGetsBufferedInputsAU GzipGetsRetryEntryAU GzipGetsBufferedEntryAU GzipFetchCallerFrameAU GzipRuntimePinAU GzipGetsSeekOneWalkAU.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Module Saved := GzipFetchCallerFrameAU.
Definition physical (F:actxA) (FB p n:Z) (s9 s10:word) (last:machine_state) : Prop :=
  let top:=ac_s1 F in let mf:=ms_mem last in let fcx:=ms_fcsr last in
  exists link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,last=MS (GzipGetsSeekHeadAU.returned_regs p top link (wz(ac_gp F)) thread t0 t1 t2 n 0 a1 a2 a3 a4 a5 a6 a7
      (wz(shadow_of FB)) (wz FB) (wz p) (wz(FB+208)) s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6) fr (wz(AddrAUS.f_gzgets+312)) fcx None mf (seg_rom psegsAUS).

Definition with_frame {rc:runConstT} resv D T0 T F FB R d s m c p g n fc h dx sx Rx last (at_site:word->word->machine_state->Prop) :=
  let top:=ac_s1 F in let sp:=wz top in let L:=ac_L F in let fk:=ac_fk (arm_ctxA F FB) in
  let lo:=ac_lo F in let B:=ac_ab F in let mf:=ms_mem last in let fcx:=ms_fcsr last in
  exists la lib libx old junk s9,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno(d_t d))) /\ hand m d lib p g /\
    pre resv D T0 L R m s d (ac_lb F++la) lib fk ret sp thread fc lo B /\
    GzipGetsFetchFrameAU.tracked D L (ac_lb F++la) fk lo B p n sp thread R m d lib g Rx mf sx dx libx h /\
    pre resv D T L Rx mf sx dx (ac_lb F++la) libx fk ret sp thread fcx lo B /\ pin mf thread /\ hand mf dx libx p h /\
    Saved.saved Saved.gzgets p mf Rx top lo (GzipGetsRetryEntryAU.outer F FB p n junk s9) /\
    rw_cells psegsAUS mf io [CB 32769 old] /\ bv_unsigned sp=top /\ at_site s9 (wz SHB) last.

Definition ready {rc:runConstT} resv D T0 T F FB R d s m c p g n fc h dx sx Rx last :=
  with_frame resv D T0 T F FB R d s m c p g n fc h dx sx Rx last (physical F FB p n).

Theorem one {rc:runConstT} resv D T0 F FB R d s m c p g fc h dx sx Rx ms :
  4368<=D -> ready resv D T0 0 F FB R d s m c p g 1 fc h dx sx Rx ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm 1 GzReadM.GZ_RD_FUEL (0,h)) dx) sx
    (GzipGetsFetchFiledAU.witness F FB R d m p 1 g D s c) ms.
Proof.
  intros depth (la & lib & libx & old & junk & s9 & opened & hand0 & before & tracked & parent & pin0 & updated &
    (block & (cells & stack & validx & geometry & area) & apart & fp) & data & topw & link & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
  set (top:=ac_s1 F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (L:=ac_L F) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *. set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (Some [0],h) dx sx).
  - reflexivity.
  - pose proof parent as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _ & _ & (_ & _ & _ & shfp) & _) _].
    destruct (GzipGetsBufferedInputsAU.terminator mf Rx old 0 ltac:(lia) data globals (proj1 area) shfp) as (b & byte & byte_area & shadow & shadow_area).
    rewrite Z.add_0_r in byte,byte_area,shadow,shadow_area.
    rewrite machine. eapply evtF_mono.
    + exact (GzipGetsSeekOneWalkAU.finish_at link Rx mf p top lo (wz (ac_gp F)) thread junk b ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
        (wz FB) (wz 2) (wz 1) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of FB)) (wz FB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        t3 t4 t5 t6 fr fcx geometry area cells byte shadow shadow_area validx stack).
    + intros last (final & eqn & wrote & edits' & mono' & good & free').
      pose proof (GzipGetsSeekFrameAU.terminated resv D T0 R m s d lb lib fk L ret (wz top) thread fc lo B p g Rx mf sx dx libx h fcx final old
        ltac:(lia) before tracked parent updated data wrote ltac:(now rewrite topw) mono' good ltac:(now rewrite topw)) as (all & keep & hnd & line & buf).
      exists la,lib;split;[exact opened|];split;[exact hand0|]. exists final,libx,fcx,s9,(wz SHB),((Z_to_bv 8 0)::skipn 1 old).
      refine (conj all (conj keep (conj hnd (conj line (conj buf _))))).
      unfold BufferContractAU.ret37,arm_regsSAU. replace (ret_pc ret) with ret in eqn by (apply bv_eq;reflexivity).
      exists ret,t0,t1,t2,(wz 0),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact eqn.
Qed.

Theorem read {rc:runConstT} resv D child T0 F FB R d s m c p g n fc h dx sx Rx ms :
  GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 0<child<=D-144 -> child mod 8=0 ->
  4528<=D -> 0<p<2^64 -> 1<n<=32768 -> gz_skip h=0 -> GzReadM.gz_rhinv h -> GzReadSzPf.SZ0 h ->
  GzReadSAUW2.rd_f2sA h dx -> 0<=gz_pos h+gz_have h -> gz_pos h+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP ->
  ready resv D T0 15 F FB R d s m c p g n fc h dx sx Rx ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm n GzReadM.GZ_RD_FUEL (0,h)) dx) sx
    (GzipGetsFetchFiledAU.witness F FB R d m p n g D s c) ms.
Proof.
  intros fetch layout fits aligned depth pointer width cleared rh stationary files poslow up (la & lib & libx & old & junk & s9 & opened & hand0 & before & tracked & parent & pin0 & updated &
    (block & (cells & stack & validx & geometry & area) & apart & fp) & data & topw & link & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
  set (top:=ac_s1 F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (L:=ac_L F) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *. set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D 15 L Rx mf sx dx lb libx fk ret (wz top) thread fcx lo B p h ltac:(lia)
    parent updated) as (above & cap & floorx & roomx & _). rewrite topw in roomx.
  set (sp:=wz top) in *.
  apply BufferContractAU.implMDA_prefix37. rewrite machine. eapply evtF_cut.
  - exact (GzipGetsSeekHeadAU.read_header Rx mf p top link (wz (ac_gp F)) thread t0 t1 t2 n a1 a2 a3 a4 a5 a6 a7
      (wz (shadow_of FB)) (wz FB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr fcx lo junk
      (wz (V_A F)) (wz SHB) s9 (wz (FB+208)) (wz p) (wz n) (wz 2) (wz FB) (wz (shadow_of FB)) (wz FB) sp (wz (ac_sp F))
      ret width block fp geometry area ltac:(lia) validx stack cells).
  - intros head (mid & small & -> & newcells & writes & mono & valid1 & short).
    set (registers:=GzipGetsRefillEntryAU.outer F FB p n small s9).
    pose proof (GzipGetsSeekFrameAU.header resv D T0 15 R m s d lb lib fk L ret sp thread fc lo B p n g Rx mf sx dx libx h fcx mid old registers
      ltac:(lia) ltac:(lia) before tracked parent pin0 updated block fp ltac:(now rewrite topw) ltac:(now rewrite topw) data eq_refl
      ltac:(now rewrite topw) mono valid1 ltac:(now rewrite topw) ltac:(now rewrite topw)) as (tracked' & parent' & pin' & represented & saves & full).
    destruct (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 represented))) as (_ & _ & _ & _ & _ & have).
    apply evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + pose proof (GzipGetsLayoutSeekLoopAU.run resv D child T0 L lb fk lo B p n R m s d lib g fc Rx mid sx dx libx h fcx small old
        ret sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        link (wz SHB) (wz p) (wz (FB+208)) (wz SHB)
        t0 t1 t2 (wz io) (wz n) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fetch layout fits aligned ltac:(lia)
        pointer width before tracked' parent' pin' represented saves full have rh cleared stationary files poslow up) as resumed.
      cbv zeta in resumed;rewrite topw in resumed;exact resumed.
    + intros r sy Ry last completed. exists la,lib;split;[exact opened|];split;[exact hand0|].
      exact (GzipGetsLayoutEmptyFetchAU.finish D F FB R d m la lib g p n s9 r sy Ry last completed).
Qed.
