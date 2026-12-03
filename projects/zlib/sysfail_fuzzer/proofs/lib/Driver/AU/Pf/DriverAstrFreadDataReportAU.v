(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsDataAU DriverAstrRepAU DriverAstrSystemAU.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Image Mem MState PropExec Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS LibRepA ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralReportAU BufferSourceAU DriverAstrGetsDataAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation MD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Output.
Context {rc:runConstT}.
Theorem data F FB R (d:dstate AsanCtrl.aptr zt zobj) s m (c:vmc) sv (ret:Z) (bs:list Z)
    (kind t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  List.length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_out_bytes d+239<2^63 ->
  0<=zlength bs<=32768 -> Forall (fun x=>0<=x<256) bs -> bytes_at image m buf (to_bytes bs) -> frm0 fc ->
  MD R (zreport psa_so set_so_psa what 0 bs d) s (DriverAstrGetsDataAU.post F FB R d s m sv bs ret kind s6 s7 s8 s9 s10 s11)
    (MS (arm_regsSAU F FB kind (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0x23620)
      (wz 0) (wz buf) (wz (zlength bs)) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom image)).
Proof.
  intros rpc ok sp block saved fp mem frame fake inv room count bytes buffer frm.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block) as (site & free0 & free3 & _).
  destruct (DriverAstrGetsDataAU.buffer_bounds (arm_ctxA F FB) (ac_s1 F) (zlength bs) site count) as (bound & place).
  destruct (DriverAstrGetsDataAU.footprint_ranges F R (zlength bs) fp count) as (rng & shadow).
  assert (gs:glob_shzSAU m) by (destruct mem as (la & lb & er & opened);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  assert (clean:0<zlength bs -> shz image m buf (zlength bs)).
  { intro pos. exact (proj1 (BufferSourceAU.geometry false F R m (zlength bs) ltac:(change (0<zlength bs<=32769);lia) fp gs)). }
  pose proof ok as (align & low & dep & sab & ab & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrSystemAU.report (arm_ctxA F FB) R d s m c what bs 0x23620 buf 0 (ac_s1 F));
    [exact site|exact fp|exact mem|exact free0|exact free3| | | |vm_compute;reflexivity|cbn;lia|lia|exact bytes|exact buffer|reflexivity|lia|exact bound|exact place|exact (fun _=>rng)|exact (fun _=>shadow)|exact clean|exact room|exact frm].
    all: cbn [arm_ctxA push_fkA ac_sp];unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia. }
  intros [u d'] sy ry ms (grow & raw).
  assert (len:0<=zlength (firstn 239 (DslState.report_line what 0 bs))<=239) by (unfold zlength;rewrite length_firstn;lia).
  eapply DriverAstrGetsDataAU.finish with (c:=c) (line:=firstn 239 (DslState.report_line what 0 bs));try solve [eassumption|lia|exact (proj1 len)|exact (proj2 len)].
Qed.
End Output.
