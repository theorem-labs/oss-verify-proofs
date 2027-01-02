(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedKeepAU DriverAstrUncompressBuffersAU DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ArmFrameKitSA AFpZoneSAU DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferSourceAU DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU DriverAstrRetainedKeepAU UncompressWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module D := DriverAstrUncompressNativePostAU.
Module Callee := DriverAstrUncompressCalleeAU.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressWalkAU.
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Section Keep.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Definition returned F fb R d0 m sv s6 s7 s8 s9 s10 s11 (r:unit*DS) sx Rx ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists a0 fc mx,
  Arm.ret02 F fb (wz (fb+352)) Walk.SA2_TAIL a0 s6 s7 s8 s9 s10 s11 fc mx ms /\ frm0 fc /\
  D.live F fb Rx (snd r) sx mx sv /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx /\ Arm.room02 d0 64 (snd r).
Lemma keep F fb R d0 d s m sv rcv out written src dst ws t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> D.output F fb R d s m sv rcv out written ->
  Arm.cells02 F fb R m src dst (wz written) ws ok ok -> Arm.room02 d0 34 d ->
  rcv=0 -> 0<=written<=16384 -> frm0 fc ->
  impl R (Arm.mKP02 resv out d) s (returned F fb R d0 m sv s6 s7 s8 s9 s10 s11)
    (MS (arm_regsSAU F fb (wz (fb+352)) (wz Walk.SA2_TAIL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz (V_A F)) (wz 1) (wz dst) (wz written) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr
      (wz AddrAUS.f_keep) fc None m (seg_rom segs)).
Proof.
  intros context ((kit & free & c & cl & size & slot) & p & pok & cp & payload & typed & bl & result)
    (_ & _ & dr & _ & cout & _) (room & gz & before & di) success extent rounding.
  pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ cp cout)) as eq. rewrite !unsigned_lit in eq by lia;subst p.
  pose proof (result success) as used;subst written.
  pose proof context as (ctx & top & fake & count & reserve). pose proof slot as (fp & inv & (lo & mid & frame) & _).
  pose proof room as ((pc & ticks & ob) & prog). pose proof (mf_alloc_nA _ _ _ before) as alloc.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrRetainedKeepAU.run_from (Source.Output dst) resv F fb R s d m c DslZlib.K_RAW out lo mid sv
      (wz Walk.SA2_TAIL) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz 0) a4 a5 a6 a7
      (wz fb) (wz (shadow_of fb)) (wz fb) (wz (fb+352)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc native);
    [exact ctx|exact top|exact fake|exact count|exact fp|exact inv|exact di|rewrite (mf_progA _ _ _ before);exact prog|
     exact frame|exact (conj dr cout)|exact bl|exact payload|left;reflexivity|exact typed|exact kit|exact reserve|
     change (d_alloc_n d+15<2^31);unfold ARM_TICKS_MAX in ticks;lia|vm_compute;reflexivity|exact rounding]. }
  intros [u dx] sx Rx ms (grow & ra & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & fx & mx & cx & -> & round & invx & frame' & keep & step & valid).
  cbn [snd]. split;[exact grow|]. exists y10,fx,mx. split.
  { unfold Arm.ret02. rewrite (ret_pc_even Walk.SA2_TAIL) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP (arm_ctxA F fb) R Rx R d s m c (actx_site_pushA F fb ctx fake) inv grow fp) as fpx.
  pose proof (Callee.vm_frame resv F fb R Rx d dx s sx m mx c cx sv cl ok context size slot fpx invx (ex_intro _ lo (ex_intro _ mid frame')) keep) as slot'.
  assert (pres : presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact keep]. intros x hit;now right. }
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx).
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact pres|].
    destruct invx as (l & lb & er & opened). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto. }
  split;[exact round|]. split;[split;[exact kit'|split;[exact free|exists cx,cl;exact (conj size slot')]]|].
  split;[exact pres|]. split;[exact room|]. split;[exact gz|]. split;[|exact valid].
  eapply (mf_monoA (34+15) 64 d0 dx);[|lia]. eapply (mf_transA 34 15 d0 d);[exact before|exact step|lia|lia].
Qed.
End Keep.
