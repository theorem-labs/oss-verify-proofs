(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressLiveAU DriverAstrCompressStagingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Mem Step Cells FP MState RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA ArmLocalKitSA ArmFrameEntSA ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressLiveAU DriverAstrCompressStagingAU CompressCallerAU SAU_A16_sites UncompressArmAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Caller := CompressCallerAU.
Module Stage := DriverAstrCompressStagingAU.

Module Live := DriverAstrCompressLiveAU.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz := (Z_to_bv 64).
Section StageReturn.
Context {rc:runConstT}.
Lemma run resv F fb R d0 d s sv m lo mid ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> Arm.room02 d0 0 d -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
  fpA F R -> MemInvA LR HP AI (arm_ctxA F fb) R d s m -> dframeA F fb lo mid sv m -> dfkA fb m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZArmsD.stageD (St:=PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) DslZlib.SC_IN DslZlib.K_RAW d) s
    (fun r s' R' ms' => exists bytes, Live.resume F fb d0 R m 8 Caller.after_stage (wz (zlength (fst r))) s6 s7
      (wz (addr! (AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 (wz (V_A F))
      (fun R1 d1 s1 m1 => Live.input F fb R1 d1 s1 m1 sv [CB 8 bytes] (fst r)) (snd r) s' R' ms')
    (MS (arm_regsSAU F fb (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 1)) fc None m (seg_rom segs)).
Proof.
  intros context room rounding kit free fp (c & initial) frame fk.
  pose proof context as (ctx & top & fake & count & _). pose proof room as (ar & gz & mf & valid).
  assert (prog : 0 < zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - unfold arm_regsSAU. eapply Stage.run_staging with (lo:=lo) (mid:=mid) (c:=c);
      first [eassumption|reflexivity].
  - intros [bs d'] s' R' ms' (src & dst & src_old & dst_old & m1 & bytes & la & lbl & err & mu & wm & setup & src_ok & cin & slot & post).
    cbn [fst snd]. destruct post as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & c' &
      machine & st & le & opened' & handles & arena & state_pc & pc_ok & dinv' & size & bounded & staged & writes & mono & pres).
    change (zlength bs<=8192) in size.
    pose proof slot as (_ & (la0 & lbl0 & err0 & opened) & (lo0 & mid0 & real) & _).
    destruct (Live.input_geometry resv F fb R d s m1 c sv la0 lbl0 err0 src context opened src_ok cin)
      as (img_src & src_top & _).
    pose proof ctx as (sp32 & floor & depth & ceiling & high & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vimg & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_top.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono F R R' le fp) as fp'.
    assert (inv' : MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c') by (exists la,lbl,err;exact opened').
    unfold Site.stageWA,Site.STAGE_DEPTH_A in writes. change (V_A (arm_ctxA F fb)) with (V_A F) in writes.
    change (Z.of_N DslZlib.SC_IN) with 8192 in writes.
    unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth. unfold SAU_V_SIZE in vm_top.
    pose proof (@ATOP_lo rc) as atop. unfold ATOP_MIN in atop.
    assert (frame' : dframeA F fb lo0 mid0 sv m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact count|exact real|exact writes|exact mono|].
      cbn [disjoint_from]. repeat split;first [exact I|left;lia|right;lia]. }
    assert (cin' : rw_cells segs m' AddrAUS.d_sc_in [C8 (wz src)]).
    { eapply rw_cells_transport;[exact cin|exact writes|exact mono|]. cbn [disjoint_from cells_size csize].
      repeat split;first [exact I|left;lia|right;lia]. }
    pose proof (Live.vm_frame resv F fb R R' d d' s s' m1 m' c c' sv [CB 8 bytes] context eq_refl slot fp' inv'
      (ex_intro _ lo0 (ex_intro _ mid0 frame')) pres) as slot'.
    assert (keep : presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m').
    { eapply (Arm.presFA_trans02 AI);[exact setup|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pres|]. intros x h;right;exact h. }
    assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact keep|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened';tauto. }
    exists bytes. unfold Live.resume. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le _ _ _ le)|].
    exists fc,m'. split.
    + unfold Arm.ret02. exists (wz Caller.after_stage),u0,u1,u2,v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,fr.
      unfold arm_regsSAU. rewrite ret_pc_even in machine by (vm_compute;intuition congruence). exact machine.
    + split;[exact rounding|]. split.
      * split;[split;[exact kit'|split;[exact free|exists c';exact slot']]|].
        exists src;exact (conj src_ok (conj cin' (conj staged (conj bounded size)))).
      * split;[exact keep|]. split;[exact ar|]. split;[exact gz|]. split;[|exact dinv'].
        rewrite state_pc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.mf_stage16;[|exact pc_ok]. destruct mf;constructor;first [assumption|lia].
Qed.
End StageReturn.
