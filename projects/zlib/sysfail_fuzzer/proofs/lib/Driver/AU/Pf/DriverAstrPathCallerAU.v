(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr Cells Frame Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Gap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipOpenModeModel GzipPathModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ShadowA RTlsA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpKitSAU ASpPresSAU ArmFrameKitSA ArmLocalKitSA ShzArithA
  DriverCallerFrameA DriverCloseSiteA GzipInitNativeA GzipInitializeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenOperationAU BuildModePathStartAU BuildModePathAU DriverAstrOpenArmAU
  GzipOpenCarryAU GzipOpenTraceAU GzipOpenModeEntryAU GzipOpenModeFrameAU GzipOpenModeMemoryAU GzipOpenModeResultAU GzipWriterCompressionAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU
  DriverAstrGzipOpenAU DriverAstrSerializationFrameAU DriverAstrRepAU GzipOpenModeAstrAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module LocalKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Mode := GzipOpenModeResultAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).

Lemma supplied (native:DriverCloseSiteA.close_spec resv) : DriverAstrGzipOpenAU.supplied resv.
Proof.
  intros F fb R d s m c lo mid sv la lb er s7 s8 s9 s10 ok stack fake fp original count frame fk di room bits
    reserve cap gz kit caller raw dx sx Rx ms grown entered.
  destruct entered as (pid & A & cx & m0 & me & fr & fc & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    -> & frm & current & framed & fk0 & fp0 & di0 & model0 & pres0 & ptr & pathbytes & pathchars & pathlen & rawlen & shade & delta & mono & good).
  set (labels:=(pid,A,16+zlength raw)::la) in *.
  replace (shadow_of fb+98) with (shadow_of fb+96+2) in delta by lia.
  set (W:=[(shadow_of fb+96,shadow_of fb+96+2)]) in *.
  apply DriverAstrSerializationFrameAU.opened in current as [current buffer].
  assert (aligned:fb mod 64=0).
  { eapply FrameAlignment.AU.arm_frame_aligned. apply Inv.MemInvAc_iff. exists labels,lb,er;exact current. }
  pose proof (di_wf _ di0) as wf. pose proof (vw_cur _ wf) as cur.
  pose proof (GzipOpenModeEntryAU.shade_writes false F fb) as classified.
  pose proof (GzipOpenModeEntryAU.shade_apart false fb fake) as apart.
  assert (read_vm:VAT psegsAUS me (V_A F) (set_pc cx (d_pc dx))).
  { pose proof (proj1 current) as vc. destruct (proj1 (proj2 current)) as (_ & _ & pc & _).
    rewrite <-pc. replace (set_pc cx (mv_pc cx)) with cx by (destruct cx;reflexivity).
    eapply rw_cells_transport;[exact vc|exact delta|exact mono|].
    rewrite vcells_size. pose proof (Base.ablk_lin fb (fb+1024) fake).
    assert (area:amem_rng (V_A F) SAU_V_SIZE) by (unfold actx_okA in ok;tauto).
    change ((V_A F+SAU_V_SIZE<=shadow_of fb+96 \/ shadow_of fb+96+2<=V_A F) /\ True).
    split;[rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;unfold amem_rng,SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia|exact I]. }
  assert (positive:0<zlength (d_prog dx)) by (rewrite (mf_progA _ _ _ model0);exact (proj2 room)).
  set (link:=wz (AddrAUS.f_dsl_step+0x754)).
  apply BufferContractAU.implMDA_prefix37. eapply evtF_mono.
  - eapply (Mode.run false F fb Rx dx sx m0 cx sv labels lb er (d_pc dx) W ok stack fake aligned classified
      link (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz fb) (wz (shadow_of fb)) (wz fb) (wz 2) (wz (A+16)) (wz (fb+768)) s9 s10 (wz SHB) (wz (V_A F))
      fr fc lo mid me t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6); first [eassumption|lia].
  - intros last (mode & final & tail & mx & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      ready & ->).
    destruct ready as [decoded heap slot pres inv model terminated rw short chars shadow moved monotone locations].
    pose proof (GzipOpenModeModel.pathname resv raw dx (d_pc dx) mode final (vw_prog _ wf) ltac:(lia) decoded) as run.
    replace (sd_pc dx (d_pc dx)) with dx in run by (destruct dx;reflexivity).
    change (GzipOpenOperationAU.after_path resv (Some raw) dx) with (GzipPathModel.after_path resv (Some raw) dx).
    rewrite run. apply BufferContractAU.implMDA_prefix37.
    replace (ret_pc link) with link by (apply bv_eq;vm_compute;reflexivity).
    eapply BuildModePathAU.open_call;[exact (proj1 (proj2 (proj2 fp0)))|]. apply evtF_done.
    assert (keep:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx).
    { eapply ASpPresSAU.presFA_trans;[|exact pres]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres0]. intros a v;now right. }
    pose proof (GzipOpenCarryAU.runtime F fb sv 96 _ _ Rx _ sx m mx (set_pc cx final) _ kit keep slot) as runtime.
    destruct (proj1 (proj2 (proj2 slot))) as (left & right & framex).
    assert (unwind:GzOpenSAU.gz_open_unwA (ac_L F) mx (wz (ac_s1 F)) (wz (ac_sp F))).
    { apply (GzipOpenTraceAU.driver F fb left right sv m mx stack).
      - destruct caller as (parent & _ & K & SPE & slots & saves & _ & ctx & priv & un).
        destruct ctx as (_ & _ & _ & _ & _ & limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sp0).
        pose proof ok as (_ & _ & _ & _ & upper & _).
        unfold Base.al_top,page_round_up_Z;rewrite <-sp0;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_START_OFF.
        rewrite page_size_4096;clear -limit upper;Z.div_mod_to_equations;lia.
      - exact caller.
      - exact framex.
      - intros a range. pose proof ok as (_ & floor & enough & _). pose proof (@ATOP_lo rc).
        pose proof (GzipOpenModeFrameAU.below F fb ok fake) as (vtop & ftop & _).
        destruct (keep a ltac:(unfold ARM_STACK_A,ATOP_MIN in *;lia)) as [equal writable].
        + left. change (ac_sp F<=a<2^47 /\ ~winArmSAU F fb a).
          unfold winArmSAU,winVA,SAU_DS_LOC,SAU_DS_FKN,SAU_DS_FRAME,ARM_STACK_A in *;lia.
        + split;[unfold mrd;now rewrite equal|exact writable]. }
    assert (member:In (pid,A,16+zlength raw) labels) by (now left).
    pose proof (proj1 (GzipOpenModeFrameAU.classified F fb 96 _ ok stack (or_introl eq_refl) locations)) as footprint.
    pose proof (GzipOpenModeMemoryAU.arena F fb Rx dx sx m0 cx labels lb er ok fake current _ footprint _ member) as range.
    assert (str:bytes_at psegsAUS mx (A+16) (map (Z_to_bv 8) (GzipPathModel.path raw)++[Z_to_bv 8 0])).
    { eapply bytes_at_transport;[exact pathbytes|exact moved|].
      eapply ASpKitSAU.disjoint_from_sub;[exact range|cbn;lia|].
      rewrite length_app,length_map,Nat2Z.inj_add. change (Z.of_nat (length [Z_to_bv 8 0])) with 1.
      unfold zlength in *;cbn [ab3_addr ab3_size fst snd];lia. }
    pose proof (GzipOpenModeAstrAU.keep F fb 96 _ m0 mx ok stack fake (or_introl eq_refl)
      locations moved monotone buffer) as valid.
    pose proof (proj2 (DriverAstrRepAU.slot F fb Rx (sd_pc dx final) sx mx (set_pc cx final) sv 768 96 _ _)
      (conj slot valid)) as strong.
    eapply (DriverAstrOpenArmAU.pathname resv native F fb R Rx d (sd_pc dx final) sx m mx (set_pc cx final) sv
      [CB 16 (map (Z_to_bv 8) mode++Z_to_bv 8 0::tail)] labels lb er 0 mode);
      first [eassumption|exact (mf_transA 0 0 _ _ _ model0 model ltac:(lia) ltac:(lia))|reflexivity|exact I|
             unfold GzPathS.GZ_PATH_MAX;lia].
Qed.
Theorem operation : DriverAstrOperationsAU.at_dispatch resv 35%N.
Proof.
  apply DriverAstrGzipOpenAU.operation,supplied. exact (CloseCombined.close resv
    (GzipWriterCompressionAU.remaining resv) (GzipInitializeAU.initialize resv (GzipInitNativeA.initialize resv))).
Qed.
End Caller.
