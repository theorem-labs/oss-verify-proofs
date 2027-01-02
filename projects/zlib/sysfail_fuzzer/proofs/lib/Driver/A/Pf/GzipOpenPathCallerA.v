(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseAsan.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr Cells Frame Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipOpenModeModel GzipPathModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ShadowA RTlsA LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpKitSA ASpPresSA ArmFrameKitSA ArmLocalKitSA ShzArithA
  DriverCallerFrameA DriverSyncUnwindA DriverStackOperationA DriverCloseSiteA GzipInitNativeA GzipInitializeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenOperationA BuildModePathStartA BuildModePathA GzipOpenArmA
  GzipOpenCarryA GzipOpenTraceA GzipOpenModeEntryA GzipOpenModeFrameA GzipOpenModeMemoryA GzipOpenModeResultA GzipWriterCompressionA SA_A37_proof.
Import ListNotations.
Local Open Scope Z_scope.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module LocalKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Module Mode := GzipOpenModeResultA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).

Lemma supplied (native:DriverCloseSiteA.close_spec resv) : GzipOpenOperationA.supplied resv.
Proof.
  intros F fb R d s m c lo mid sv la lb er s7 s8 s9 s10 ok stack fake fp original count frame fk di room bits
    reserve cap gz kit caller raw dx sx Rx ms grown entered.
  destruct entered as (pid & A & cx & m0 & me & fr & fc & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    -> & frm & current & framed & fk0 & fp0 & di0 & model0 & pres0 & ptr & pathbytes & pathchars & pathlen & rawlen & shade & delta & mono & good).
  set (labels:=(pid,A,16+zlength raw)::la) in *.
  replace (shadow_of fb+98) with (shadow_of fb+96+2) in delta by lia.
  set (W:=[(shadow_of fb+96,shadow_of fb+96+2)]) in *.
  assert (aligned:fb mod 64=0).
  { eapply FrameAlignment.A.arm_frame_aligned. apply Inv.MemInvAc_iff. exists labels,lb,er;exact current. }
  pose proof (di_wf _ di0) as wf. pose proof (vw_cur _ wf) as cur.
  pose proof (GzipOpenModeEntryA.shade_writes false F fb) as classified.
  pose proof (GzipOpenModeEntryA.shade_apart false fb fake) as apart.
  assert (read_vm:VAT psegsAS me (V_A F) (set_pc cx (d_pc dx))).
  { pose proof (proj1 current) as vc. destruct (proj1 (proj2 current)) as (_ & _ & pc & _).
    rewrite <-pc. replace (set_pc cx (mv_pc cx)) with cx by (destruct cx;reflexivity).
    eapply rw_cells_transport;[exact vc|exact delta|exact mono|].
    rewrite vcells_size. pose proof (Base.ablk_lin fb (fb+1024) fake).
    assert (area:amem_rng (V_A F) SA_V_SIZE) by (unfold actx_okA in ok;tauto).
    change ((V_A F+SA_V_SIZE<=shadow_of fb+96 \/ shadow_of fb+96+2<=V_A F) /\ True).
    split;[rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div;unfold amem_rng,SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia|exact I]. }
  assert (positive:0<zlength (d_prog dx)) by (rewrite (mf_progA _ _ _ model0);exact (proj2 room)).
  set (link:=wz (AddrAS.f_dsl_step+0x750)).
  apply SA_A37_proof.implMDA_prefix37. eapply evtF_mono.
  - eapply (Mode.run false F fb Rx dx sx m0 cx sv labels lb er (d_pc dx) W ok stack fake aligned classified
      link (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz fb) (wz (shadow_of fb)) (wz (V_A F)) (wz 2) (wz (A+16)) (wz (fb+768)) s8 s9 s10 (wz SHB)
      fr fc lo mid me t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6); first [eassumption|lia].
  - intros last (mode & final & tail & mx & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      ready & ->).
    destruct ready as [decoded heap slot pres inv model terminated rw short chars shadow moved monotone locations].
    pose proof (GzipOpenModeModel.pathname resv raw dx (d_pc dx) mode final (vw_prog _ wf) ltac:(lia) decoded) as run.
    replace (sd_pc dx (d_pc dx)) with dx in run by (destruct dx;reflexivity).
    change (GzipOpenOperationA.after_path resv (Some raw) dx) with (GzipPathModel.after_path resv (Some raw) dx).
    rewrite run. apply SA_A37_proof.implMDA_prefix37.
    replace (ret_pc link) with link by (apply bv_eq;vm_compute;reflexivity).
    eapply BuildModePathA.open_call;[exact (proj1 (proj2 (proj2 fp0)))|]. apply evtF_done.
    assert (keep:presFA AI (arm_ctxA F fb) (winArmSA F fb) m mx).
    { eapply ASpPresSA.presFA_trans;[|exact pres]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres0]. intros a v;now right. }
    pose proof (GzipOpenCarryA.runtime F fb sv 96 _ _ Rx _ sx m mx (set_pc cx final) _ kit keep slot) as runtime.
    destruct (proj1 (proj2 (proj2 slot))) as (left & right & framex).
    assert (unwind:GzOpenSA.gz_open_unwA (ac_L F) mx (wz (ac_s1 F)) (wz (ac_sp F))).
    { apply (GzipOpenTraceA.driver F fb left right sv m mx stack).
      - destruct caller as (parent & _ & K & SPE & k & slots & saves & _ & ctx & priv & un).
        exact (proj1 (proj2 (proj2 (proj2 (DriverSyncUnwindA.before_step F K SPE k slots saves m ctx priv un))))).
      - exact caller.
      - exact framex.
      - intros a range. pose proof ok as (_ & floor & enough & _). pose proof (@ATOP_lo rc).
        pose proof (GzipOpenModeFrameA.below F fb ok fake) as (vtop & ftop & _).
        destruct (keep a ltac:(unfold ARM_STACK_A,ATOP_MIN in *;lia)) as [equal writable].
        + left. change (ac_sp F<=a<2^47 /\ ~winArmSA F fb a).
          unfold winArmSA,winVA,SA_DS_LOC,SA_DS_FKN,SA_DS_FRAME,ARM_STACK_A in *;lia.
        + split;[unfold mrd;now rewrite equal|exact writable]. }
    assert (member:In (pid,A,16+zlength raw) labels) by (now left).
    pose proof (proj1 (GzipOpenModeFrameA.classified F fb 96 _ ok stack (or_introl eq_refl) locations)) as footprint.
    pose proof (GzipOpenModeMemoryA.arena F fb Rx dx sx m0 cx labels lb er ok fake current _ footprint _ member) as range.
    assert (str:bytes_at psegsAS mx (A+16) (map (Z_to_bv 8) (GzipPathModel.path raw)++[Z_to_bv 8 0])).
    { eapply bytes_at_transport;[exact pathbytes|exact moved|].
      eapply ASpKitSA.disjoint_from_sub;[exact range|cbn;lia|].
      rewrite length_app,length_map,Nat2Z.inj_add. change (Z.of_nat (length [Z_to_bv 8 0])) with 1.
      unfold zlength in *;cbn [ab3_addr ab3_size fst snd];lia. }
    eapply (GzipOpenArmA.pathname resv native F fb R Rx d (sd_pc dx final) sx m mx (set_pc cx final) sv
      [CB 16 (map (Z_to_bv 8) mode++Z_to_bv 8 0::tail)] labels lb er 0 mode);
      first [eassumption|exact (mf_transA 0 0 _ _ _ model0 model ltac:(lia) ltac:(lia))|reflexivity|exact I|
             unfold GzPathS.GZ_PATH_MAX;lia].
Qed.
Theorem operation : DriverStackOperationA.at_dispatch resv 35%N.
Proof.
  apply GzipOpenOperationA.operation,supplied. exact (CloseAsan.close resv
    (GzipWriterCompressionA.remaining resv) (GzipInitializeA.initialize resv (GzipInitNativeA.initialize resv))).
Qed.
End Caller.
