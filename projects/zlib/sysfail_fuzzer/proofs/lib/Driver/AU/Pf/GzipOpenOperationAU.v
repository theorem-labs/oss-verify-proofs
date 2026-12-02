(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.


From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel GzipPathModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverOperationsA
  DriverRuntimeKitA DriverCallerFrameA DriverStackOperationA ArmFrameKitSA ArmLocalKitSA AFpZoneSAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU SAU_A54_cl GzipFinishAU GzipOpenPathAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require StringOperationA CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B := BufferContractAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation lr := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation frame FB lo mid sv :=
  (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv).
#[local] Abbreviation initial6 FB := (wz FB).
#[local] Abbreviation initial11 F := (wz SHB).
#[local] Abbreviation fixed20 F FB := (wz (V_A F)).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModePathStartAU.

Section Open.
  Context {rc : runConstT} (resv : list (Z*Z)).
  Definition after_path : option (list Z) -> MD PStateA AsanCtrl.aptr zt zobj Z :=
    GzipPathModel.after_path resv.

  Section Library.
  Variable library : (word->option BvBase.byte) -> DS -> list Z ->
    list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.

  Local Ltac at_library T :=
    let t := eval pattern lr in T in lazymatch t with ?body _ => exact (body library) end.
  Definition dispatch_for : Prop :=
    ltac:(let T := eval hnf in (DriverStackOperationA.at_dispatch resv 35%N) in at_library T).
  Definition finish_law : Prop := ltac:(let T := type of (@GzipFinishAU.post rc) in at_library T).

  Definition supplied_for : Prop :=
    forall F FB R (d : DS) s m c lo mid sv la lb er s7 s8 s9 s10,
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    ABase.ablk FB (FB+AFake_iface.fk_fsize SAU_DS_FKC) -> fpA F R ->
    A_minvA.MemInvAo library hp AI (arm_ctxA F FB) R d s m c la lb er ->
    length sv=13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    dinv d -> arm_roomA d -> d_nbits d=0 -> AMalloc_iface.aresv_ok (ac_L F) resv ->
    SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX ->
    gz_roomSAU d -> DriverRuntimeKitA.kit m -> DriverCallerFrameA.at_arm F sv m ->
    forall path d' s' R' ms',
    AFpZone.fpk (ac_L F) R R' ->
    BuildModePathStartAU.at_call_for library F FB R' d d' s' m la lb er lo mid sv s7 s8 s9 s10 path ms' ->
    ImplA.implMDA R' (after_path (Some path) d') s'
      (fun r sx Rx ms => AFpZone.fpk (ac_L F) R Rx /\ arm_postSAU library hp AI F FB 35%N d m sv
        (wz (ac_gp F)) (wz RATP_A) r sx Rx ms) ms'.

  Lemma run_for (string:CurrentStringSiteA.cstr_siteSA_stmt resv library hp AI) (finish:finish_law) :
    supplied_for -> dispatch_for.
  Proof.
    intros success. unfold dispatch_for.
    intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
      ok stack block fp (c & mc) len df dk di room bits reserved -> -> frm cap gz kit.
    lazymatch type of df with
    | context[DriverCallerFrameA.at_arm _ _ _] => destruct df as [df [_ caller]];destruct gz as [gz absent]
    | _ => destruct kit as [kit [_ [_ caller]]]
    end.
    pose proof room as ((limit & space) & prog). pose proof cap as cap'.
    specialize (cap' ltac:(lia)).
    pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok block) as (site & _).
    destruct (proj1 (A_minvA.MemInvAc_iff library hp AI _ _ _ _ _ _) mc) as (la & lb & er & mo).
    pose proof (SA_A28_proof.cells_size_map_C8_28A sv) as saved. rewrite len in saved.
    eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 35%N d)).
    { intros. apply GzipModel.capped_step; [lia|exact cap']. }
    change (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 35%N) with
      (@DslMonad.bindD _ _ _ _ _ _ (CurrentStringSiteA.cstrSA resv 255%N) after_path).
    apply B.implMDA_prefix37. unfold arm_regsSAU.
    eapply GzipOpenPathAU.call_path; [exact (proj1 (proj2 (proj2 fp)))|].
    apply ExecF.evtF_done. unfold DslMonad.bindD. eapply ImplAKit.implMDA_bind.
    { eapply (string (arm_ctxA F FB) R 255%N d s m c la lb er (ac_s1 F)
        (frame FB lo mid sv)).
      all: try first [exact site|exact fp|exact mo|exact di|exact prog|exact limit|exact reserved|exact df|exact frm].
      all: first [ (split; apply N.leb_le; reflexivity)
                 | (cbn [cells_size csize]; rewrite !Nat2Z.inj_add, saved;
                    change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in stack; lia)
                 | (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in stack;
                    unfold CurrentStringSiteA.CSTR_STACK_SA, ARM_STACK_A; change (A_zallocA.ZALLOC_STACK_A) with 4160; lia)
                 | (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in stack; lia)
                 | (pose proof (proj1 ok) as align; unfold SAU_DS_FRAME in stack; Z.div_mod_to_equations; lia)
                 | (vm_compute; reflexivity) ]. }
    intros [path d'] s' R' ms' (fk & post). cbn [fst snd]. destruct path as [path|].
    { apply B.implMDA_prefix37. eapply ExecF.evtF_mono.
      - exact (BuildModePathStartAU.start_for library F FB R R' d d' s s' m c la lb er lo mid sv s7 s8 s9 s10 path ms'
          ok block fp mc dk fk post).
      - intros landed entered. exact (success F FB R d s m c lo mid sv la lb er s7 s8 s9 s10
          ok stack block fp mo len df dk di room bits reserved cap' gz kit caller path d' s' R' landed fk entered). }
    unfold CurrentStringSiteA.cstrSA_post in post. cbv beta iota zeta in post.
    destruct post as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 &
      FR' & fc' & m' & c' & la' & -> & frm' & mo' & df' & pr & di' & mf & h & t & blocks & handles & keep & -> & _).
    assert (mc' : MemInvAc library hp AI (arm_ctxA F FB) R' d' s' m' c').
    { apply A_minvA.MemInvAc_iff. eauto 8. }
    assert (dk' : dfkA FB m') by (exact (SAU_A54_cl.dfk_client54 library hp AI F FB R d s m m' c ok block mc dk pr)).
    assert (fp' : fpA (arm_ctxA F FB) R') by (exact (AFpZoneSAU.fpA_fpk_minvc AI library hp (arm_ctxA F FB) R R' R d s m c site mc fk fp)).
    pose proof (ArmLocalKitSA.arm_slot_numA FB block) as (base & top & img & shadow).
    assert (img0 : 0 <= AddrAUS.img_hi) by lia.
    assert (shigh : shadow_of FB+98 < 2^47).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (sr : ExecF.rng R' (shadow_of FB+96) 2).
    { exact (proj2 (ArmLocalKitSA.arm_slot_rngA library hp AI F FB R' d' s' m' c' 768 16 96 2
        ltac:(unfold ArmLocalKitSA.slot_okA, SAU_DS_LOC, SAU_DS_FKN; lia) fp' mc')). }
    pose proof mo' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _).
    assert (pc : ret_pc GzipOpenPathAU.call_pc = GzipOpenPathAU.call_pc) by (apply bv_eq;vm_compute;reflexivity).
    rewrite pc. apply ImplAKit.implMDA_ret. eapply GzipOpenPathAU.skip;
      [lia|lia|exact shigh|exact inv|exact (proj2 (proj2 dk'))|exact sr|exact (proj1 (proj2 (proj2 fp')))|].
    apply ExecF.evtF_done. apply (finish _ _ _ _ _ _ _ _ _ _ _ 0);
      try eassumption; try lia.
    - exists c'. exact mc'.
    - exists lo,mid. exact df'.
    - eapply ArmFrameKitSA.presFA_weakenSA;[|exact pr]. intros a w. now right.
  Qed.
  End Library.

  Definition supplied := supplied_for lr.
  Lemma operation : supplied -> DriverStackOperationA.at_dispatch resv 35%N.
  Proof. exact (run_for lr (StringOperationA.call resv) (@GzipFinishAU.post rc)). Qed.
End Open.
