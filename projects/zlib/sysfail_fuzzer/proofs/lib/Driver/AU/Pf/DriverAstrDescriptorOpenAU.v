(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorSelection FrameAlignment GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeDescriptorAU DescriptorModeEntryAU DescriptorEndsAU DescriptorOperationAU DescriptorMemoryAU
  DriverAstrOpenReleaseAU GzipPrintfPreservationAU DriverAstrRepAU DriverAstrSerializationFrameAU DriverAstrOperationsAU BufferContractAU.
Import ListNotations.
Local Open Scope Z_scope.
Module E := DescriptorEndsAU.
Module P := GzipPrintfPreservationAU.
Local Notation weak := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).

Section Descriptor.
Context {rc:runConstT} (resv:list (Z*Z)).

Local Lemma outside_prefix F fb :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> ABase.ablk fb (fb+1024) ->
  disjoint_from (DescriptorMemoryAU.windows F fb) AddrAUS.d_sc_astr 40001.
Proof.
  intros ok stack block. pose proof (P.slot_bounds fb block) as [_ shadow].
  pose proof ok as (_ & low & deep & _). pose proof (@ATOP_lo rc) as top.
  assert (vm:AddrAUS.img_hi<=V_A F) by (unfold actx_okA in ok;tauto).
  assert (img:P.end_address<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (floor:P.end_address<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  unfold DescriptorMemoryAU.windows,DescriptorMemoryAU.operands.
  cbn [disjoint_from fst snd]. unfold ARM_STACK_A,SAU_DS_FRAME,P.end_address in *.
  repeat split;try exact I;left;lia.
Qed.

Definition on_input (d:DS) : Prop :=
  ltac:(let T:=eval hnf in (DriverAstrOperationsAU.at_dispatch resv 36%N) in
    lazymatch T with forall F fb R dx,@?rest F fb R dx => exact (forall F fb R,rest F fb R d) end).

Definition supplied : Prop :=
  ltac:(let T := eval unfold DescriptorModeEntryAU.supplied in (DescriptorModeEntryAU.supplied resv) in
        let wrapped := eval pattern weak in T in
        lazymatch wrapped with ?body _ => exact (body DriverAstrRepAU.rep) end).

Local Lemma run d : (DescriptorSelection.missing d=false -> supplied) -> on_input d.
Proof.
  intros success F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok stack block fp (c & state) len (frame & _ & caller)
    fake inv room bits reserve -> -> frm cap (gzip & guard) kit.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) state) as [old buffer].
  destruct (proj1 (A_minvA.MemInvAc_iff weak HP AI _ _ _ _ _ _) old) as (la & lbl & err & named).
  assert (active:A_minvA.MemInvAo DriverAstrRepAU.rep HP AI (arm_ctxA F FB) R d s m c la lbl err).
  { apply DriverAstrSerializationFrameAU.opened. exact (conj named buffer). }
  pose proof (FrameAlignment.AU.arm_frame_aligned _ _ F FB R d s m c old) as aligned.
  pose proof (cap ltac:(lia)) as size.
  assert (ctx:E.context resv F FB R d s m c lo mid sv la lbl err) by (constructor;eassumption).
  eapply (BufferContractAU.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 36%N d));
    [intros;apply GzipModel.capped_step;[lia|exact size]|].
  set (Q:=fun ms=>ImplA.implMDA R (E.action resv d) s
    (fun r st rng out=>AFpZone.fpk (ac_L F) R rng /\ arm_postSAU DriverAstrRepAU.rep HP AI F FB 36%N d m sv
      (wz (ac_gp F)) (wz RATP_A) r st rng out) ms).
  apply BufferContractAU.implMDA_prefix37.
  eapply (DescriptorOperationAU.run resv F FB R d s m c lo mid sv la lbl err ctx Q);[split|exact frm].
  - intros src fd mx q rx b0 b1 b2 v0 v1 v2 v3 v4 v5 v6 v7 j7 j8 j9 j10 z3 z4 z5 z6 frx fx
      [pc_range [tracked shade]] src_ok signed form decoded.
    unfold arm_regsSAU. eapply BuildModeDescriptorAU.call; [exact (proj1 (proj2 (proj2 fp)))|].
    apply ExecF.evtF_done. unfold Q. rewrite decoded.
    pose proof (DescriptorSelection.reaches_mode resv d (sd_pc d q) s src fd decoded) as selected.
    eapply (success selected); eassumption.
  - intros mx q rx b0 b1 b2 v0 v1 v2 v3 v4 v5 v6 v7 j6 j7 j8 j9 j10 z3 z4 z5 z6 frx fx live form decoded.
    destruct (E.capture resv F FB R d s m c lo mid sv la lbl err ctx mx q live)
      as (buf & current & slot & kept & valid & motion).
    destruct live as (_ & [_ _ writes mono] & _).
    assert (buffer_x:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU mx)
      by (eapply P.outside_writes;[exact writes|exact mono|apply outside_prefix;assumption|exact buffer]).
    unfold Q. rewrite decoded. apply ExecF.evtF_done,ImplAKit.implMDA_ret.
    eapply (DriverAstrOpenReleaseAU.exit_arm true F FB R R d m (sd_pc d q) s mx (set_pc c q) sv [CB 16 buf] 0 2);
      first [eassumption|reflexivity|apply AFpZone.fpk_refl|apply DriverAstrRepAU.slot;exact (conj slot buffer_x)|lia].
Qed.

Theorem missing d : DescriptorSelection.missing d=true -> on_input d.
Proof. intros absent. apply run. intros selected; congruence. Qed.

Theorem operation : supplied -> DriverAstrOperationsAU.at_dispatch resv 36%N.
Proof. intros success F FB R d. exact (run d (fun _ => success) F FB R). Qed.

Theorem remaining (opened:forall d,DescriptorSelection.missing d=false -> on_input d) :
  DriverAstrOperationsAU.at_dispatch resv 36%N.
Proof.
  intros F fb R d. destruct (DescriptorSelection.missing d) eqn:table.
  - exact (missing d table F fb R).
  - exact (opened d table F fb R).
Qed.
End Descriptor.
