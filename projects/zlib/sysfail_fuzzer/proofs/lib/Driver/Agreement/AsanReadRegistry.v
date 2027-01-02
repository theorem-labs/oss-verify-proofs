(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverReadSharedA DriverSegmentsA DriverReadRegistryA DriverCloseDepthA
  DriverScopedDispatchA DriverScopedOperationA DriverStackOperationA GzipInitializeA GzipInitNativeA MainRealizesA PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipWriterCompressionA GzipReadSharedServiceA GzipReadPendingSkipContractsA
  GzipUngetcInitializedA GzipUngetcPublicA GzipGetsCasesA GzipGetsRemainingCallA GzipReadOperationA DirectOperationA DeflateParamsOperationA
  PushStageA InflatePushStagedA InflatePushInputA InflatePushReadsA InflatePushCursorRunA StagedPushA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ModelEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require AsanMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrozenAgreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsCallerA DefHeaderDispatchA DefHeaderExtraFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateEntryA MutateModeA MutateSourceA MutateNumbersA MutateRequestA MutateAllocationA MutateRefusedA InflatePushKeepResumeA.
From OSSVerify.zlib.sysfail_fuzzer Require Statements.

Definition other_after_params := remove N.eq_dec 4%N DriverReadRegistryA.other_opcodes.

Section ReadService.
Context
    (reads:forall (rc:runConstT) resv,@GzipReadSharedServiceA.service_on rc resv DriverReadSharedA.depth
      (fun g n b=>(GzipReadSharedServiceA.static_needed g n b /\ ~GzipReadPendingSkipContractsA.pending g) \/ GzipReadSharedServiceA.stack_needed g n b))
    (ungetc:forall (rc:runConstT) resv,@GzipUngetcSiteA.call rc resv GzipUngetcInitializedA.pending)
    (gets:forall (rc:runConstT) resv d,GzipGetsCasesA.outside_loop d -> @GzipReadOperationA.at_input rc resv 43%N d)
    (direct:forall (rc:runConstT) resv d,DirectOperationA.needs_look d=true -> @DirectOperationA.on_input rc resv d).

Local Definition scoped_read_row (rc:runConstT) resv arm line :=
  @DriverReadSharedA.reached_with_gets rc resv
    (@GzipWriterCompressionA.remaining rc resv)
    (@GzipInitializeA.initialize rc resv (@GzipInitNativeA.initialize rc resv))
    (GzipReadSharedServiceA.pending_complete resv DriverReadSharedA.depth
      ltac:(unfold DriverReadSharedA.depth,DriverCloseDepthA.depth;lia) (reads rc resv))
    arm line (direct rc resv).

Local Definition gets_from_input (rc:runConstT) resv :=
  @DriverScopedOperationA.of_operation rc resv DriverGzipFrames.slots 43%N
    (DriverStackOperationA.at_dispatch_of resv 43%N (GzipGetsCasesA.remaining_loop resv (gets rc resv))).

Local Definition ungetc_from_site (rc:runConstT) resv :=
  @DriverScopedOperationA.of_operation rc resv DriverGzipFrames.slots 42%N
    (DriverStackOperationA.at_dispatch_of resv 42%N (GzipUngetcInitializedA.remaining_read resv (ungetc rc resv))).

Local Ltac from_driver :=
  refine (let main := MainRealizesA.main_realizes _ (@ModelEntryA.safe) (@ModelEntryA.room) in
    conj (FrozenAgreement.asan_agrees_from_main main) (AsanMain.halts_from_target_main main)).

Theorem asan_from_read_service
    (other:forall (rc:runConstT) resv k,In k DriverReadRegistryA.other_opcodes -> @DriverStackOperationA.at_dispatch rc resv k) :
  Statements.asan_agrees /\ Statements.asan_halts /\
  Statements.asan_halts_counting /\ Statements.asan_halts_any_exit.
Proof.
  from_driver. intros rc resv. apply (@DriverSegmentsA.driver_for rc resv DriverGzipFrames.slots).
  - apply DriverGzipFrames.empty.
  - apply (DriverGzipFrames.at_head resv AddrAS.d_sc_io).
  - apply DriverScopedDispatchA.frame. intros k valid. exact (scoped_read_row rc resv (ungetc_from_site rc resv) (gets_from_input rc resv) k valid (other rc resv k)).
Qed.

Local Theorem from_scoped_rows
    (line:forall (rc:runConstT) resv,@DriverScopedOperationA.at_dispatch rc resv DriverGzipFrames.slots 43%N)
    (pushback:forall (rc:runConstT) resv,@DriverScopedOperationA.at_dispatch rc resv DriverGzipFrames.slots 42%N)
    (params:forall (rc:runConstT) resv,@DeflateParamsOperationA.params_call rc resv)
    (other:forall (rc:runConstT) resv k,In k other_after_params -> @DriverStackOperationA.at_dispatch rc resv k) :
  Statements.asan_agrees /\ Statements.asan_halts /\
  Statements.asan_halts_counting /\ Statements.asan_halts_any_exit.
Proof.
  from_driver. intros rc resv. apply DriverSegmentsA.reached_blocks.
  - apply DeflateParamsOperationA.operation_4; [|exact (params rc resv)].
    exact (PinnedGzipCloseA.close resv (@GzipWriterCompressionA.remaining rc resv)
      (@GzipInitializeA.initialize rc resv (@GzipInitNativeA.initialize rc resv))).
  - intros k valid different. apply (scoped_read_row rc resv (pushback rc resv) (line rc resv) k valid). intro missing.
    apply other, in_in_remove; [exact different | exact missing].
Qed.
Definition asan_from_scoped_params_read pushback params other :=
  from_scoped_rows gets_from_input pushback params other.

Theorem asan_from_params_read_service
    (params:forall (rc:runConstT) resv,@DeflateParamsOperationA.params_call rc resv)
    (other:forall (rc:runConstT) resv k,In k other_after_params -> @DriverStackOperationA.at_dispatch rc resv k) :
  Statements.asan_agrees /\ Statements.asan_halts /\
  Statements.asan_halts_counting /\ Statements.asan_halts_any_exit.
Proof. exact (asan_from_scoped_params_read ungetc_from_site params other). Qed.
End ReadService.

Definition asan_from_reached_read_service reads ungetc gets
    (look:forall (rc:runConstT) resv d,@DirectOperationA.selected_read rc resv d) :=
  asan_from_read_service reads ungetc gets
    (fun rc resv d _ => @DirectOperationA.on_reached_input rc resv d (look rc resv d)).

Definition asan_from_reached_params_read_service reads ungetc gets
    (look:forall (rc:runConstT) resv d,@DirectOperationA.selected_read rc resv d) :=
  asan_from_params_read_service reads ungetc gets
    (fun rc resv d _ => @DirectOperationA.on_reached_input rc resv d (look rc resv d)).

Definition asan_from_staged_push_service reads ungetc gets look params
    (deflate:forall (rc:runConstT) resv,@PushStageA.read_capacity rc resv)
    (inflate:forall (rc:runConstT) resv,@InflatePushStagedA.remaining rc resv)
    (other:forall (rc:runConstT) resv k,In k (StagedPushA.remaining other_after_params) ->
      @DriverStackOperationA.at_dispatch rc resv k) :=
  asan_from_reached_params_read_service reads ungetc gets look params
    (fun rc resv=>@StagedPushA.rows rc resv other_after_params (deflate rc resv) (inflate rc resv) (other rc resv)).

Definition asan_from_staged_calls reads ungetc gets look :=
  asan_from_staged_push_service reads ungetc gets look (@DeflateParamsCallerA.params_call).

Local Theorem asan_with_pushback
    (reads:forall (rc:runConstT) resv,@GzipReadSharedServiceA.service_on rc resv DriverReadSharedA.depth
      (fun g n b=>(GzipReadSharedServiceA.static_needed g n b /\ ~GzipReadPendingSkipContractsA.pending g) \/ GzipReadSharedServiceA.stack_needed g n b))
    (ungetc:forall (rc:runConstT) resv,@DriverScopedOperationA.at_dispatch rc resv DriverGzipFrames.slots 42%N)
    (gets:forall (rc:runConstT) resv,@DriverScopedOperationA.at_dispatch rc resv DriverGzipFrames.slots 43%N)
    (direct:forall (rc:runConstT) resv d,DirectOperationA.needs_look d=true -> @DirectOperationA.on_input rc resv d)
    (header:forall (rc:runConstT) resv,@DefHeaderExtraFlagA.selected rc resv)
    (deflate:forall (rc:runConstT) resv,@PushStageA.read_capacity rc resv)
    (inflate:forall (rc:runConstT) resv,@InflatePushStagedA.remaining rc resv)
    (operation27:forall (rc:runConstT) resv,@DriverStackOperationA.at_dispatch rc resv 27%N) :
  Statements.asan_agrees /\ Statements.asan_halts /\
  Statements.asan_halts_counting /\ Statements.asan_halts_any_exit.
Proof.
  apply (from_scoped_rows reads
    direct
    gets
    ungetc (@DeflateParamsCallerA.params_call)).
  intros rc resv. eapply (StagedPushA.rows resv other_after_params (deflate rc resv) (inflate rc resv)).
  intros k member. change (8%N=k \/ 27%N=k \/ False) in member. destruct member as [<-|[<-|[]]].
  - exact (DefHeaderDispatchA.at_dispatch resv (header rc resv)).
  - exact (operation27 rc resv).
Qed.

Definition asan_from_scoped_calls depth fits reads ungetc gets look :=
  asan_with_pushback reads (fun rc resv=>@GzipUngetcPublicA.at_reached rc resv depth fits (ungetc rc resv)) gets
    (fun rc resv d _=>@DirectOperationA.on_reached_input rc resv d (look rc resv d)).

Definition asan_from_reached_calls depth fits reads ungetc
    (gets:forall (rc:runConstT) resv,@GzipGetsRemainingCallA.reached_call rc resv) :=
  asan_from_scoped_calls depth fits reads ungetc (fun rc resv=>@GzipGetsRemainingCallA.at_reached rc resv (gets rc resv)).

Definition asan_from_public_calls depth fits reads ungetc
    (gets:forall (rc:runConstT) resv,@GzipGetsRemainingCallA.call rc resv) look header deflate inflate operation27 :=
  asan_from_reached_calls depth fits reads ungetc
    (fun rc resv=>@GzipGetsRemainingCallA.reached_from_call rc resv (gets rc resv)) look header deflate inflate operation27.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LookStoppedA GzipGetsLayoutServiceA GzipFetchIndexedA MutateBufferModesA PushCompleteA DefHeaderCompleteA MutateGrantedA MutateCopiedA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLayoutSeekActionA GzipGetsLayoutDepthA GzipFetchResolvedA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcRemainingA GzipDirectPinnedCompleteA.

Local Lemma ungetc_fetch_depth : GzipFetchResolvedA.depth_ok GzipUngetcSeekActionA.child.
Proof. vm_compute;repeat split;congruence. Qed.

Local Definition read_calls : Prop :=
  ltac:(let contract := type of asan_with_pushback in
        lazymatch contract with _ -> ?calls => exact calls end).

Local Definition asan_from_remaining_rows (finish:read_calls)
    (fetch:forall (rc:runConstT) resv D, GzipFetchResolvedA.depth_ok D -> @GzipFetchIndexedA.specification rc resv D) :=
  let line_fetch rc resv := fetch rc resv GzipGetsLayoutServiceA.fetch_depth GzipGetsLayoutDepthA.depth in
  let close rc resv:=@PinnedGzipCloseA.close rc resv (@GzipWriterCompressionA.remaining rc resv)
    (@GzipInitializeA.initialize rc resv (@GzipInitNativeA.initialize rc resv)) in
  finish (fun rc resv=>@GzipUngetcRemainingA.operation rc resv (fetch rc resv GzipUngetcSeekActionA.child ungetc_fetch_depth))
    (fun rc resv=>@GzipGetsLayoutServiceA.operation rc resv (line_fetch rc resv) (@GzipGetsLayoutSeekActionA.complete rc resv (line_fetch rc resv)))
    (fun rc resv d _=>@GzipDirectPinnedCompleteA.on_input_complete rc resv d)
    (@DefHeaderCompleteA.selected)
    (fun rc resv=>@PushCompleteA.read_capacity rc resv (close rc resv))
    (fun rc resv=>@InflatePushInputA.stage_return rc resv
      (@InflatePushReadsA.through rc resv (@InflatePushCursorRunA.through rc resv
        (@InflatePushKeepResumeA.remaining rc resv (close rc resv)))))
    (fun rc resv=>@MutateEntryA.through rc resv (@MutateModeA.through rc resv
      (@MutateSourceA.through rc resv (@MutateNumbersA.through rc resv
        (@MutateRequestA.through rc resv (@MutateAllocationA.through rc resv
          (@MutateRefusedA.through rc resv (@MutateGrantedA.through rc resv (@MutateCopiedA.through rc resv (@MutateBufferModesA.complete rc resv (close rc resv))))))))))).

Definition asan_from_remaining_calls reads := asan_from_remaining_rows (asan_with_pushback reads).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchRegisteredA.

Definition asan_from_registered_fetch reads :=
  asan_from_remaining_calls reads (@GzipFetchRegisteredA.call).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadBlockRowsA GzipReadStaticCasesA.

Local Lemma static_read_calls
    (static:forall (rc:runConstT) resv,@GzipReadStaticCasesA.service rc resv DriverReadSharedA.depth)
    (byte:forall (rc:runConstT) resv,@DriverScopedOperationA.at_dispatch rc resv DriverGzipFrames.slots 41%N) :
  read_calls.
Proof.
  intros ungetc gets direct header deflate inflate operation27.
  refine (let main := MainRealizesA.main_realizes _ (@ModelEntryA.safe) (@ModelEntryA.room) in
    conj (FrozenAgreement.asan_agrees_from_main main) (AsanMain.halts_from_target_main main)).
  intros rc resv. pose (compress := @GzipWriterCompressionA.remaining rc resv).
  pose (initialize := @GzipInitializeA.initialize rc resv (@GzipInitNativeA.initialize rc resv)).
  apply DriverSegmentsA.reached_blocks.
  - apply DeflateParamsOperationA.operation_4;[exact (PinnedGzipCloseA.close resv compress initialize)|apply DeflateParamsCallerA.params_call].
  - destruct (GzipReadBlockRowsA.operations resv (static rc resv)) as [read fread].
    intros k valid different. apply (GzipReadBlockRowsA.reached_with_rows resv compress initialize
      read fread (byte rc resv) (ungetc rc resv) (gets rc resv) (direct rc resv) k valid).
    intros missing. eapply (StagedPushA.rows resv other_after_params (deflate rc resv) (inflate rc resv)).
    + intros j member. change (8%N=j \/ 27%N=j \/ False) in member. destruct member as [<-|[<-|[]]].
      * exact (DefHeaderDispatchA.at_dispatch resv (header rc resv)).
      * exact (operation27 rc resv).
    + apply in_in_remove; [exact different | exact missing].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcByteA.

Definition asan_from_static_reads static byte :=
  asan_from_remaining_rows
    (static_read_calls static (fun rc resv => @GzipGetcByteA.operation rc resv (byte rc resv))) (@GzipFetchRegisteredA.call).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadStaticEntryA GzipBulkReadServiceA GzipBulkReadByteServiceA.

Theorem asan_verified :
  Statements.asan_agrees /\ Statements.asan_halts /\
  Statements.asan_halts_counting /\ Statements.asan_halts_any_exit.
Proof.
  apply asan_from_static_reads.
  - intros rc resv g n mode cond width needed pending.
    eapply (GzipBulkReadStaticEntryA.read resv 49040 g n).
    + lia.
    + reflexivity.
    + vm_compute;congruence.
    + exact width.
    + apply GzipFetchRegisteredA.call;vm_compute;repeat split;congruence.
    + exact (GzipBulkReadServiceA.run resv g n width).
  - intros rc resv;exact (@GzipBulkReadByteServiceA.read rc resv (@GzipFetchRegisteredA.call rc resv)).
Qed.

Definition asan_agrees : Statements.asan_agrees := proj1 asan_verified.

Definition asan_halts : Statements.asan_halts := proj1 (proj2 asan_verified).

Definition asan_halts_counting : Statements.asan_halts_counting := proj1 (proj2 (proj2 asan_verified)).

Definition asan_halts_any_exit : Statements.asan_halts_any_exit := proj2 (proj2 (proj2 asan_verified)).
