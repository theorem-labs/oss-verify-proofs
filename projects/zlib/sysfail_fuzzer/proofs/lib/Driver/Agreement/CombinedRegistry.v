(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverRemaining DriverGzipFrames OperationRegistry DeflateBlockModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrRegistryAU DriverAstrSegmentsAU
  DriverAstrReadAU DriverAstrGetsAU DriverAstrDirectAU DriverAstrScopedOperationAU
  DriverAstrStagedPushAU DriverAstrPushStageAU DriverAstrInflatePushStagedAU DriverAstrInflatePushInputAU
  DriverAstrInflatePushReadsAU DriverAstrInflatePushCursorRunAU DriverAstrUngetcPublicAU
  DriverAstrDeflateParamsAU DriverAstrDefHeaderDispatchAU DriverAstrDefHeaderExtraFlagAU
  DriverAstrGetcReadAU DriverAstrFreadReadAU GzipGetcInvokeAU GzipGetcRegistrationAU GzipReadOuterPublicAU GzipReadBufferCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require MainRealizesA DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require ModelEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require CombinedMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrozenAgreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateEntryAU MutateModeAU MutateSourceAU MutateNumbersAU MutateRequestAU MutateAllocationAU MutateRefusedAU DriverAstrInflatePushKeepResumeAU DriverAstrTeardownAU.
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
Import ListNotations.

Local Notation combined_statements :=
  (Statements.asan_ubsan_agrees /\ Statements.asan_ubsan_halts /\
   Statements.asan_ubsan_halts_counting /\ Statements.asan_ubsan_halts_any_exit).

Theorem asan_ubsan_from_registry
    (remaining : forall (rc : runConstT) resv, @DriverAstrRegistryAU.remaining rc resv) : combined_statements.
Proof.
  pose proof (MainRealizesA.main_realizes
    (fun rc resv => @DriverAstrSegmentsAU.driver rc resv (remaining rc resv))
    (@ModelEntryA.safe)
    (@ModelEntryA.room)) as main.
  exact (conj (FrozenAgreement.asan_ubsan_agrees_from_main main) (CombinedMain.halts_from_target_main main)).
Qed.

Corollary asan_ubsan_from_operations
    (run : forall (rc : runConstT) resv k, In k DriverRemaining.opcodes ->
      @DriverAstrOperationsAU.at_dispatch rc resv k) : combined_statements.
Proof.
  apply asan_ubsan_from_registry. intros rc resv. apply DriverRemaining.remaining;[reflexivity|apply run].
Qed.

Local Notation read_opcodes := [39;43;55]%N.
Definition other_opcodes : list N :=
  filter (fun k => if in_dec N.eq_dec k read_opcodes then false else true) DriverRemaining.opcodes.

Local Notation reads := (forall (rc : runConstT) resv d, DriverAstrReadAU.positive_read d ->
  @DriverAstrReadAU.on_input rc resv d).
Local Notation looks := (forall (rc : runConstT) resv d, DriverAstrDirectAU.needs_look d = true ->
  @DriverAstrDirectAU.on_input rc resv d).
Local Notation others := (forall (rc : runConstT) resv k, In k other_opcodes ->
  @DriverAstrOperationsAU.at_dispatch rc resv k).

Theorem asan_ubsan_from_buffered_read_cases (read:reads)
    (gets:forall (rc : runConstT) resv d, GzipGetsCases.remaining d -> @DriverAstrGetsAU.on_input rc resv d)
    (direct:looks) (other:others) :
  combined_statements.
Proof.
  apply asan_ubsan_from_operations. intros rc resv k unregistered.
  destruct (in_dec N.eq_dec k read_opcodes) as [checked | outside] eqn:member.
  - destruct checked as [<-|[<-|[<-|[]]]].
    + apply DriverAstrReadAU.remaining_read, read.
    + apply DriverAstrGetsAU.remaining_buffered, gets.
    + apply DriverAstrDirectAU.remaining, direct.
  - apply other, filter_In. split; [exact unregistered|]. now rewrite member.
Qed.

Corollary asan_ubsan_from_read_cases (read:reads)
    (gets:forall (rc : runConstT) resv d, DriverAstrGetsAU.selected_read d -> ~ GzipGetsCases.one d ->
      @DriverAstrGetsAU.on_input rc resv d)
    (direct:looks) (other:others) : combined_statements.
Proof.
  apply asan_ubsan_from_buffered_read_cases;try assumption.
  intros rc resv d rest. apply gets.
  - destruct rest as (i & e & g & found & payload & size & allowed & _).
    exists i,e,g;split;[exact found|]. split;[exact payload|]. split;[|exact allowed].
    intros zero. apply size. now rewrite zero.
  - exact (proj1 (proj2 (GzipGetsCases.disjoint d rest))).
Qed.

Local Notation reached_opcodes := [4;39;40;41;43;55]%N.
Definition other_service_opcodes : list N :=
  filter (fun k => if in_dec N.eq_dec k reached_opcodes then false else true) DriverRemaining.opcodes.
Definition read_depth : Z := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth-112)%Z.



Inductive read_request : gzst -> Z -> Z -> Prop :=
| static_request g n : (0<n<=32768)%Z -> DriverAstrReadAU.needs_read g -> GzipGetcInvokeAU.conditions g ->
    read_request (GzipGetcRegistrationAU.read_handle g) n AddrAUS.d_sc_io
| byte_request g fb : gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g -> GzipGetcRegistrationAU.request g ->
    (0<fb)%Z -> (fb mod 64=0)%Z -> read_request g 1%Z (fb+32)%Z.

Definition shared_read {rc:runConstT} resv := forall g n p b,read_request g n b ->
  GzipReadBufferCallAU.read_at resv read_depth g n p b.

Lemma shared_read_from_public {rc:runConstT} resv : GzipGetcInvokeAU.specification resv read_depth -> shared_read resv.
Proof. intros read g n p b _. now apply GzipReadBufferCallAU.from_public. Qed.

Local Definition read_rows {rc:runConstT} resv :=
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 39%N /\
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N /\
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N.

Local Lemma shared_rows {rc:runConstT} resv (read:shared_read resv) : read_rows resv.
Proof.
  assert (static:forall n,(0<n<=32768)%Z -> GzipReadOuterPublicAU.reads_at resv read_depth n).
  { intros n width g active conditions p. exact (read _ n p _ (static_request g n width active conditions)). }
  split;[|split].
  - apply (GzipReadOuterPublicAU.from_pinned resv (read_depth+80)%Z).
    + unfold read_depth,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
    + vm_compute;congruence.
    + now replace (read_depth+80-80)%Z with read_depth by lia.
  - apply (DriverAstrFreadReadAU.from_pinned resv (read_depth+64)%Z).
    + unfold read_depth,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
    + vm_compute;congruence.
    + now replace (read_depth+64-64)%Z with read_depth by lia.
  - apply (DriverAstrGetcReadAU.from_buffer resv read_depth).
    + unfold read_depth,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
    + intros g p fb mode conditions request positive aligned.
        exact (read g 1%Z p _ (byte_request g fb mode conditions request positive aligned)).
Qed.

Local Lemma reached_rows {rc:runConstT} resv
    (rows:read_rows resv)
    (gets:DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 43%N)
    (direct:DriverAstrOperationsAU.at_dispatch resv 55%N)
    (other:forall k,In k other_service_opcodes -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots k) :
  forall k,(k<59)%N -> k<>4%N -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots k.
Proof.
  pose (op:=DriverAstrOperationsAU.at_dispatch resv).
  pose (scoped:=DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots).
  pose (accept:=DriverAstrScopedOperationAU.of_operation resv DriverGzipFrames.slots).
  pose (except_params:=fun k=>k<>4%N -> scoped k).
  pose (entries:=map (fun e:OperationRegistry.entry op =>
    @existT N except_params (projT1 e) (fun _=>accept _ (projT2 e))) (DriverAstrRegistryAU.checked resv)).
  apply (OperationRegistry.complete except_params entries),DriverRemaining.remaining;[reflexivity|].
  destruct rows as (read & fread & byte).
  intros k missing different. destruct (in_dec N.eq_dec k reached_opcodes) as [known|outside] eqn:member.
  - destruct known as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
    + contradiction.
    + exact read.
    + exact fread.
    + exact byte.
    + exact gets.
    + apply accept,direct.
  - apply other,filter_In. split;[exact missing|now rewrite member].
Qed.

Local Definition reached_operations {rc:runConstT} resv (read:shared_read resv) :=
  reached_rows resv (shared_rows resv read).

Theorem asan_ubsan_from_read_service
    (read:forall (rc:runConstT) resv,@shared_read rc resv)
    (params:forall (rc:runConstT) resv,@DriverAstrScopedOperationAU.at_dispatch rc resv DeflateBlockModel.blocks 4%N)
    (gets:forall (rc:runConstT) resv d,GzipGetsCases.remaining d -> @DriverAstrGetsAU.on_input rc resv d)
    (direct:forall (rc:runConstT) resv d,@DriverAstrDirectAU.selected_read rc resv d)
    (other:forall (rc:runConstT) resv k,In k other_service_opcodes -> @DriverAstrOperationsAU.at_dispatch rc resv k) :
  combined_statements.
Proof.
  refine (let main:=MainRealizesA.main_realizes _ (@ModelEntryA.safe) (@ModelEntryA.room) in
    conj (FrozenAgreement.asan_ubsan_agrees_from_main main) (CombinedMain.halts_from_target_main main)).
  intros rc resv. apply DriverAstrSegmentsAU.reached_blocks;[apply params|].
  apply (reached_operations resv (read rc resv)
    (@DriverAstrScopedOperationAU.of_operation rc resv DriverGzipFrames.slots 43%N
      (@DriverAstrGetsAU.remaining_buffered rc resv (gets rc resv))) (@DriverAstrDirectAU.from_reached rc resv (direct rc resv))).
  intros k missing. apply DriverAstrScopedOperationAU.of_operation,other,missing.
Qed.

Definition other_call_opcodes := DriverAstrStagedPushAU.remaining (remove N.eq_dec 42%N other_service_opcodes).



Local Theorem from_staged_read_rows
    (rows:forall (rc:runConstT) resv,@read_rows rc resv)
    (params:forall (rc:runConstT) resv,@DriverAstrScopedOperationAU.at_dispatch rc resv DeflateBlockModel.blocks 4%N)
    (ungetc:forall (rc:runConstT) resv,@DriverAstrScopedOperationAU.at_dispatch rc resv DriverGzipFrames.slots 42%N)
    (gets:forall (rc:runConstT) resv,@DriverAstrScopedOperationAU.at_dispatch rc resv DriverGzipFrames.slots 43%N)
    (direct:forall (rc:runConstT) resv,@DriverAstrOperationsAU.at_dispatch rc resv 55%N)
    (deflate:forall (rc:runConstT) resv,@DriverAstrPushStageAU.read_capacity rc resv)
    (inflate:forall (rc:runConstT) resv,@DriverAstrInflatePushStagedAU.remaining rc resv)
    (other:forall (rc:runConstT) resv k,In k other_call_opcodes -> @DriverAstrOperationsAU.at_dispatch rc resv k) :
  combined_statements.
Proof.
  refine (let main:=MainRealizesA.main_realizes _ (@ModelEntryA.safe) (@ModelEntryA.room) in
    conj (FrozenAgreement.asan_ubsan_agrees_from_main main) (CombinedMain.halts_from_target_main main)).
  intros rc resv. apply DriverAstrSegmentsAU.reached_blocks;[apply params|].
  apply (reached_rows resv (rows rc resv) (gets rc resv) (direct rc resv)).
  intros k pending. destruct (N.eq_dec k 42) as [->|different].
  - exact (ungetc rc resv).
  - apply DriverAstrScopedOperationAU.of_operation.
    eapply (DriverAstrStagedPushAU.rows resv (remove N.eq_dec 42%N other_service_opcodes)
      (deflate rc resv) (inflate rc resv) (other rc resv)).
    apply in_in_remove;[exact different|exact pending].
Qed.

Local Definition from_staged_rows read :=
  from_staged_read_rows (fun rc resv => @shared_rows rc resv (read rc resv)).

Definition asan_ubsan_from_staged_calls depth
    (fits:(0<depth<=ArmStmtSAU.ARM_STACK_A-SAUSpFrame.SAU_DS_FRAME)%Z) read params
    (ungetc:forall (rc:runConstT) resv,@DriverAstrUngetcPublicAU.published rc resv depth)
    gets direct deflate inflate other :=
  from_staged_rows read params
    (fun rc resv=>@DriverAstrUngetcPublicAU.at_reached rc resv depth fits (ungetc rc resv))
    (fun rc resv=>@DriverAstrScopedOperationAU.of_operation rc resv DriverGzipFrames.slots 43%N
      (@DriverAstrGetsAU.remaining_buffered rc resv (gets rc resv)))
    (fun rc resv=>@DriverAstrDirectAU.from_reached rc resv (direct rc resv)) deflate inflate other.

Local Theorem from_scoped_read_rows
    (rows:forall (rc:runConstT) resv,@read_rows rc resv)
    (params:forall (rc:runConstT) resv,@DriverAstrDeflateParamsAU.selected rc resv)
    (ungetc:forall (rc:runConstT) resv,@DriverAstrScopedOperationAU.at_dispatch rc resv DriverGzipFrames.slots 42%N)
    (gets:forall (rc:runConstT) resv,@DriverAstrScopedOperationAU.at_dispatch rc resv DriverGzipFrames.slots 43%N)
    (direct:forall (rc:runConstT) resv,@DriverAstrOperationsAU.at_dispatch rc resv 55%N)
    (deflate:forall (rc:runConstT) resv,@DriverAstrPushStageAU.read_capacity rc resv)
    (inflate:forall (rc:runConstT) resv,@DriverAstrInflatePushStagedAU.remaining rc resv)
    (header:forall (rc:runConstT) resv,@DriverAstrDefHeaderExtraFlagAU.selected rc resv)
    (operation27:forall (rc:runConstT) resv,@DriverAstrOperationsAU.at_dispatch rc resv 27%N) :
  combined_statements.
Proof.
  apply (from_staged_read_rows rows
    (fun rc resv=>@DriverAstrDeflateParamsAU.operation rc resv (params rc resv))
    ungetc gets direct deflate inflate).
  intros rc resv k member. change (8%N=k \/ 27%N=k \/ False) in member.
  destruct member as [<-|[<-|[]]].
  - exact (DriverAstrDefHeaderDispatchAU.at_dispatch resv (header rc resv)).
  - exact (operation27 rc resv).
Qed.

Local Definition from_scoped_calls read :=
  from_scoped_read_rows (fun rc resv => @shared_rows rc resv (read rc resv)).

Definition asan_ubsan_from_reached_calls depth fits read params ungetc gets direct :=
  from_scoped_calls read params
    (fun rc resv=>@DriverAstrUngetcPublicAU.at_reached_call rc resv depth fits (ungetc rc resv))
    (fun rc resv=>@DriverAstrGetsAU.from_reached_call rc resv (gets rc resv))
    (fun rc resv=>@DriverAstrDirectAU.from_reached rc resv (direct rc resv)).

Definition asan_ubsan_from_public_calls depth fits read params
    (ungetc:forall (rc:runConstT) resv,@DriverAstrUngetcPublicAU.published rc resv depth)
    gets direct deflate inflate header operation27 :=
  asan_ubsan_from_reached_calls depth fits read params
    (fun rc resv=>@DriverAstrUngetcPublicAU.reached_from_published rc resv depth (ungetc rc resv))
    (fun rc resv=>@DriverAstrGetsAU.reached_from_pending rc resv (gets rc resv)) direct deflate inflate header operation27.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsSelectedAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookStoppedAU DriverAstrPushCompleteAU DriverAstrDefHeaderCompleteAU MutateGrantedAU MutateCopiedAU MutateBufferModesAU GzipFetchIndexedAU GzipGetsLayoutServiceAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsLayoutSeekActionAU GzipGetsLayoutDepthAU GzipFetchResolvedAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcRemainingAU GzipDirectPinnedCompleteAU.

Local Lemma ungetc_fetch_depth : GzipFetchResolvedAU.depth_ok (GzipUngetcSeekActionAU.child-144)%Z.
Proof. vm_compute;repeat split;congruence. Qed.

Local Definition asan_ubsan_from_remaining_rows rows
    (fetch:forall (rc:runConstT) resv D, GzipFetchResolvedAU.depth_ok D -> @GzipFetchIndexedAU.specification rc resv D) :=
  let line_fetch rc resv := fetch rc resv GzipGetsLayoutSeekActionAU.fetch_depth GzipGetsLayoutDepthAU.depth in
  from_scoped_read_rows rows (@DriverAstrDeflateParamsSelectedAU.selected)
    (fun rc resv=>@GzipUngetcRemainingAU.operation rc resv (fetch rc resv (GzipUngetcSeekActionAU.child-144)%Z ungetc_fetch_depth))
    (fun rc resv=>@GzipGetsLayoutSeekActionAU.complete rc resv (line_fetch rc resv))
    (@GzipDirectPinnedCompleteAU.operation)
    (fun rc resv=>@DriverAstrPushCompleteAU.read_capacity rc resv (@DriverAstrTeardownAU.close rc resv))
    (fun rc resv=>@DriverAstrInflatePushInputAU.stage_return rc resv
      (@DriverAstrInflatePushReadsAU.through rc resv (@DriverAstrInflatePushCursorRunAU.through rc resv
        (@DriverAstrInflatePushKeepResumeAU.remaining rc resv (@DriverAstrTeardownAU.close rc resv)))))
    (@DriverAstrDefHeaderCompleteAU.selected)
    (fun rc resv=>@MutateEntryAU.through rc resv (@MutateModeAU.through rc resv
      (@MutateSourceAU.through rc resv (@MutateNumbersAU.through rc resv
        (@MutateRequestAU.through rc resv (@MutateAllocationAU.through rc resv
          (@MutateRefusedAU.through rc resv (@MutateGrantedAU.through rc resv (@MutateCopiedAU.through rc resv (@MutateBufferModesAU.complete rc resv (@DriverAstrTeardownAU.close rc resv))))))))))).

Definition asan_ubsan_from_remaining_calls read :=
  asan_ubsan_from_remaining_rows (fun rc resv => @shared_rows rc resv (read rc resv)).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchRegisteredAU.

Definition asan_ubsan_from_registered_fetch read :=
  asan_ubsan_from_remaining_calls read (@GzipFetchRegisteredAU.call).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadLayoutOuterPublicAU DriverAstrFreadLayoutAU.

Local Lemma static_read_rows {rc:runConstT} resv
    (static:forall n,(0<n<=32768)%Z -> GzipReadLayoutOuterPublicAU.reads_at resv read_depth n)
    (byte:DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N) :
  read_rows resv.
Proof.
  split;[|split;[|exact byte]].
  - apply (GzipReadLayoutOuterPublicAU.from_pinned resv (read_depth+80)%Z).
    + unfold read_depth,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
    + vm_compute;congruence.
    + now replace (read_depth+80-80)%Z with read_depth by lia.
  - apply (DriverAstrFreadLayoutAU.from_pinned resv (read_depth+64)%Z).
    + unfold read_depth,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
    + vm_compute;congruence.
    + now replace (read_depth+64-64)%Z with read_depth by lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcByteAU.

Definition asan_ubsan_from_static_reads static byte :=
  asan_ubsan_from_remaining_rows
    (fun rc resv => @static_read_rows rc resv (static rc resv) (@GzipGetcByteAU.operation rc resv (byte rc resv)))
    (@GzipFetchRegisteredAU.call).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadStaticEntryAU GzipBulkReadServiceAU GzipBulkReadByteServiceAU.

Theorem asan_ubsan_verified :
  Statements.asan_ubsan_agrees /\ Statements.asan_ubsan_halts /\
  Statements.asan_ubsan_halts_counting /\ Statements.asan_ubsan_halts_any_exit.
Proof.
  apply asan_ubsan_from_static_reads.
  - intros rc resv n width g needed cond.
    eapply (GzipBulkReadStaticEntryAU.read resv 49040 (GzipGetcRegistrationAU.read_handle g) n).
    + lia.
    + reflexivity.
    + vm_compute;congruence.
    + exact width.
    + apply GzipFetchRegisteredAU.call;vm_compute;repeat split;congruence.
    + exact (GzipBulkReadServiceAU.run resv (GzipGetcRegistrationAU.read_handle g) n width).
  - intros rc resv;exact (@GzipBulkReadByteServiceAU.read rc resv (@GzipFetchRegisteredAU.call rc resv)).
Qed.

Definition asan_ubsan_agrees : Statements.asan_ubsan_agrees := proj1 asan_ubsan_verified.

Definition asan_ubsan_halts : Statements.asan_ubsan_halts := proj1 (proj2 asan_ubsan_verified).

Definition asan_ubsan_halts_counting : Statements.asan_ubsan_halts_counting := proj1 (proj2 (proj2 asan_ubsan_verified)).

Definition asan_ubsan_halts_any_exit : Statements.asan_ubsan_halts_any_exit := proj2 (proj2 (proj2 asan_ubsan_verified)).
