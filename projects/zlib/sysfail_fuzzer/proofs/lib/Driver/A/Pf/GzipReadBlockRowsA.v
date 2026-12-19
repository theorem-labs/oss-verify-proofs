(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA DriverStackOperationA DriverScopedOperationA DriverRegistryA DriverReadRegistryA PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSharedServiceA GzipReadOuterSiteA GzipReadSiteA
  GzipReadOperationA GzipReadWrongModeA GzipReadFileLoopCasesA SA_A39_model GzipReadStaticCallA
  GzipFreadBufferedSiteA GzipFreadSiteA GzipFreadOperationA GzipFreadDriverA GzipFreadRequestsA
  GzipGetcRegistrationA GzipGetcInvokeA GzipGetcCallerA GzipGetcOperationA GzipReadCallFrameA
  GzipUngetcInitializedA GzipGetsCasesA DirectOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames DriverRemaining OperationRegistry.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverReadSharedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticCasesA GzipFreadLayoutSiteA GzipReadLayoutOuterSiteA.
Local Notation depth := DriverReadSharedA.depth.
Local Notation valid := DriverReadSharedA.valid.
Section Registry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation op := (DriverStackOperationA.at_dispatch resv).
Local Ltac stack_bound := unfold DriverReadSharedA.depth,DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA,ARM_STACK_A,SA_DS_FRAME;lia.

Lemma fread_selected (read:GzipReadStaticCasesA.service resv depth) : GzipFreadOperationA.with_scope resv valid.
Proof.
  apply GzipFreadBufferedSiteA.remaining_scoped. unfold GzipFreadDriverA.callee_when. intros until fc.
  intros ok stack block fp len mem frame fake inv src form (runtime & slot & active & outside) shape spills.
  pose proof active as (mode & live & work).
  assert (guard:gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g).
  { intro idle. destruct (GzReadM.gz_serious g) eqn:serious;[|now left]. right.
    destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
    pose proof (GzipReadCallFrameA.have_range g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as have.
    assert (gz_have g<>0) by (intro zero;apply live;exact (conj serious (conj idle zero))). lia. }
  eapply (GzipFreadLayoutSiteA.read_selected resv (depth+64) ltac:(stack_bound));try eassumption.
  destruct overflow.
  - right. split;[exact runtime|]. split;[exact mode|]. split;[stack_bound|]. split;[exact guard|].
    destruct shape as [-> ->];apply Z.leb_le;reflexivity.
  - destruct shape as (sw & iw & width). left. split;[exact runtime|]. split;[exact mode|].
    split;[exact sw|]. split;[exact iw|]. split;[exact (slot mode live)|].
    replace (depth+64-64) with depth by lia.
    pose proof (GzipReadStaticCasesA.normalized resv depth ltac:(stack_bound) read g (size*items) mode live (slot mode live) ltac:(nia)) as child.
    unfold GzipGetcRegistrationA.read_handle in child. destruct (Z.eqb_spec (gz_again g) 0) as [idle|retry].
    + left. split;[destruct work;[contradiction|assumption]|]. exact (conj idle (conj (guard idle) child)).
    + right. split;[exact retry|]. split;[stack_bound|intros _;exact child].
Qed.

Local Ltac enter_row :=
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
Theorem operations (read:GzipReadStaticCasesA.service resv depth) :
  DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 39%N /\
  DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  split.
  - apply DriverReadSharedA.at_reached. enter_row. destruct gzip as [gzip slots].
    assert (arm:GzipReadOperationA.on_input resv d).
    { apply (GzipReadLayoutOuterSiteA.on_selected resv (depth+80) d);[stack_bound|stack_bound|exact slots|].
      unfold GzipReadSiteA.accesses. destruct (GzRdArmsS.gz_of (SA_A39_model.rd39_w d)) as [[[i e] g]|];[|exact I].
      replace (depth+80-80) with depth by lia. intros mode accepted conditions.
      apply (GzipReadStaticCasesA.normalized resv depth ltac:(stack_bound) read);[exact mode|exact accepted|exact conditions|apply GzipReadSiteA.request_bound]. }
    eapply arm;first [eassumption|exact (proj1 kit)].
  - apply DriverReadSharedA.at_reached. enter_row. destruct gzip as [gzip slots].
    eapply (fread_selected read);first [eassumption|exact (proj1 kit)|idtac].
    split;[exact gzip|]. intros i g _ payload. exact (slots i g payload).
Qed.

Theorem reached_with_rows (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv)
    (rd:DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 39%N)
    (fr:DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 40%N)
    (gc:DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 41%N)
    (ungetc:DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 42%N)
    (gets:DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 43%N)
    (direct:forall d,DirectOperationA.needs_look d=true -> DirectOperationA.on_input resv d) :
  forall k, (k<59)%N -> (In k DriverReadRegistryA.other_opcodes -> op k) ->
    DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots k.
Proof.
  set (scoped:=DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots).
  pose (row:=fun k => (In k DriverReadRegistryA.other_opcodes -> op k) -> scoped k).
  pose (accept:=DriverScopedOperationA.of_operation resv DriverGzipFrames.slots).
  pose (entries:=List.map (fun entry:OperationRegistry.entry op =>
    @existT N row (projT1 entry) (fun _=>accept _ (projT2 entry))) (DriverRegistryA.checked resv compress initialize)).
  apply (OperationRegistry.complete row entries),DriverRemaining.asan_remaining;[reflexivity|].
  intros k missing fallback. apply (DriverReadRegistryA.missing_with_gets resv scoped accept);try assumption.
  apply DriverStackOperationA.at_dispatch_of. exact (DirectOperationA.remaining resv direct).
Qed.

End Registry.
