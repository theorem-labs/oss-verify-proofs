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
Definition depth := DriverCloseDepthA.depth-112.
Definition valid g := gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious 0 g -> GzipGetcInvokeA.conditions g.
Definition selected (hs:list (DslState.handle zobj)) := forall i g,
  DslState.h_p (DslBytes.nthN i hs DslState.h_empty)=Some (ZO_gz g) -> valid g.

Lemma selected_from_model hs : GzipGetcRegistrationA.model_table hs -> selected hs.
Proof. intros table i g payload mode _. exact (GzipGetcRegistrationA.read_of_model hs i g table payload mode). Qed.



Definition at_entry {rc:runConstT} (resv:list (Z*Z)) (k:N) : Prop.
Proof.
  let arm:=eval hnf in (DriverStackOperationA.at_dispatch resv k) in
  lazymatch arm with forall (F:?tf) (FB:?tb) (R:?tr) (d:?td), @?rest F FB R d =>
    refine (forall (F:tf) (FB:tb) (R:tr) (d:td), _);
    let rec pre term :=
      let head:=eval cbv beta in term in
      lazymatch head with
      | forall x:?ty, @?body x =>
         let arg:=fresh "arg" in refine (forall arg:ty,_);pre constr:(body arg)
      | _ => exact (selected (d_h d))
      end in
    let body:=eval cbv beta in (rest F FB R d) in pre body
  end.
Defined.
Definition entry_invariant {rc:runConstT} resv :=
  forall k, (39<=k<=41)%N -> at_entry resv k.

Section Registry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation op := (DriverStackOperationA.at_dispatch resv).
Local Ltac stack_bound := unfold depth,DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA,ARM_STACK_A,SA_DS_FRAME;lia.

Lemma normalized (read:GzipReadSharedServiceA.service resv depth) g n : gz_mode g=GZ_READ ->
  ~GzipReadWrongModeA.serious n g -> 0<=n<=32768 ->
  GzipReadStaticCallA.at_handle_pinned resv depth (GzipGetcRegistrationA.read_handle g) n.
Proof.
  intros mode accepted width. apply (GzipReadSharedServiceA.static resv depth read);[stack_bound| |exact width|].
  - unfold GzipGetcRegistrationA.read_handle. destruct (gz_again g=?0);exact mode.
  - exact (GzipReadFileLoopCasesA.public_status g accepted).
Qed.

Lemma fread_selected (read:GzipReadSharedServiceA.service resv depth) : GzipFreadOperationA.with_scope resv valid.
Proof.
  apply GzipFreadBufferedSiteA.remaining_scoped. unfold GzipFreadDriverA.callee_when. intros until fc.
  intros ok stack block fp len mem frame fake inv src form (runtime & slot & active & outside) shape spills.
  pose proof active as (mode & live & work).
  assert (guard:gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g).
  { intro idle. destruct (GzReadM.gz_serious g) eqn:serious;[|now left]. right.
    destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
    pose proof (GzipReadCallFrameA.have_range g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as have.
    assert (gz_have g<>0) by (intro zero;apply live;exact (conj serious (conj idle zero))). lia. }
  eapply (GzipFreadSiteA.read_selected resv (depth+64) ltac:(stack_bound));try eassumption.
  destruct overflow.
  - right. split;[exact runtime|]. split;[exact mode|]. split;[stack_bound|]. split;[exact guard|].
    destruct shape as [-> ->];apply Z.leb_le;reflexivity.
  - destruct shape as (sw & iw & width). left. split;[exact runtime|]. split;[exact mode|].
    split;[exact sw|]. split;[exact iw|]. split;[exact (slot mode live)|].
    replace (depth+64-64) with depth by lia.
    pose proof (normalized read g (size*items) mode live ltac:(nia)) as child.
    unfold GzipGetcRegistrationA.read_handle in child. destruct (Z.eqb_spec (gz_again g) 0) as [idle|retry].
    + left. split;[destruct work;[contradiction|assumption]|]. exact (conj idle (conj (guard idle) child)).
    + right. split;[exact retry|]. split;[stack_bound|intros _;exact child].
Qed.

Lemma getc_selected (read:GzipReadSharedServiceA.service resv depth) : GzipGetcOperationA.at_handles resv selected.
Proof.
  apply GzipGetcOperationA.getc_at_handles.
  eapply (GzipGetcRegistrationA.call_with resv _ (fun g=>GzipGetcInvokeA.conditions g /\ GzipGetcRegistrationA.request g) depth).
  - apply GzipReadSharedServiceA.stack;[exact read|stack_bound].
  - stack_bound.
  - tauto.
  - intros sys hs idx g [_ table] slot payload mode empty cause.
    assert (valid:GzipGetcInvokeA.conditions g).
    { apply (table idx g payload mode). intros (serious & idle & _). destruct cause;congruence. }
    unfold GzipGetcRegistrationA.read_handle,GzipGetcRegistrationA.request. destruct (Z.eqb_spec (gz_again g) 0) as [idle|pending].
    + split;[exact valid|]. split;[exact empty|]. destruct cause;congruence.
    + split;[apply GzipGetcInvokeA.clear;exact valid|exact (conj empty eq_refl)].
Qed.

Local Ltac enter_row :=
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
Definition at_selected k : Prop :=
  ltac:(let T:=eval unfold DriverStackOperationA.at_dispatch,arm_stmtSAx_for in (op k) in
    let scoped:=eval pattern gz_roomSA in T in
    lazymatch scoped with ?arm _ => exact (arm (fun d=>gz_roomSA d /\ selected (d_h d))) end).

Lemma at_dispatch k : at_entry resv k -> at_selected k -> op k.
Proof.
  intros invariant arm. enter_row. eapply arm;try eassumption. split;[exact gzip|].
  exact (invariant F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit).
Qed.

Theorem read_rows (read:GzipReadSharedServiceA.service resv depth) :
  at_selected 39%N /\ at_selected 40%N /\ at_selected 41%N.
Proof.
  split;[|split].
  - enter_row. destruct gzip as [gzip slots].
    assert (arm:GzipReadOperationA.on_input resv d).
    { apply (GzipReadOuterSiteA.on_selected resv (depth+80) d);[stack_bound|stack_bound|exact slots|].
      unfold GzipReadSiteA.accesses. destruct (GzRdArmsS.gz_of (SA_A39_model.rd39_w d)) as [[[i e] g]|];[|exact I].
      replace (depth+80-80) with depth by lia. intros mode accepted.
      apply normalized;[exact read|exact mode|exact accepted|apply GzipReadSiteA.request_bound]. }
    eapply arm;first [eassumption|exact (proj1 kit)].
  - enter_row. destruct gzip as [gzip slots].
    eapply (fread_selected read);first [eassumption|exact (proj1 kit)|idtac].
    split;[exact gzip|]. intros i g _ payload. exact (slots i g payload).
  - exact (getc_selected read).
Qed.

Lemma at_reached k : at_selected k -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots k.
Proof.
  intros arm. enter_row. destruct running as [running [eof fresh]].
  eapply arm;try eassumption. split;[exact gzip|]. intros i g payload mode _.
  exact (conj (eof i g payload mode) (proj1 (fresh i g payload mode))).
Qed.

Theorem reached_with_gets (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv)
    (read:GzipReadSharedServiceA.service resv depth)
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
  destruct (read_rows read) as (rd & fr & gc).
  intros k missing fallback. apply (DriverReadRegistryA.missing_with_gets resv scoped accept);try assumption.
  - exact (at_reached _ rd).
  - exact (at_reached _ fr).
  - exact (at_reached _ gc).
  - apply DriverStackOperationA.at_dispatch_of. exact (DirectOperationA.remaining resv direct).
Qed.

Definition reached_with_ungetc compress initialize read ungetc
    (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d) :=
  reached_with_gets compress initialize read ungetc
    (DriverScopedOperationA.of_operation resv DriverGzipFrames.slots 43%N
      (DriverStackOperationA.at_dispatch_of resv 43%N (GzipGetsCasesA.remaining_loop resv gets))).

Theorem reached_row (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv)
    (read:GzipReadSharedServiceA.service resv depth)
    (ungetc:GzipUngetcSiteA.call resv GzipUngetcInitializedA.pending)
    (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d)
    (direct:forall d,DirectOperationA.needs_look d=true -> DirectOperationA.on_input resv d) :
  forall k, (k<59)%N -> (In k DriverReadRegistryA.other_opcodes -> op k) ->
    DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots k.
Proof.
  apply reached_with_ungetc;try assumption.
  apply DriverScopedOperationA.of_operation,DriverStackOperationA.at_dispatch_of.
  exact (GzipUngetcInitializedA.remaining_read resv ungetc).
Qed.

Definition reached_rows compress initialize read ungetc gets direct
    (other:forall k,In k DriverReadRegistryA.other_opcodes -> op k) :=
  fun k valid => reached_row compress initialize read ungetc gets direct k valid (other k).

Theorem remaining (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv)
    (invariant:entry_invariant resv) (read:GzipReadSharedServiceA.service resv depth)
    (ungetc:GzipUngetcSiteA.call resv GzipUngetcInitializedA.pending)
    (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d)
    (direct:forall d,DirectOperationA.needs_look d=true -> DirectOperationA.on_input resv d)
    (other:forall k,In k DriverReadRegistryA.other_opcodes -> op k) :
  DriverRegistryA.remaining resv compress initialize.
Proof.
  destruct (read_rows read) as (gzread & gzfread & gzgetc).
  apply DriverReadRegistryA.remaining_rows;try assumption.
  - apply at_dispatch;[apply invariant;lia|exact gzread].
  - apply at_dispatch;[apply invariant;lia|exact gzfread].
  - apply at_dispatch;[apply invariant;lia|exact gzgetc].
  - apply DriverStackOperationA.at_dispatch_of. exact (DirectOperationA.remaining resv direct).
Qed.
End Registry.
