(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrReadOperationAU
  DriverAstrReadBytesAU DriverAstrScopedOperationAU GzipGetcInvokeAU GzipReadOperationAU GzipReadZeroSiteAU GzipReadIdleAU GzipWriterCompressionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA.

Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pick := SA_A39_model.rd39_w.
Local Notation width := SA_A39_model.rd39_b.

Definition on_input (d:dstate AsanCtrl.aptr zt zobj) : Prop :=
  ltac:(let T:=eval hnf in (DriverAstrOperationsAU.at_dispatch resv 39%N) in
    lazymatch T with forall F FB R dx,@?rest F FB R dx => exact (forall F FB R,rest F FB R d) end).

Local Lemma dispatch_at d : DriverAstrReadOperationAU.on_input resv d -> on_input d.
Proof.
  intros operation F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len (frame & _ & _) fake inv room bits
    reserved gp0 tp0 form cap (gzip & _) kit.
  eapply operation; eassumption.
Qed.

Theorem early d : GzipReadOperationAU.zero_requests d -> on_input d.
Proof.
  intros empty;apply dispatch_at. eapply (DriverAstrReadOperationAU.operation resv (fun _=>True)
    (DriverAstrReadOperationAU.file_zero resv _ (GzipReadZeroSiteAU.zero resv)) d empty).
  unfold DriverAstrReadOperationAU.selected;auto.
Qed.

Theorem wrong_mode d : GzipReadOperationAU.selected d (fun g=>gz_mode g<>GZ_READ) -> on_input d.
Proof.
  intros wrong;apply dispatch_at. set (request:=Z.of_N (width d)).
  eapply (DriverAstrReadOperationAU.operation_at resv request (fun g=>gz_mode g<>GZ_READ));[|intros idx e g pick' found;reflexivity|exact wrong].
  intro range;exact (DriverAstrReadOperationAU.file_at resv request range _ (GzipReadIdleAU.wrong_mode resv request)).
Qed.

Theorem missing d : pick d=None -> on_input d.
Proof. intros none;apply early. intros idx e g found. congruence. Qed.

Theorem zero d : width d=0%N -> on_input d.
Proof. intros empty;apply early. intros idx e g found payload;rewrite empty;reflexivity. Qed.

Definition positive (d:dstate AsanCtrl.aptr zt zobj) :=
  exists idx e g,pick d=Some (idx,e) /\ h_p e=Some (ZO_gz g) /\ (0<width d)%N.

Local Lemma at_positive d (read:positive d -> on_input d) : on_input d.
Proof.
  intros F FB R. destruct (pick d) as [[idx e]|] eqn:found;[|exact (missing d found F FB R)].
  destruct (h_p e) as [obj|] eqn:payload;[destruct obj|].
  all:try (apply (early d);intros i ent h draw item;rewrite found in draw;injection draw as -> ->;congruence).
  destruct (N.eq_dec (width d) 0) as [empty|nonzero].
  - exact (zero d empty F FB R).
  - apply read. exists idx,e; eexists;repeat split;try eassumption;lia.
Qed.
Theorem remaining (read:forall d,positive d -> on_input d) : DriverAstrOperationsAU.at_dispatch resv 39%N.
Proof. intros F FB R d;apply (at_positive d (read d)). Qed.

Definition needs_read g := gz_mode g=GZ_READ /\ ~(gz_again g=0 /\ GzipReadIdleAU.stopped g).

Definition positive_read (d:dstate AsanCtrl.aptr zt zobj) :=
  exists idx e g,pick d=Some (idx,e) /\ h_p e=Some (ZO_gz g) /\ (0<width d)%N /\ needs_read g.

Local Lemma at_read d (read:positive_read d -> on_input d) : on_input d.
Proof.
  apply at_positive. intros (idx & e & g & drawn & payload & count).
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|wrong].
  - destruct (Z.eq_dec (gz_again g) 0) as [idle|retry],
        (Bool.bool_dec (GzReadM.gz_serious g) true) as [bad|accepted],
        (Z.eq_dec (gz_have g) 0) as [empty|buffered].
    all:try (apply read;exists idx,e,g;unfold needs_read,GzipReadIdleAU.stopped;tauto).
    apply dispatch_at. set (request:=Z.of_N (width d)).
    eapply (DriverAstrReadOperationAU.operation_at resv request
      (fun h=>GzipReadIdleAU.idle h /\ (request=0%Z \/ GzipReadIdleAU.stopped h))).
    + intro range;exact (DriverAstrReadOperationAU.file_at resv request range _ (GzipReadIdleAU.idle_at resv request)).
    + intros i entry h found pointer;reflexivity.
    + intros i entry h found pointer. rewrite drawn in found;injection found as -> ->.
      rewrite payload in pointer;injection pointer as ->.
      unfold GzipReadIdleAU.idle,GzipReadIdleAU.stopped;tauto.
  - apply wrong_mode;intros i entry h found pointer. rewrite drawn in found.
    injection found as -> ->. rewrite payload in pointer;injection pointer as ->. exact wrong.
Qed.
Theorem remaining_read (read:forall d,positive_read d -> on_input d) : DriverAstrOperationsAU.at_dispatch resv 39%N.
Proof. intros F FB R d;apply (at_read d (read d)). Qed.

Local Lemma selected_call d domain
    (read:forall n,(0<n<=32768)%Z -> DriverAstrReadOperationAU.call_for resv n domain)
    (selected:forall i e g,pick d=Some (i,e) -> h_p e=Some (ZO_gz g) ->
       nthN i (d_h d) h_empty=e -> needs_read g -> domain (zt_sys (d_t d)) g) : on_input d.
Proof.
  apply at_read. intros (idx & e & g & drawn & payload & count & needed).
  apply dispatch_at. eapply (DriverAstrReadOperationAU.operation_for resv (Z.of_N (width d)) domain).
  - intros range. apply read;lia.
  - intros i entry h found pointer;reflexivity.
  - intros i entry h found pointer stored. rewrite drawn in found;injection found as -> ->.
    rewrite payload in pointer;injection pointer as ->. exact (selected _ _ _ drawn payload stored needed).
Qed.

 
Theorem from_positive_call
    (read:forall n, (0<n<=32768)%Z ->
       DriverAstrReadOperationAU.call_at resv n needs_read) :
    DriverAstrOperationsAU.at_dispatch resv 39%N.
Proof.
  intros F FB R d. apply (selected_call d (fun _=>needs_read) read). intros i e g _ _ _ needed;exact needed.
Qed.
Theorem from_returns
    (read:forall n,(0<n<=32768)%Z -> DriverAstrReadOperationAU.read_with_data resv n needs_read)
    (output:forall n,(0<n<=32768)%Z -> DriverAstrReadOperationAU.positive_output resv n needs_read) :
    DriverAstrOperationsAU.at_dispatch resv 39%N.
Proof.
  apply from_positive_call;intros n width.
  apply DriverAstrReadOperationAU.file_with_data;[lia|apply read|apply output];assumption.
Qed.
Local Lemma reported n domain (range:(0<n<=32768)%Z)
    (read:DriverAstrReadOperationAU.read_data_for resv n domain) :
    DriverAstrReadOperationAU.call_for resv n domain.
Proof.
  eapply (DriverAstrReadOperationAU.file_with_data_for resv n ltac:(lia) domain (fun _=>True));[auto|exact read|].
  apply DriverAstrReadBytesAU.output;[|lia].
  exact (CloseCombined.close resv (GzipWriterCompressionAU.remaining resv)
    (GzipInitializeAU.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitNativeA.initialize resv))).
Qed.

Theorem from_read
    (read:forall n,(0<n<=32768)%Z -> DriverAstrReadOperationAU.read_with_data resv n needs_read) :
    DriverAstrOperationsAU.at_dispatch resv 39%N.
Proof. apply from_positive_call;intros n range;apply (reported n (fun _=>needs_read) range);now apply read. Qed.

Theorem from_read_reached (read:forall n,(0<n<=32768)%Z ->
    DriverAstrReadOperationAU.read_with_file_data resv n (fun g=>needs_read g /\ GzipGetcInvokeAU.conditions g)) :
    DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 39%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok top block fp mem len frame fake inv (room & eof & fresh) bits reserved gp0 tp0 form cap gzip kit.
  eapply (selected_call d (fun sy g=>DriverAstrReadOperationAU.file_facts sy /\ needs_read g /\ GzipGetcInvokeAU.conditions g));try eassumption.
  - intros n range;apply reported;[exact range|now apply read].
  - intros i e g _ handle stored needed. split;[split;[apply cap;lia|exact (proj2 gzip)]|]. split;[exact needed|].
    rewrite <-stored in handle.
    exact (conj (eof i g handle (proj1 needed)) (proj1 (fresh i g handle (proj1 needed)))).
Qed.
End Read.
