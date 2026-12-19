(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzipGetsRejected GzipGetsFileLoop GzGetsM GzReadM DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverScopedOperationA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsCasesA GzipGetsOneInputsA GzipGetsOneModelA GzipGetcEffectSiteA GzipReadCallFrameA
  GzipGetsRemainingCallA GzipGetsNativeFetchA GzipGetsLayoutEmptyFetchA GzipGetsLayoutBufferedFetchA GzipGetcInvokeA GzipGetsBufferedModelA.
Import ListNotations. Local Open Scope Z_scope.
Module Site := GzipGetsRemainingCallA.
Module Input := GzipGetsOneModelA.Input.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Lemma read_files d0 b d : Input.length_arg d0=(b,d) -> Site.files d0 -> Site.files d.
Proof.
  intro args. pose proof (GzipGetsOneModelA.Calc.boundedD_prstep SC_IO (Input.next d0)) as (pc & rng & eq & _).
  fold (Input.length_arg d0) in eq. rewrite args in eq. cbn [snd] in eq. subst d;exact (fun x=>x).
Qed.

Definition pending {rc:runConstT} resv := Site.call_for resv (fun d g=>GzipGetsCasesA.outside_loop d /\
  gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g /\ 0<gz_want g /\ Site.files d /\ (gz_again g<>0 \/ gz_skip g<>0)).

Theorem at_dispatch {rc:runConstT} resv D child :
  GzipFetchIndexedA.specification resv child -> 0<child<=D-176 -> child mod 8=0 -> 4528<=D<=ARM_STACK_A-SA_DS_FRAME ->
  pending resv -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros fetch fits aligned stack pending_call. apply Site.at_reached_files.
  intros F FB R d0 d s m c sv i e g p b fc ms (outside & read & conditions & want & file).
  lazymatch goal with |- ?result=>assert (rest:gz_again g<>0 \/ gz_skip g<>0 -> result) end.
  { intro test. exact (pending_call F FB R d0 d s m c sv i e g p b fc ms
      (conj outside (conj read (conj conditions (conj want (conj file test)))))). }
  destruct (Z.eq_dec (gz_again g) 0) as [again|retry];[|apply rest;now left].
  destruct (Z.eq_dec (gz_skip g) 0) as [skip|seek];[|apply rest;now right]. clear rest.
  intros args chosen payload kind ctx state room slot bound width form runtime entry.
  pose proof (proj1 outside) as (j & f & h & picked & stored & _ & allowed & many & unavailable).
  rewrite chosen in picked;injection picked as <- <-;rewrite payload in stored;injection stored as <-.
  change (Input.length_arg d0 = (b,d)) in args.
  rewrite args in many,unavailable;cbn [fst] in many,unavailable.
  pose proof room as (_ & previous & effect & inv).
  destruct (GzipGetsOneInputsA.selected_handle F FB R d s m c i e g p (proj1 (proj2 state)) inv slot payload)
      as (la & lib & er & opened & hand).
  assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto). subst er.
  destruct (read_files d0 b d args file) as [cap absent]. pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
  pose proof (proj2 (GzipGetcEffectSiteA.environment F FB R d s m c sv g 0 (proj1 (proj2 (proj2 (proj2 ctx)))) inv ltac:(lia)
    la lib opened ltac:(pose proof (proj1 previous);lia) bound cap absent)) as usable.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read)) as rh.
  pose proof (GzipReadCallFrameA.have_range g rh) as hv.
  assert (accept:GzipBufferedGets.accepted g).
  { split;[exact read|]. split;[exact again|]. split;[exact skip|].
    destruct (Z.eq_dec (gz_err g) 0) as [->|bad0];[now left|].
    destruct (Z.eq_dec (gz_err g) (-5)) as [->|bad5];[right;now left|].
    right;right. destruct (Z_lt_dec 0 (gz_have g));[assumption|]. exfalso;apply allowed. right.
    split;[|split;lia]. unfold GzReadM.gz_serious, ZIface.Z_OK,ZIface.Z_BUF_ERROR.
    now rewrite (proj2 (Z.eqb_neq _ _) bad0),(proj2 (Z.eqb_neq _ _) bad5). }
  set (n:=Z.of_N b) in *. assert (wide:1<n<=32768) by (destruct (Z.eq_dec n 1);[exfalso;apply many;auto|lia]).
  destruct (Z.eq_dec (gz_have g) 0) as [empty|buffered].
  - eapply (GzipGetsLayoutEmptyFetchA.run resv D child F FB R d0 d s m c sv i e g p n fc ms);
      first [assumption|exact (proj2 conditions)].
  - assert (short:0<gz_have g<n-1).
    { destruct (Z_lt_dec (gz_have g) (n-1));[lia|]. exfalso;apply unavailable.
      assert (live:0<gz_have g) by lia. assert (enough:n-1<=gz_have g) by lia.
      exact (conj read (conj again (conj skip (conj live (conj (proj1 wide) (or_introl enough)))))). }
    assert (miss:GzGetsM.eol_index (GzipBufferedGets.chunk g (n-1)) 0=None).
    { destruct (GzGetsM.eol_index (GzipBufferedGets.chunk g (n-1)) 0) as [k|] eqn:found;[|reflexivity].
      exfalso;apply unavailable. exact (conj read (conj again (conj skip (conj (proj1 short) (conj (proj1 wide)
        (or_intror (GzipGetsFileLoop.newline _ _ _ found))))))). }
    eapply (GzipGetsLayoutBufferedFetchA.run resv D child F FB R d0 d s m c sv i e g p n fc ms);
      first [assumption|exact (proj2 conditions)].
Qed.

Definition fetch_depth := ARM_STACK_A-SA_DS_FRAME-GzipGetsNativeFetchA.frame_size.

Corollary operation {rc:runConstT} resv :
  GzipFetchIndexedA.specification resv fetch_depth -> pending resv ->
  DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros fetch rest. eapply (at_dispatch resv (ARM_STACK_A-SA_DS_FRAME) fetch_depth);try assumption.
  all:unfold fetch_depth,ARM_STACK_A,SA_DS_FRAME,GzipGetsNativeFetchA.frame_size;cbn;lia.
Qed.
