(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Combined.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrGetcSiteAU GzipGetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrScopedOperationAU DriverAstrGetcOperationAU DriverAstrGetcRegistrationAU
  GzipGetcInvokeAU GzipGetcRegistrationAU GzipReadBufferCallAU.
Local Open Scope Z_scope.

Definition table hs : DriverGzipFrames.slots hs -> GzipGetcRegistrationAU.slots hs.
Proof.
  intros [eof fresh] i g inside found mode empty retry.
  exact (conj (eof i g found mode) (proj1 (fresh i g found mode))).
Qed.

Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation scope := (fun sys hs=>GzipGetcSiteAU.read_file sys /\ DriverGzipFrames.slots hs).

Theorem read_call depth : GzipGetcInvokeAU.at_one resv depth ->
  GzStackDepthsSA.GZERROR_STACK_SA<=depth<=DriverCloseDepthA.depth-112 ->
  DriverAstrGetcSiteAU.call_with resv scope.
Proof.
  intros one fits.
  eapply (DriverAstrGetcRegistrationAU.call_with resv scope GzipGetcInvokeAU.conditions depth
    (GzipGetcInvokeAU.from_one resv depth one) fits);[tauto|].
  intros sys hs i g [_ reached] inside found mode empty cause.
  pose proof (table hs reached i g inside found mode empty cause) as valid.
  unfold DriverAstrGetcRegistrationAU.read_handle. destruct (gz_again g=?0);[exact valid|].
  exact (GzipGetcInvokeAU.clear g valid).
Qed.

Theorem from_call (read:DriverAstrGetcSiteAU.call_with resv scope) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len (frame & _ & _) fake inv
    (room & table) bits reserved gp0 tp0 form cap (gzip & absent) kit.
  eapply (DriverAstrGetcOperationAU.getc_with_scope resv scope
    (GzipGetc.Combined.lift resv scope GzipGetc.Combined.Stored read));try eassumption.
  split;[exact gzip|]. split;[exact (conj (cap ltac:(lia)) absent)|exact table].
Qed.
Theorem from_buffer depth
    (fits:GzStackDepthsSA.GZERROR_STACK_SA<=depth<=DriverCloseDepthA.depth-112)
    (read:forall g p fb,gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g -> GzipGetcRegistrationAU.request g ->
       0<fb -> fb mod 64=0 -> GzipReadBufferCallAU.read_at resv depth g 1 p (fb+32)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N.
Proof.
  apply from_call.
  eapply (DriverAstrGetcRegistrationAU.call_with resv scope
    (fun g=>GzipGetcInvokeAU.conditions g /\ GzipGetcRegistrationAU.request g) depth).
  - apply GzipReadBufferCallAU.from_stack;exact read.
  - exact fits.
  - tauto.
  - intros sys hs i g [_ reached] inside found mode empty cause.
    pose proof (table hs reached i g inside found mode empty cause) as valid.
    unfold DriverAstrGetcRegistrationAU.read_handle,GzipGetcRegistrationAU.request.
    destruct (Z.eqb_spec (gz_again g) 0) as [idle|pending].
    + split;[exact valid|]. split;[exact empty|]. destruct cause;congruence.
    + split;[now apply GzipGetcInvokeAU.clear|exact (conj empty eq_refl)].
Qed.

Theorem from_one depth : GzipGetcInvokeAU.at_one resv depth ->
  GzStackDepthsSA.GZERROR_STACK_SA<=depth<=DriverCloseDepthA.depth-112 ->
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N.
Proof. intros one fits;apply from_call;exact (read_call depth one fits). Qed.
Theorem from_read depth : GzipGetcInvokeAU.specification resv depth ->
  GzStackDepthsSA.GZERROR_STACK_SA<=depth<=DriverCloseDepthA.depth-112 ->
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N.
Proof. intros read fits. apply (from_one depth);[intros p g a1 a2 b;exact (read p g a1 a2 b 1)|exact fits]. Qed.
End Call.
