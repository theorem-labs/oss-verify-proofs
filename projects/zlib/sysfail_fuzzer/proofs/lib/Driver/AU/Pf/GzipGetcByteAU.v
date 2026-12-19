(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Combined.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrScopedOperationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrGetcSiteAU DriverAstrGetcIndexedSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU GzipGetcIndexedInvokeAU
  GzipGetcRegistrationAU
  DriverAstrGetcIndexedRegistrationAU DriverAstrGetcIndexedOperationAU.
Local Open Scope Z_scope.
Module Reg:=DriverAstrGetcIndexedRegistrationAU.
Module Invoke:=GzipGetcInvokeAU.
Module Site:=DriverAstrGetcSiteAU.
Definition depth:=DriverCloseDepthA.depth-112.
Definition eligible g:=Invoke.conditions g /\ GzipGetcRegistrationAU.request g.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation scope:=(fun sys hs=>Site.read_file sys /\ DriverGzipFrames.slots hs).
Definition service:=GzipGetcIndexedInvokeAU.service resv depth eligible.

Lemma read_call (read:service) : DriverAstrGetcIndexedSiteAU.call_with resv scope.
Proof.
  eapply (Reg.call_with resv scope eligible depth read).
  - unfold depth,DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
  - tauto.
  - intros sys hs i g [_ [eof fresh]] inside found mode empty cause.
    assert (valid:Invoke.conditions g) by (exact (conj (eof i g found mode) (proj1 (fresh i g found mode)))).
    unfold eligible,Reg.read_handle,GzipGetcRegistrationAU.request.
    destruct (Z.eqb_spec (gz_again g) 0) as [idle|pending].
    + split;[exact valid|]. split;[exact empty|]. destruct cause;congruence.
    + split;[now apply Invoke.clear|exact (conj empty eq_refl)].
Qed.

Theorem operation (read:service) : DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 41%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len frame fake inv
    [room table] bits reserved gp0 tp0 form cap gzip kit.
  destruct frame as [frame [slot caller]]. destruct gzip as [gzip absent]. pose proof (conj (cap ltac:(lia)) absent) as file.
  eapply (DriverAstrGetcIndexedOperationAU.getc_with_scope resv scope
    (GzipGetc.Combined.lift resv scope GzipGetc.Combined.Indexed (read_call read)));try eassumption.
  - exact (conj ok slot).
  - split;[exact gzip|exact (conj file table)].
Qed.
End Driver.
