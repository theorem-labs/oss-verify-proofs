(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Asan.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverScopedOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipGetcSiteA GzipGetcIndexedSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzipGetcIndexedInvokeA
  GzipGetcRegistrationA
  GzipGetcIndexedRegistrationA GzipGetcIndexedOperationA.
Local Open Scope Z_scope.
Module Reg:=GzipGetcIndexedRegistrationA.
Module Invoke:=GzipGetcInvokeA.
Module Site:=GzipGetcSiteA.
Definition depth:=DriverCloseDepthA.depth-112.
Definition eligible g:=Invoke.conditions g /\ GzipGetcRegistrationA.request g.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation scope:=(fun sys hs=>Site.read_file sys /\ DriverGzipFrames.slots hs).
Definition service:=GzipGetcIndexedInvokeA.service resv depth eligible.

Lemma read_call (read:service) : GzipGetcIndexedSiteA.call_with resv scope.
Proof.
  eapply (Reg.call_with resv scope eligible depth read).
  - unfold depth,DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
  - tauto.
  - intros sys hs i g [_ [eof fresh]] inside found mode empty cause.
    assert (valid:Invoke.conditions g) by (exact (conj (eof i g found mode) (proj1 (fresh i g found mode)))).
    unfold eligible,Reg.read_handle,GzipGetcRegistrationA.request.
    destruct (Z.eqb_spec (gz_again g) 0) as [idle|pending].
    + split;[exact valid|]. split;[exact empty|]. destruct cause;congruence.
    + split;[now apply Invoke.clear|exact (conj empty eq_refl)].
Qed.

Theorem operation (read:service) : DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 41%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 t3 t4 t5 t6 fr fc m ok top block fp mem len frame fake inv
    [room table] bits reserved gp0 tp0 form cap gzip kit.
  destruct kit as [kit [_ [slot caller]]]. pose proof (cap ltac:(lia)) as file.
  eapply (GzipGetcIndexedOperationA.getc_with_scope resv scope
    (GzipGetc.Asan.lift resv scope GzipGetc.Asan.Indexed (read_call read)));try eassumption.
  - exact (conj ok slot).
  - split;[exact gzip|exact (conj file table)].
Qed.
End Driver.
