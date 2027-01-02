(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.RtCalleeRefU - the U twin (UBSan round-trip image RtImageU) of plain live                    (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(** * ZL2W.RtCalleeRef — unit-d           , M2-callees (d2): the bridge's model-side obligations c2_refines /
      u2_refines (RtCalleeBr) follow from a program simulation [msim] (RtMsim) of the instance's zc_compress2 /
      zc_uncompress2 against W5P's compress2Mr / uncompress2Mr. What is left at the instance is the simulation
      itself: picks erased, the allocations matched, and the leaves' results related by the model equalities. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU Core.ZL2W.RtMsim Ubsan.ZL2W.RtCalleeBrU.
Import ListNotations.
Local Open Scope Z_scope.

Section Ref.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable z : rt_zc (Monad.M PState) rgptr.

Definition c2_msim : Prop :=
  forall (data : list Z) (bound level : Z),
    -1 <= level <= 9 -> 0 <= rlen data <= 268435456 -> bound = ZApiC.zc_bound the_zapiC (rlen data) ->
    Forall (fun x => 0 <= x < 256) data ->
    msim (fun r1 r2 => r1 = (fst (fst r2), snd (fst r2))) (zc_compress2 z data bound level) (compress2Mr bound data level).

Lemma c2_refines_of_msim : c2_msim -> c2_refines z.
Proof.
  intros H data bound level s ms Q LV DL EB SF H2.
  eapply implM_msim; [exact (H data bound level LV DL EB SF)| exact H2|].
  cbv beta. intros a b s' ms' E HQ. exists b. split; [exact HQ| exact E].
Qed.

Definition u2_msim : Prop :=
  forall (cb : list Z) (n : Z),
    0 < n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
    msim (fun r1 r2 => r1 = (fst (fst (fst r2)), snd (fst (fst r2)), snd r2)
                       /\ (fst (fst (fst r2)) = 0 ->
                           rlen (snd (fst (fst r2))) = snd (fst r2) /\ Forall (fun x => 0 <= x < 256) (snd (fst (fst r2)))))
         (zc_uncompress2 z cb n) (uncompress2Mr n cb (rlen cb)).

Lemma u2_refines_of_msim : u2_msim -> u2_refines z.
Proof.
  intros H cb n s ms Q DL CL CF H2.
  eapply implM_msim; [exact (H cb n DL CL CF)| exact H2|].
  cbv beta. intros a b s' ms' (E & OK) HQ. exists b. split; [exact HQ| split; [exact E| exact OK]].
Qed.

End Ref.
