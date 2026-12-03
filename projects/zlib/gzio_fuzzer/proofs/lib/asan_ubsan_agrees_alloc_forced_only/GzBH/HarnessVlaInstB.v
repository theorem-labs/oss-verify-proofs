(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzStackB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section Hooks.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable obs : Model -> Model -> Prop.
Variable out : list Z -> M GSt unit.

Lemma gA_vla_open_na : forall B (n : Z) (k : list Z -> M GSt B) s (Q : B -> GSt -> config -> Prop) cf,
  (forall bs, implMA bsegs node nstep obs (k bs) s Q cf) ->
  implMA bsegs node nstep obs (mbind (h_vla_open (hzops out) (VNone n)) k) s Q cf.
Proof.
  intros B n k s Q cf H [Hu Hpf].
  unfold hzops, g_vla_open, mbind, mpick, mret, ebind in Hu, Hpf |- *. cbn [h_vla_open bind fst snd] in Hu, Hpf |- *.
  set (bs0 := map byte_of (fit n [])).
  assert (Hu0 : unr_free node nstep (k bs0 s) (cfg_model cf)).
  { intros tr mo' Hp. apply (Hu tr mo'). cbn [tpath]. exists []. exact Hp. }
  assert (Hpf0 : prog_free node nstep (k bs0 s) (cfg_model cf)) by exact (Hpf []).
  eapply cps_conseq; [exact (H bs0 (conj Hu0 Hpf0)) | intros c0 E; exact E |].
  intros c' (a & s' & mo1 & Hp & Ho & Hq). exists a, s', mo1.
  split; [cbn [tpath]; exists []; exact Hp |]. split; [exact Ho | exact Hq].
Qed.

Lemma gA_vla_close_a : forall B (k : unit -> M GSt B) s (Q : B -> GSt -> config -> Prop) cf,
  implMA bsegs node nstep obs (k tt) s Q cf ->
  implMA bsegs node nstep obs (mbind (h_vla_close (hzops out)) k) s Q cf.
Proof.
  intros B k s Q cf H. unfold hzops, g_vla_close, mbind, mret, ebind. cbn [h_vla_close bind fst snd]. exact H.
Qed.

Lemma gA_vla_open_z : forall B (v : vla) (k : list Z -> M GSt B) s (Q : B -> GSt -> config -> Prop) cf,
  implMA bsegs node nstep obs (k (vla_bytes v [])) s Q cf ->
  implMA bsegs node nstep obs (mbind (h_vla_open (hzops out) (VZero v)) k) s Q cf.
Proof.
  intros B v k s Q cf H. unfold hzops, g_vla_open, mbind, mret, ebind. cbn [h_vla_open bind fst snd]. exact H.
Qed.

End Hooks.

Lemma gA_cframe : forall c s m O sp sp' tp lo a n,
  genvA c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  gclientA c s sp' a n.
Proof.
  intros c s m O sp sp' tp lo a n Henv H1 H2 H3. pose proof Henv as (_ & _ & _ & SPT & _).
  left. split; lia.
Qed.

Lemma gA_stkv : forall (cs : gz_callee -> Z) (xs : gz_xcA -> Z) (B : Z),
  0 <= B -> RT_STACK <= B -> (forall c, cs c <= B) -> (forall x, xs x <= B) -> B <= 0x2f960 ->
  forall fn, gstkA cs xs fn + 0x10200 <= FUZZ_STACK_GZ.
Proof.
  intros cs xs B H0 Hrt Hcs Hxs HB fn. pose proof (gstkA_ub cs xs B H0 Hrt Hcs Hxs fn). unfold FUZZ_STACK_GZ. lia.
Qed.
