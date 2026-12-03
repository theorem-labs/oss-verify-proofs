(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A byte of a fake frame (below its last 8 bytes) has its shadow byte inside the frame's shadow. *)
Lemma shad_in_frame : forall f k x, f <= x -> x + 8 <= f + fs_size k -> shad f <= shad x < shad (f + fs_size k).
Proof. intros f k x H1 H2. unfold shad. Z.div_mod_to_equations. lia. Qed.

(** The law at the instance. *)
Lemma gA_law_client_accF : forall (c : gclA) (s s' : GSt) (m m' : mem) (sp : word) (X : list (Z * Z))
    (E n f : Z) (k : nat),
  gframeA c s s' m m' sp X -> In (f, k) (clA_frames c) -> 0 <= f -> f <= E -> E + n <= f + fs_size k - 8 ->
  (forall x, E <= x < E + n -> outside X (shad x)) -> acc bsegs m E n -> acc bsegs m' E n.
Proof.
  intros c s s' m m' sp X E n f k (KEEP & _) HIN F0 FE EN HX HA i Hi.
  destruct (HA i Hi) as (b & (B0 & B1 & B) & OK).
  exists b. split; [| exact OK].
  pose proof (shad_in_frame f k (E + i) ltac:(lia) ltac:(lia)) as Hsh.
  assert (KA : keptA c (bv_unsigned sp) (shad (E + i))).
  { right; right; right; right. exists f, k. split; [exact HIN|]. split; [exact F0 | exact Hsh]. }
  cbn [length] in B1.
  destruct (KEEP (shad (E + i)) ltac:(lia) KA (HX (E + i) ltac:(lia))) as (Em & _).
  split; [exact B0|]. split; [exact B1|].
  intros j Hj. cbn [length] in Hj. assert (Ej : j = 0%nat) by lia. subst j.
  rewrite <- (B 0%nat Hj). replace (shad (E + i) + Z.of_nat 0) with (shad (E + i)) by lia.
  unfold mrd. rewrite Em. reflexivity.
Qed.
