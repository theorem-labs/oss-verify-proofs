(* SPDX-License-Identifier: MIT *)
                                                  
(* twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAInstP/HarnessLawsA.v on the combined image: names (B.RT_iface, GzB.GzContractsB,
   GzBH.HarnessDefsP, GzBInst.GzEnvB) and ONE numeral pair: CLIENT_STATIC's last row, which holds musl's errno, is
   (0x604410, 0x6066b8) in B/RT_iface (the ASan image's was (0x601b50, 0x603df8)) *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Frame ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_defs D_libiface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** Law 8: a frame keeps the client's fake frames below their last 8 bytes (keptA's [in_fframe] case) and their
    shadow ([gA_frame_shadow]). *)
Lemma gA_frame_fframe : forall c s s' m m' sp X f k (x : word), gframeA c s s' m m' sp X ->
  In (f, k) (clA_frames c) -> 0 <= f ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Proof.
  intros c s s' m m' sp X f k x Hfr Hin Hf [Hx|Hx] Ho;
    [| exact (gA_frame_shadow c s s' m m' sp X f k x Hfr Hin Hf Hx Ho)].
  destruct Hfr as (F & _).
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  assert (Hk : keptA c (bv_unsigned sp) (bv_unsigned x))
    by (right; right; right; left; exists f, k; split; [exact Hin | exact Hx]).
  destruct (F (bv_unsigned x) ltac:(lia) Hk Ho) as [E _].
  rewrite wa_unsigned_idA in E. exact E.
Qed.

(** HarnessDefsP's nine [cl_push] laws, in their order. *)
Lemma gA_cl_push_laws : cl_push_laws gaddr genvA gframeA gclientA clA_live clA_frames cl_pushA.
Proof.
  unfold cl_push_laws.
  split; [exact cl_pushA_live|]. split; [exact cl_pushA_frames|].
  split.
  { intros c fk s m O sp tp lo E H1 H2 H3. apply (gA_push_env_in c s m O sp tp lo fk E H1).
    - eapply Forall_impl; [| exact H2]. intros iv Hiv. unfold apart. cbn [fst snd].
      destruct Hiv as [Hiv|Hiv]; [right | left]; exact Hiv.
    - right. exact H3. }
  split; [intros c fk s m O sp tp lo E; exact (gA_push_env_out c s m O sp tp lo fk E)|].
  split; [intros c fk s s' m m' sp X H; exact (gA_push_frame_out c s s' m m' sp X fk H)|].
  split; [intros c fk s sp a n H; exact (gA_push_client_in c s sp a n fk H)|].
  split; [intros c f k s sp; exact (gA_push_client_own c s sp f k)|].
  split; [exact gA_frame_fframe|].
  (* musl's errno: inside CLIENT_STATIC's last row, apart from every RT_STATIC row *)
  intros c s sp. right; left. exists 0x6043d0, 0x6265f8.
  unfold D_defs.ERRNO_A, D_defs.TP_A.
  split; [unfold CLIENT_STATIC; right; right; right; left; reflexivity|]. split; [lia|]. split; [lia|].
  split; intros x Hx (lo & hi & Hin & Hr); [unfold RT_STATIC in Hin | unfold D_libiface.LIB_FP in Hin]; cbn [In] in Hin;
    repeat (destruct Hin as [Hin | Hin]; [injection Hin as <- <-; lia|]); exact Hin.
Qed.

Section Fdrop.
Variable RT : rt_sig.

(** HarnessDefsP's [law_fdropA]: a kept byte below the user stack top is client memory at [Σ0] ([keptA_aclient],
    with env_A's chunks and frames live there), so it lies outside the footprint; the premise puts every footprint
    byte below the user stack top. *)
Lemma gA_law_fdropA : law_fdropA gaddr genvA gframeA clA_live clA_frames RT.
Proof.
  unfold law_fdropA.
  intros c s s' m m' sp X X' Σ0 s0 m0 O0 sp0 tp lo (F & S & A & G) (_ & _ & _ & HL0 & HF0 & _) HX.
  split; [| exact (conj S (conj A G))].
  intros a Ha Hk HO. apply F; [exact Ha | exact Hk |].
  apply outside_of_forallA. intros iv Hin Hr.
  destruct (HX iv a Hin Hr HO) as [Hu Hn].
  exact (Hn (keptA_aclient RT Σ0 c (bv_unsigned sp) a HL0 HF0 Hk Hu)).
Qed.

End Fdrop.
