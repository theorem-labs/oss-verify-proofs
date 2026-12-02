(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MUniqSegW0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzA.WPathA GzA.SimWE0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzA.NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PlainE0.GzEq.GzEqStmt PlainE0.GzEq.PDW PlainE0.GzEq.PDNodes PlainE0.GzEq.PDPaths.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree.Exc.
Module SMonad := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Open Scope Z_scope.

Lemma gnstepAW_ok : forall n mo rsp mo' evs,
  gnstepAW n mo rsp mo' evs -> nsafe n mo /\ no_enomemG n mo /\ nstep n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs (Hf & Hst & Hs). split; [exact Hs|]. split; [|exact Hst].
  destruct n; cbn [GzA.NodeObs.fdfs_node] in Hf; cbn [no_enomemG]; first [exact I | discriminate Hf].
Qed.

Section SimWAW.
Variable ISof : Type -> Type.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> SMonad.M St (option ptr)) -> (option ptr -> SMonad.M St unit) -> (ptr -> Z -> SMonad.M St (list Z)) ->
  SMonad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> SMonad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
  (* zlib 1.4: monadic, as PlainE0/GzEq/PDCanonRow and GzRef state it (as GzA/SimWE0) *)
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> SMonad.M St unit) -> ISof ptr -> SMonad.M St Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation popsC CE := (@pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation rcallR := (ref_call ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel).

Hypothesis SIMW_ALL : forall (CE : Ceiling) out d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_gA s mo ->
  wpathP PnG (fuzz_one_p (popsC CE) (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallR d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_gA s' mo'.

(** MODEL_W's SIM_W, at the walk's node relation, E0's plain instance and reference. *)
Theorem SIM_W_AW : forall CE : Ceiling, SIM_W (popsC CE) gfuel gnstepAW rcallR.
Proof.
  exact (SIM_W_of_SIMW_ALL ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel SIMW_ALL
           gnstepAW gnstepAW_ok).
Qed.

End SimWAW.
