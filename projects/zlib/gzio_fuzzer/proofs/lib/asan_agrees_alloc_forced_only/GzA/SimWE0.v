(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesMF GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MUniqSegW0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import WPathA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PlainE0.GzEq.GzEqStmt PlainE0.GzEq.PDW PlainE0.GzEq.PDNodes PlainE0.GzEq.PDPaths.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree.Exc.
Module SMonad := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Word-following paths at a safe node relation are PnG paths                *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variable gnstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis HG : forall n mo rsp mo' evs,
  gnstep n mo rsp mo' evs -> nsafe n mo /\ no_enomemG n mo /\ nstep n mo rsp mo' evs.

Lemma wpathA_PnG : forall {R} (t : itree node R) mo w tr r mo' w',
  minv mo -> m_halted mo = None ->
  wpathA gnstep t mo w tr r mo' w' -> wpathP PnG t mo w tr r mo' w'.
Proof.
  intros R t. induction t as [r0 | n k IH | k IH]; intros mo w tr r mo' w' Hmi Hh H; cbn in H |- *.
  - exact H.
  - destruct H as (rsp & mo1 & evs & tr' & Hg & -> & Hk).
    destruct (HG _ _ _ _ _ Hg) as (Hs & Hne & Hst).
    destruct (minv_preserved n mo rsp mo1 evs Hmi Hh Hs Hst) as [Hh1 Hmi1].
    split; [split; [exact Hs | split; [exact Hne | split; [exact Hmi | exact Hh]]]|].
    exists rsp, mo1, evs, tr'. split; [exact Hst|]. split; [reflexivity|].
    (* PDW's [wpathP] (E0) reads E0's GzH/GzioNodesMF.fs_refusable, a byte-equal copy of the root one
       this text imports: identify the two (by conversion) before the case split *)
    change (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzH.GzioNodesMF.fs_refusable n mo)
      with (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH.GzioNodesMF.fs_refusable n mo) in *.
    destruct (fs_refusable n mo);
      [destruct Hk as [Hb Hk]; split; [exact Hb | exact (IH _ _ _ _ _ _ _ Hmi1 Hh1 Hk)]
      | exact (IH _ _ _ _ _ _ _ Hmi1 Hh1 Hk)].
  - destruct H as [bs H]. exists bs. exact (IH _ _ _ _ _ _ _ Hmi Hh H).
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* SIM_W from E0's SIMW_ALL                                                  *)
(* ------------------------------------------------------------------------- *)

Section SimW.
(** GzEq/PDCanonRow's section variables, in its order. *)
Variable ISof : Type -> Type.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> SMonad.M St (option ptr)) -> (option ptr -> SMonad.M St unit) -> (ptr -> Z -> SMonad.M St (list Z)) ->
  SMonad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> SMonad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
  (* zlib 1.4: monadic, as PlainE0/GzEq/PDCanonRow and GzRef state it *)
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> SMonad.M St unit) -> ISof ptr -> SMonad.M St Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation popsC CE := (@pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation rcallR := (ref_call ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel).

(** PDCanonRow's [SIMW_ALL] (its [call_pre_g] is GzM/MSoundW's, the same text as [call_pre_gA]). *)
Hypothesis SIMW_ALL : forall (CE : Ceiling) out d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_gA s mo ->
  wpathP PnG (fuzz_one_p (popsC CE) (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallR d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_gA s' mo'.

Variable gnstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis HG : forall n mo rsp mo' evs,
  gnstep n mo rsp mo' evs -> nsafe n mo /\ no_enomemG n mo /\ nstep n mo rsp mo' evs.

(** SIM_W at E0's plain instance and reference, at every ceiling. *)
Theorem SIM_W_of_SIMW_ALL : forall CE : Ceiling, SIM_W (popsC CE) gfuel gnstep rcallR.
Proof.
  intros CE out d s mo w tr r s' mo' w' Hd Hmi Hh Hpre Hp.
  exact (SIMW_ALL CE out d s mo w tr r s' mo' w' Hd Hpre (wpathA_PnG gnstep HG _ _ _ _ _ _ _ Hmi Hh Hp)).
Qed.

End SimW.
