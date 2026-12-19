(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.openssl.bndiv.lib.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.openssl.bndiv.lib.AS Require Import AsanAcct.
From OSSVerify.Proofs.openssl.bndiv.lib Require Import A.Layout A.Shadow A.RT_iface B.R_sizeclass A.R_cache_defs A.R_prim_defs A.R_glue_defs A.R_thread
  A.R_depot_defs A.R_quar_defs A.R_qdorec A.R_qcbrec A.RT_state A.RT_rep A.RT_freestate A.RT_geo0 A.RT_drain_defs A.RT_drain_ldefs A.RT_drain_istmt A.RT_refreeG A.RT_redrain_ldefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Definition item_post_r (p : dlp) (j : list byte) (b : Z) (ib : nat) (ents : list (Z * Z)) (i : nat) (rest : list batch) : config -> Prop :=
  fun cf => exists Σk' : rtsA, ASTA RTA Σk' (dl_PMc p) (dl_N_r p j b ents i rest Σk') cf
    /\ (rt_wfP Σk' ((b, skipn (S i) ents) :: rest) /\ dl_sig_r p Σk' /\ nth_error (r_st (pr Σk' 24)) ib = Some CkBatch).

Definition item_stmt_r (p : dlp) : Prop :=
  forall (j : list byte) (Σk : rtsA) (b : Z) (ib : nat) (ents : list (Z * Z)) (i : nat) (rest : list batch),
  (i < length ents)%nat -> rt_wfP Σk ((b, skipn i ents) :: rest) -> dl_sig_r p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  cps asegs (ASTA RTA Σk (dl_PMc p) (dl_Q_r p j b ents i rest Σk)) (item_post_r p j b ib ents i rest).

Definition item_prim_stmt_r (p : dlp) : Prop :=
  forall (j : list byte) (Σk : rtsA) (b : Z) (ib : nat) (ents : list (Z * Z)) (i : nat) (rest : list batch) (c : Z) (ic : nat) (n : Z),
  (i < length ents)%nat -> rt_wfP Σk ((b, skipn i ents) :: rest) -> dl_sig_r p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  1 <= c <= 31 -> nth_error (r_st (pr Σk c)) ic = Some (CkQuar n) ->
  nth i ents (0, 0) = (p_abeg (l_SB (lay Σk)) c ic + rz_size n - 16, n) ->
  cps asegs (ASTA RTA Σk (dl_PMc p) (dl_Q_r p j b ents i rest Σk)) (item_post_r p j b ib ents i rest).

Definition item_sec_stmt_r (p : dlp) : Prop :=
  forall (j : list byte) (Σk : rtsA) (b : Z) (ib : nat) (ents : list (Z * Z)) (i : nat) (rest : list batch) (k : nat) (s : secst),
  (i < length ents)%nat -> rt_wfP Σk ((b, skipn i ents) :: rest) -> dl_sig_r p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  nth_error (sec Σk) k = Some s -> s_quar s = true -> nth i ents (0, 0) = (s_mb s + 6128, s_n s) ->
  cps asegs (ASTA RTA Σk (dl_PMc p) (dl_Q_r p j b ents i rest Σk)) (item_post_r p j b ib ents i rest).

Definition batch_stmt_r (p : dlp) : Prop :=
  forall (j : list byte) (Σk : rtsA) (b : Z) (ib : nat) (ents : list (Z * Z)) (rest : list batch),
  rt_wfP Σk ((b, []) :: rest) -> dl_sig_r p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  cps asegs (ASTA RTA Σk (dl_PMc p) (dl_D_r p j b ents rest Σk))
    (fun cf => exists Σk' : rtsA, ASTA RTA Σk' (dl_PMc p) (dl_B_r p j rest Σk') cf /\ (rt_wfP Σk' rest /\ dl_sig_r p Σk')).
