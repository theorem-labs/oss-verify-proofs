(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiPLem to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_infl_c_pure.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition hide (P : Prop) : Prop := P.

Lemma apart_of_pointwise : forall A n B k, 0 < n -> 0 < k ->
  (forall a, A <= a < A + n -> ~ (B <= a < B + k)) -> A + n <= B \/ B + k <= A.
Proof.
  intros A n B k N K H. destruct (Z_le_dec (A + n) B) as [L|L]; [left; exact L|].
  destruct (Z_le_dec (B + k) A) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max A B)); lia.
Qed.

Lemma m32_small : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
Proof.
  intros x H. unfold DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small; lia.
Qed.

Section LP.
  Context {rc : runConstT}.
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegsS (fun ms' => implM psegsS c s Q ms') ms -> implM psegsS c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
  Lemma implM_getD' : forall {A} (f : DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj A) d s Q ms,
    implM psegsS (f d d) s Q ms -> implM psegsS (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.
  Lemma implM_ret_then : forall {B} (X : unit -> MDZ B) d s Q ms,
    implM psegsS (X tt d) s Q ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B X d s Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d) /\ s' = s /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
  Lemma implM_modify_ret' : forall {B} (f : DS -> DS) (b : B) d s (Q : B * DS -> PState -> machine_state -> Prop) ms,
    evt psegsS (Q (b, f d) s) ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.
  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.
  Lemma sd_alloc_n_selfx : forall (d : DS) x, sd_alloc_n d x = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d x)).
  Proof. intros [] x; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegsS m A cs -> munch W m m' -> wmono psegsS m m' -> disjoint_from W A n -> rw_cells psegsS m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.
  Lemma implMD_bind_cps : forall {A B} (mm : MDZ A) (k : A -> MDZ B) d s Q ms,
    implM psegsS (mm d) s (fun pr s' ms' => implM psegsS (k (fst pr) (snd pr)) s' Q ms') ms -> implM psegsS (bindD mm k d) s Q ms.
  Proof. intros A B mm k d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.
  Lemma implM_modify_seq : forall {B} (f : DS -> DS) (X : unit -> MDZ B) d s Q ms,
    implM psegsS (X tt (f d)) s Q ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B f X d s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.

   
  Lemma rclient_below_or_above : forall st LB m SP A n, RHEAP st LB m -> rclient_range LB SP A n ->
    SP <= A \/ A + n <= ATOP.
  Proof.
    intros st LB m SP A n HP [H|[H|(b & Hb & H1 & H2)]].
    - left; lia.
    - right. destruct H as (H1 & H2 & _). pose proof (@ATOP_lo rc). lia.
    - right. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
  Qed.

  Lemma fresh_apart : forall st LB (m : mem) q A n SP R k, RHEAP st ((q, A, n) :: LB) m -> rclient_range LB SP R k ->
    0 <= k -> ATOP <= SP -> (A + n <= R \/ R + k <= A).
  Proof.
    intros st LB m q A n SP R k HP HR K0 AS.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, n) HP (or_introl eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *.
    destruct HR as [H|[H|(b & Hb & H1 & H2)]].
    - left; lia.
    - destruct H as (H1 & H2 & _). lia.
    - pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : blk_id (q, A, n) <> blk_id b) by (intros E; apply NI; rewrite E; apply in_map; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.

   
  Lemma fresh_apart_addr : forall st LB (m : mem) q A n SP a, RHEAP st ((q, A, n) :: LB) m -> rclient_addr LB SP a ->
    ATOP <= SP -> ~ (A <= a < A + n).
  Proof.
    intros st LB m q A n SP a HP HC AS.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, n) HP (or_introl eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *.
    destruct HC as [H|[[H1 H2]|(b & Hb & Hr)]].
    - lia.
    - lia.
    - pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : blk_id (q, A, n) <> blk_id b) by (intros E; apply NI; rewrite E; apply in_map; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.
End LP.
