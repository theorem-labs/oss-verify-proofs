(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate PA_lib to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Section Run.
  Context {rc : runConstT}.
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegsUS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsUS (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.

  Lemma implMD_run : forall {A} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    evt psegsUS (Q (g d) st) ms -> implM psegsUS (f d) st Q ms.
  Proof. intros A f g d st Q ms RUN H. unfold implM. rewrite RUN. apply impl_ret_ok. destruct (g d). exact H. Qed.
End Run.

 
 
 
Section Pre.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    suactx_ok F ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *. pose proof SU_V_OFF_val as EVO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End Pre.
