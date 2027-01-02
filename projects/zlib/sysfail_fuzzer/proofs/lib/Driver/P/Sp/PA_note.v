(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate PA_note to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ANote.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvSc librep hp).

   
  Lemma vnote_rel : forall PAY CFG (d : DS) c (fold : bool) l,
    vm_rel hp PAY CFG d c ->
    vm_rel hp PAY CFG (vnote_d fold l d) (vnote_vmc_f fold l c (zlength l) (vnote_emitted c (zlength l))).
  Proof.
    intros PAY CFG d c fold l REL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    unfold vnote_d, vnote_vmc_f, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23.
    pose proof REL as RR. unfold vm_rel in RR |- *.
    destruct (d_terse d) eqn:TE; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRep.zb Z.eqb andb negb].
    - destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
    - destruct (Z.leb_spec (d_out_written d + zlength l) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength l) with false by (symmetry; apply Z.ltb_ge; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
      + replace (262144 <? d_out_written d + zlength l) with true by (symmetry; apply Z.ltb_lt; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
  Qed.

  Lemma vnote_wf : forall (d : DS) fold l, vm_wf d -> 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> vm_wf (vnote_d fold l d).
  Proof.
    intros d fold l WF LL OBR. pose proof (fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_d. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbn; rewrite ?TE; try assumption; try Lia.lia; destruct fold; cbn -[fnv_fold Z.add zlength]; try assumption; Lia.lia.
  Qed.
End ANote.
