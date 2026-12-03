(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudLift.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ArmBudS.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation ASTX := (arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
  #[local] Abbreviation ASTB := (arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
  #[local] Abbreviation BK := (bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation BKK := (blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Lemma arm_postS_frame : forall F k d m sv gp tp rcv d4 s' ms',
      arm_postS librep hp F k d m sv gp tp (rcv, d4) s' ms' -> arm_frame d d4.
  Proof using Type.
    intros F k d m sv gp tp rcv d4 s' ms' PO. unfold arm_postS in PO.
    repeat match type of PO with ex _ => destruct PO as [? PO] end.
    destruct PO as (_ & _ & _ & _ & _ & _ & _ & AF). exact AF.
  Qed.

  Theorem arm_stmtSxB_of : forall (PS : DS -> Prop) k,
    (forall F d s m, MemInvS librep hp F d s m -> PS d) -> ASTX k -> BK PS k -> BKK PS k -> ASTB k.
  Proof using Type.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtSxB.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GR XK BPRE.    
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (implM_tall_and psegsS _ _ _
                (fun p : (Z * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                 /\ dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + eapply tall_and2.
        * apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP].
        * apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP| exact KP].
    - intros [rcv d'] s' ms' [PO [BD KD]]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      pose proof (af_steps _ _ (arm_postS_frame _ _ _ _ _ _ _ _ _ _ _ PO)) as ES.
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|]. rewrite ES. unfold BUD_W, BUD_F. lia.
  Qed.

  Theorem arm_stmtSxB_of0 : forall k, ASTX k -> BK (fun _ => True) k -> BKK (fun _ => True) k -> ASTB k.
  Proof using Type. intros k AX BKk BKKk. exact (arm_stmtSxB_of (fun _ => True) k (fun _ _ _ _ _ => I) AX BKk BKKk). Qed.
End ArmBudS.
