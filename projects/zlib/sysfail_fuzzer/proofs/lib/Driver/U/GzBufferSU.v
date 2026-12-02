(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferStmtP.
Import ListNotations.
Open Scope Z_scope.

Section GzBufferU.
   
  Variable ssegs : list Segment.
  Variable f_gzbuffer : Z.

  

  Definition gzbuffer_stmtSU : Prop :=
    forall (Q : machine_state -> Prop) (p mode size sz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv ssegs m ->
    0 <= sz < 2 ^ 32 ->
    (p = 0 \/ GzBufferStmtP.gzbuffer_cells ssegs m p mode size) ->
    (p = 0 \/ (0 < p /\ p mod 8 = 0)) ->
     
    (forall y11 y12 y13 y14 : word, GzBufferStmtP.gzbuffer_stores p mode size sz = false ->
       evt ssegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (GzBufferStmtP.gzbuffer_ret p mode size sz)) y11 y12 y13
                            y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (ret_pc x1) fc None m (seg_rom ssegs))) ->
     
    (forall (m' : word -> option byte) (y11 y12 y13 y14 : word), GzBufferStmtP.gzbuffer_stores p mode size sz = true ->
       rw_cells ssegs m' (p + 44) [C4 (Z_to_bv 64 (GzBufferS.gzbuffer_want sz))] -> munch [(p + 44, p + 48)] m m' ->
       wmono ssegs m m' -> mem_inv ssegs m' ->
       evt ssegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14
                            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (ret_pc x1) fc None m' (seg_rom ssegs))) ->
    evt ssegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (sx32 (Z_to_bv 64 sz)) x12
                         x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 f_gzbuffer) fc None m (seg_rom ssegs)).

   
  Lemma gzbuffer_U_of_plain :
    GzBufferStmtP.gzbuffer_stmtPS ssegs f_gzbuffer -> gzbuffer_stmtSU.
  Proof.
    intros H. unfold GzBufferStmtP.gzbuffer_stmtPS in H. unfold gzbuffer_stmtSU.
    intros Q p mode size sz m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 Hm Hsz Hc _ Hr Ha.
    exact (H Q p mode size sz m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
             x27 x28 x29 x30 x31 Hm Hsz Hc Hr Ha).
  Qed.
End GzBufferU.
