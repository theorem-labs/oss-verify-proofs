(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: taken from AZ_seq_inl_initfse_S3.v of this folder: the definitions of [sq_inl_initfse_S3] and the tactic that closes its cases, unchanged; the tactic stands after the section, so that other files can use it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Spec Require Import FseNCount FseLemmas ZdFrame ZdFrameThm ZdDCtx ZdSeqTable AsanEmbed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Lib Require Import Tac Arr Bytes ZBridge.
From OSSVerify.Proofs.zstd.simple_decompress.lib.LibA Require Import ExecF StepF Shadow.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import FseWalkKit MemRange ZdSeqW ZdTbl KXExec KXSound KXFull KXBridge KXTac KXGo KXTree KXAuto KXMem KXMem2 KXPost KXGoF KXLean KXAsan KXAutoA KXUb KXUb2 SepHide.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import KXLean KXLeanAll.
From OSSVerify.Proofs.zstd.simple_decompress.lib.AsanT Require Import BImg RtCells ABase AZ_kit AZ_kx AZ_globals AZ_globalsR AZ_huf_iface AZ_seq_bit_iface.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import RunDraw.
Import ListNotations. Import KXS.
Open Scope Z_scope.
Set Warnings "-notation-for-abbreviation".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac kxa_norm ::= unfold shspan in *.
Ltac kx_pull ::= kx_pull1; kx_pull1.
Ltac kx_lia ::= kx_bv_ranges; solve [kx_lia_pruned].

Section CANSEC1. Context {rc : runConstT}.

Definition sq_inl_initfse_S3_entry : Z := 0x8fcf0.
Definition sq_inl_initfse_S3_exit : Z := 0x8fe70.

Definition sq_inl_initfse_S3_post (ra sp gp tp t0 t1 t2 s0 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (FRB BD T SEQ n B tl : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 a4 a5 a6 a7 x7 m' cw' bc' jpad' ptr' st,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 FRB) a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 SBITMASK) (Z_to_bv 64 SEQ) (Z_to_bv 64 BD) (Z_to_bv 64 ASHOFF) s6 x7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 sq_inl_initfse_S3_exit) fc None m' (seg_rom bsegs)
    /\ munch [(BD, BD + 40); (BD + 72, BD + 88); (FRB + 72, FRB + 88); (FRB + 96, FRB + 104); (FRB + 152, FRB + 168)] m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' BD (sbd_cells cw' bc' jpad' ptr' SEQ)
    /\ rw_cells bsegs m' (BD + 72) [C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 (T + 8))]
    /\ rw_cells bsegs m' (FRB + 72) [C8 s9; C8 s8] /\ rw_cells bsegs m' (FRB + 96) [C8 (Z_to_bv 64 ASHOFF)]
    /\ rw_cells bsegs m' (FRB + 152) [C8 (Z_to_bv 64 SBITMASK); C8 t6] /\ x7 = s8
    /\ 0 <= st < 2^tl /\ 0 <= bc' <= B + 9 /\ bit_okS SEQ n bc' ptr'.

Definition sq_inl_initfse_S3_stmt_if (CND : Z -> Z -> Z -> Z -> Z -> Prop) : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 a2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (FRB BD T SEQ B bc ptr : Z) (cw st0 tb0 c72 c80 c96 c152 c160 : word) (jpad sqb : list byte)
         (k : seq_kind) (t : seq_table),
  rw_cells bsegs m BD (sbd_cells cw bc jpad ptr SEQ) -> rw_cells bsegs m (BD + 72) [C8 st0; C8 tb0] ->
  rw_cells bsegs m (FRB + 72) [C8 c72; C8 c80] -> rw_cells bsegs m (FRB + 96) [C8 c96] -> rw_cells bsegs m (FRB + 152) [C8 c152; C8 c160] ->
  bytes_at bsegs m T (map (Z_to_bv 8) (seq_table_bytes t)) -> seq_table_ok k t ->
  bytes_at bsegs m SEQ sqb ->
  4096 <= BD -> BD + 88 < 2^47 -> 4096 <= T -> T + 8 * (1 + 2^(st_log t)) < 2^47 ->
  4096 <= SEQ -> SEQ + Z.of_nat (length sqb) < 2^47 -> 1 <= Z.of_nat (length sqb) ->
  4096 <= FRB -> FRB + 168 < 2^47 ->
  BD mod 8 = 0 -> T mod 4 = 0 -> FRB mod 8 = 0 ->
  (BD + 88 <= SEQ \/ SEQ + Z.of_nat (length sqb) <= BD) -> (BD + 88 <= T \/ T + 8 * (1 + 2^(st_log t)) <= BD) ->
  (BD + 40 <= FRB + 72 \/ FRB + 88 <= BD) -> (BD + 88 <= FRB + 72 \/ FRB + 88 <= BD + 72) ->
  (BD + 40 <= FRB + 96 \/ FRB + 104 <= BD) -> (BD + 88 <= FRB + 96 \/ FRB + 104 <= BD + 72) ->
  (BD + 40 <= FRB + 152 \/ FRB + 168 <= BD) -> (BD + 88 <= FRB + 152 \/ FRB + 168 <= BD + 72) ->
  (FRB + 168 <= SEQ \/ SEQ + Z.of_nat (length sqb) <= FRB + 72) -> (FRB + 168 <= T \/ T + 8 * (1 + 2^(st_log t)) <= FRB + 72) ->
  0 <= bc <= B -> B <= 82 -> bit_okS SEQ (Z.of_nat (length sqb)) bc ptr ->
  app_blk BD (BD + 40) -> aro RNG m BD 40 -> app_blk (BD + 72) (BD + 88) -> aro RNG m (BD + 72) 16 ->
  app_blk (FRB + 72) (FRB + 88) -> rng RNG (FRB + 72) 16 -> app_blk (FRB + 96) (FRB + 104) -> rng RNG (FRB + 96) 8 ->
  app_blk (FRB + 152) (FRB + 168) -> rng RNG (FRB + 152) 16 ->
  aro RNG m SEQ (Z.of_nat (length sqb)) -> aro RNG m T (8 * (1 + 2^(st_log t))) -> aro_client RNG m ->
  art m -> mem_inv bsegs m ->
  CND bc (st_log t) ptr SEQ (Z.of_nat (length sqb)) ->
  evtF bsegs RNG (sq_inl_initfse_S3_post ra sp gp tp t0 t1 t2 s0 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc FRB BD T SEQ (Z.of_nat (length sqb)) B (st_log t) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 FRB) (Z_to_bv 64 (T + 4)) (Z_to_bv 64 (SEQ + 8)) a2 (Z_to_bv 64 T) a4 a5 a6 a7
               (Z_to_bv 64 SBITMASK) (Z_to_bv 64 SEQ) (Z_to_bv 64 BD) (Z_to_bv 64 ASHOFF) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 sq_inl_initfse_S3_entry) fc None m (seg_rom bsegs)).

Definition sq_inl_initfse_S3_stmt : Prop := sq_inl_initfse_S3_stmt_if (fun _ _ _ _ _ => True).

End CANSEC1.

Ltac sq_inl_initfse_S3_close :=
  apply evtF_done; unfold sq_inl_initfse_S3_post, sbd_cells;
  repeat (lazymatch goal with |- ex _ => eexists end);
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
  split; [match goal with H : rw_cells _ _ ?B (C8 _ :: C4 _ :: _) |- rw_cells _ _ ?B2 _ => constr_eq B B2; exact H end|];
  split; [match goal with H : rw_cells _ _ ?S [C8 _; C8 _] |- rw_cells _ _ ?S2 _ => constr_eq S S2; exact H end|];
  split; [match goal with H : rw_cells _ _ ?S [C8 _; C8 _] |- rw_cells _ _ ?S2 _ => constr_eq S S2; exact H end|];
  split; [match goal with H : rw_cells _ _ ?S [C8 _] |- rw_cells _ _ ?S2 _ => constr_eq S S2; exact H end|];
  split; [match goal with H : rw_cells _ _ ?S [C8 _; C8 _] |- rw_cells _ _ ?S2 _ => constr_eq S S2; exact H end|];
  split; [reflexivity|];
  split; [apply sland_mask_lt; lia|]; split; [lia|]; unfold bit_okS; intros; lia.

