(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import u32_siteS.
Import ListNotations.
Open Scope Z_scope.

 
Lemma u32_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u32_fun fe payload pc0) < 2 ^ 32 /\ pc0 <= snd (u32_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u32_fun.
  pose proof (u16_bounds fe payload pc0 H0) as [R1 P1].
  destruct (u16_fun fe payload pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (u16_bounds fe payload pc1 ltac:(lia)) as [R2 P2].
  destruct (u16_fun fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  cbn [fst snd]. change (2 ^ 32) with 4294967296. lia.
Qed.

Lemma P_dsl_u32_S : P_dsl_u32_S_stmt.
Proof.
  unfold P_dsl_u32_S_stmt. intros until x31. intros V PB MI PRE ST LO SEPV SEPP.
  pose proof PRE as (WF & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe.
  unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold S_DSL_U32. vat_open V.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
   
  zstep. vfold vA v V.
  call (P_dsl_u16_spec vA v payload); [exact V| exact PB| exact MI| exact PRE|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m2.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1].
  destruct (u16_fun (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in R1, P1, V |- *.
   
  zstep. zstep. zstep.
  call (P_dsl_u16_spec vA (set_pc v pc1) payload); [exact V| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m3. vmcbn. vmcbn_in V.
  pose proof (u16_bounds (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2].
  destruct (u16_fun (mv_frame_end v) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in R2, P2, V |- *.
   
  zstep. zstep. zstep. zstep.
  rewrite (shl_mod64_small b 16) by lia. rewrite (lor_pow2 16 a b) by lia.
  rewrite (Z.mod_small (a + b * 2 ^ 16) 4294967296) by lia.
   
  zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evt_done. unfold P_dsl_u32_S_post. do 6 eexists.
  split. { unfold u32_fun. rewrite H1, H2. cbn [fst snd].
           replace (a + b * 65536) with (a + 65536 * b) by lia. reflexivity. }    
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
  unfold u32_fun. rewrite H1, H2. cbn [fst snd]. exact V.
Qed.
