(*                         for        (claim              ,            ,    ,    ):                          = the UBSan twin of
         's D17b/DP/Tr2/Sp/P_aflag.v (md5             ). The DP file restates, verbatim, the UBSan operand model
   (DU/Sp/U_u8, U_u32) and the UBSan flag model (DU/Sp/H_flag); on UBSan those ARE the originals, so nothing is restated
   (   ;       's note       ):
   - u8_val, u8_pc, u8_val_range, u8_pc_mono, u8_wf, u8_pre, u8_pre_next: D17b/DU/Sp/U_u8 (built), Exported through
     D17b/DU/Tr2/Sp/P_u16_u64; u8_val_obyte, u8_pc_obyte, obyte, obyte_range: D17b/DU/Sp/U_u32 (same way);
   - flag_bits, flag_nbits, flag_pc, flag_val, flag_vmc, flag_ok: the published UBSan site                                  
     (module D17b.DU.Tr2.Sites.dsl_flag_spec_r2,          ; H_flag's text), Exported here.
   Proved here over those definitions (no built UBSan twin; the DP file's proofs word for word): flag_ranges, flag_wf,
   flag_pre_next, srliw1_small, flag_ok_next. No statement differs from the DP file's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Export P_u16_u64.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Export dsl_flag_spec_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma flag_ranges : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v ->
  0 <= flag_bits v payload < 2^32 /\ 1 <= flag_nbits v < 2^32 /\ mv_pc v <= flag_pc v payload <= mv_frame_end v.
Proof.
  intros v payload WF LE. pose proof (wf_bits v WF) as Rb. pose proof (wf_nbits v WF) as Rn. unfold zu32 in Rb, Rn.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) LE) as [R1 P1].
  unfold flag_bits, flag_nbits, flag_pc. destruct (Z.eqb_spec (mv_nbits v) 0); lia.
Qed.

Lemma flag_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (flag_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (flag_ranges v payload WF LE) as (Rb & Rn & Rp). pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rfe.
  unfold flag_vmc. set (b := flag_bits v payload) in *. set (nb := flag_nbits v) in *. set (pc := flag_pc v payload) in *.
  assert (0 <= Z.shiftr b 1 < 2^32) by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  destruct WF; split; vmcbn; try assumption; unfold zu64, zu32 in *; lia.
Qed.

Lemma flag_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (flag_vmc v payload) payload.
Proof.
  intros vA v payload PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (flag_ranges v payload WF LE) as (Rb & Rn & Rp).
  split; [apply flag_wf; assumption|]. unfold flag_vmc. cbn. repeat split; try assumption; lia.
Qed.

Lemma srliw1_small : forall a, 0 <= a < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 a) 1) = Z.shiftr a 1.
Proof.
  intros a Ha. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). rewrite (Z.mod_small a) by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply swrap32_id. split; [apply Z.le_trans with 0; [lia | apply Z.div_pos; lia] | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flag_ok_next : forall v payload, flag_ok v -> mv_pc v <= mv_frame_end v -> flag_ok (flag_vmc v payload).
Proof.
  intros v payload [Hb Hn] LE. pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) LE) as [R1 _].
  unfold flag_ok, flag_vmc, flag_bits, flag_nbits. cbn. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.eqb_spec (mv_nbits v) 0); (split; [split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia] | lia]).
Qed.
