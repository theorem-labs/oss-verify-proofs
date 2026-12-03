(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate U_u8 to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_U8 : Z := AddrUS.f_dsl_u8.

 
Definition u8_val (v : vmc) (payload : list byte) : Z :=
  if mv_pc v <? mv_frame_end v then zbyte_at payload (mv_pc v) else 0.
Definition u8_pc (v : vmc) : Z :=
  if mv_pc v <? mv_frame_end v then mv_pc v + 1 else mv_pc v.

Lemma u8_val_range : forall v payload, 0 <= u8_val v payload < 256.
Proof. intros v payload. unfold u8_val. destruct (mv_pc v <? mv_frame_end v); [apply zbyte_at_range| lia]. Qed.

Lemma u8_pc_mono : forall v, mv_pc v <= mv_frame_end v -> mv_pc v <= u8_pc v <= mv_frame_end v.
Proof. intros v H. unfold u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. Qed.

Lemma u8_wf : forall v, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u8_pc v)).
Proof.
  intros v WF LE. pose proof (u8_pc_mono v LE). destruct WF; split; cbn; try assumption. unfold zu64 in *. lia.
Qed.

 
Definition u8_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ vA mod 8 = 0 /\ 0 < vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ 0 < mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Lemma u8_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u8_pc v)) payload.
Proof.
  intros vA v payload (WF & AL & VP & VB & PL & LE & FE & PP & SEP). pose proof (u8_pc_mono v LE).
  split; [apply u8_wf; assumption|]. cbn. repeat split; try assumption; lia.
Qed.

Definition dsl_u8_post (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u8_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsUS)
    /\ munch [(vA + 16, vA + 24)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ VAT psegsUS m' vA (set_pc v (u8_pc v)) /\ u8ro psegsUS m' (mv_prog v) payload.

Lemma dsl_u8_spec : forall (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> u8_pre vA v payload ->
  evt psegsUS (dsl_u8_post x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v payload m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros V PB MI (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
  unfold zu64 in Rpc, Rfe, Rpg.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  vat_open V.
  unfold U_DSL_U8.
   
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  -  
    br_f K1. clear K1.
     
    zstep. zstep. zstep. zstep.
     
    zstep. br_f K2. clear K2.
     
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + mv_pc v)) by lia.
    zstep. br_f K3. clear K3.
     
    zstep. br_f K4. clear K4.
     
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegsUS _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. zstep.
    apply evt_done. unfold dsl_u8_post. do 4 eexists.
    split. { unfold u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). rewrite ZB. reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| exact PB].
    unfold u8_pc. vat_close.
    replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). exact V.
  -  
    br_t K1. clear K1.
    zstep. zstep.
    apply evt_done. unfold dsl_u8_post. do 4 eexists.
    split. { unfold u8_val. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| exact PB].
    unfold u8_pc. vat_close.
    replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). exact V.
Qed.
