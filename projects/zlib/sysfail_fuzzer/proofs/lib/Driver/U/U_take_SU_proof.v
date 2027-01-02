(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_take_SU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Lemma take_w_twin : forall v payload cap, H_take.take_w v payload cap =
  (if u16_pc v payload <? mv_frame_end v then Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - u16_pc v payload) else 0).
Proof. intros v payload cap. unfold H_take.take_w. reflexivity. Qed.
Lemma take_vmc_twin : forall v payload cap, H_take.take_vmc v payload cap = set_pc v (u16_pc v payload + H_take.take_w v payload cap).
Proof. intros v payload cap. unfold H_take.take_vmc. reflexivity. Qed.

Lemma U_dsl_take_SU_proof : U_dsl_take_SU_stmt.
Proof.
  unfold U_dsl_take_SU_stmt. intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  vat_open V.
  unfold SU_DSL_TAKE.
   
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsUS mx vA v) by (vat_close; exact V) end. clear V.
  call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
  rename PC into V. clear POST. rename MI0 into MI.
   
  zstep. zstep. zstep.
  match type of V with VAT psegsUS _ _ ?vv => set (v1 := vv) in V end.
  call (dsl_u8_spec vA v1 payload); [exact V| exact PB| exact MI| |].
  { subst v1. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
  rename PC into V. clear POST. rename MI0 into MI.
  vat_open V.
   
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
  zstep. zstep. zstep.
  destruct (Z.ltb_spec pc2 (mv_frame_end v)) as [LT|GE].
  -  
    br_f K1. clear K1.
     
    zstep. zstep. zstep. zstep. br_f K2. clear K2.
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (pc2 + mv_prog v)) by lia.
    zstep. br_f K3. clear K3.
     
    zstep. zstep. zstep. rewrite (shl_mod64_small b 8) by lia. rewrite (lor_pow2 8 a b) by lia.
     
    zstep. zstep. rewrite H_bounded.v_remuw_small by lia.
    pose proof (Z.mod_pos_bound (a + b * 256) (cap + 1) ltac:(lia)) as WB.
     
    zstep.
    remember (Z.min ((a + b * 256) mod (cap + 1)) (mv_frame_end v - pc2)) as w eqn:Ew.
    assert (Hw : 0 <= w /\ pc2 + w <= mv_frame_end v /\ w <= cap) by (subst w; lia).
    assert (TW : H_take.take_w v payload cap = w).
    { rewrite take_w_twin. unfold u16_pc, u16_val, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
      replace (a + 256 * b) with (a + b * 256) by lia. exact (eq_sym Ew). }
    assert (TP : take_ptrSU v payload = mv_prog v + pc2).
    { unfold take_ptrSU, u16_pc, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). reflexivity. }
    assert (TV : H_take.take_vmc v payload cap = set_pc v (pc2 + w)).
    { rewrite take_vmc_twin, TW. unfold u16_pc, u16_fun. rewrite H1, H2. reflexivity. }
    destruct (Z.ltb_spec (mv_frame_end v - pc2) ((a + b * 256) mod (cap + 1))) as [AW|WA].
    + br_t K4. clear K4.
      replace (Z_to_bv 64 (mv_frame_end v - pc2)) with (Z_to_bv 64 w) by (f_equal; lia).
       
      zstep. zstep. rewrite (land7_mod8 OA) by lia. zstep. zstep. br_t K5. clear K5.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. unfold U_dsl_take_SU_post. do 7 eexists.
      split; [rewrite TP, (Z.add_comm (mv_prog v) pc2); reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [rewrite TV; vat_close; replace (pc2 + w) with (w + pc2) by lia; exact V|].
      split; [exact PB|]. split; [exact ST|]. rewrite TW. exact OC.
    + br_f K4. clear K4. zstep.
      replace (Z_to_bv 64 ((a + b * 256) mod (cap + 1))) with (Z_to_bv 64 w) by (f_equal; lia).
      zstep. zstep. rewrite (land7_mod8 OA) by lia. zstep. zstep. br_t K5. clear K5.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. unfold U_dsl_take_SU_post. do 7 eexists.
      split; [rewrite TP, (Z.add_comm (mv_prog v) pc2); reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [rewrite TV; vat_close; replace (pc2 + w) with (w + pc2) by lia; exact V|].
      split; [exact PB|]. split; [exact ST|]. rewrite TW. exact OC.
  -  
    br_t K1. clear K1.
    zstep. rewrite (land7_mod8 OA) by lia. zstep. br_f K2. clear K2.
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    assert (TW : H_take.take_w v payload cap = 0).
    { rewrite take_w_twin. unfold u16_pc, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). reflexivity. }
    assert (TP : take_ptrSU v payload = SU_EMPTY_STR).
    { unfold take_ptrSU, u16_pc, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). reflexivity. }
    assert (TV : H_take.take_vmc v payload cap = set_pc v pc2).
    { rewrite take_vmc_twin, TW, Z.add_0_r. unfold u16_pc, u16_fun. rewrite H1, H2. reflexivity. }
    apply evt_done. unfold U_dsl_take_SU_post. do 7 eexists.
    split; [rewrite TP; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [rewrite TV; vat_close; exact V|].
    split; [exact PB|]. split; [exact ST|]. rewrite TW. exact OC.
Qed.
