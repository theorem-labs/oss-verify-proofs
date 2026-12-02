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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_u16_SU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma U_dsl_u16_SU_proof : U_dsl_u16_SU_stmt.
Proof.
  unfold U_dsl_u16_SU_stmt. intros until x31. intros V PB MI PRE ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  vat_open V.
  unfold SU_DSL_U16.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
   
  zstep. zstep.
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
   
  zstep. zstep.
  rewrite (Z.shiftl_mul_pow2 b 8) by lia. rewrite (swrap32_id (b * 2^8)) by lia.
  rewrite (Z.mod_small (b * 2^8) 18446744073709551616) by lia. rewrite (lor_pow2 8 a b) by lia.
   
  vat_open V. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
  apply evt_done. unfold dsl_u16_post_SU. do 7 eexists.
  split. { unfold u16_val, u16_fun. rewrite H1, H2. cbn [fst].
           replace (a + 256 * b) with (a + b * 2^8) by lia. reflexivity. }
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
  unfold u16_pc, u16_fun. rewrite H1, H2. cbn [snd]. vat_close. exact V.
Qed.

 
Lemma bounded_val_eq : forall v payload cap a b pc1 pc2,
  obyte (mv_frame_end v) payload (mv_pc v) = (a, pc1) -> obyte (mv_frame_end v) payload pc1 = (b, pc2) ->
  H_bounded.bounded_val v payload cap = (a + b * 2^8) mod (H_bounded.cap_clamp cap + 1).
Proof.
  intros v payload cap a b pc1 pc2 E1 E2. unfold H_bounded.bounded_val, u16_val, u16_fun. rewrite E1, E2. cbn [fst].
  f_equal. lia.
Qed.
Lemma cap_clamp_lt : forall cap, cap < 65536 -> H_bounded.cap_clamp cap = cap.
Proof. intros cap H. unfold H_bounded.cap_clamp, H_bounded.DSL_BUF_MAX. destruct (Z.ltb_spec 65536 cap); lia. Qed.
Lemma cap_clamp_ge : forall cap, 65536 <= cap -> H_bounded.cap_clamp cap = 65536.
Proof. intros cap H. unfold H_bounded.cap_clamp, H_bounded.DSL_BUF_MAX. destruct (Z.ltb_spec 65536 cap); lia. Qed.

Lemma U_dsl_bounded_SU_proof : U_dsl_bounded_SU_stmt.
Proof.
  unfold U_dsl_bounded_SU_stmt. intros until x31. intros V PB MI PRE CAP ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  vat_open V.
  unfold SU_DSL_BOUNDED.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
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
   
  zstep. zstep. zstep.
  rewrite (shl_mod64_small b 8) by lia. rewrite (lor_pow2 8 a b) by lia.
  pose proof (bounded_val_eq v payload cap a b pc1 pc2 H1 H2) as BV.
   
  zstep.
  destruct (Z_lt_dec cap 65536) as [CL|CL].
  - br_t K.
     
    zstep. zstep. rewrite H_bounded.v_remuw_small by lia.
     
    vat_open V. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. unfold dsl_u16_post_SU. do 7 eexists.
    split. { rewrite BV, (cap_clamp_lt cap) by lia. reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
    unfold u16_pc, u16_fun. rewrite H1, H2. cbn [snd]. vat_close. exact V.
  - br_f K.
     
    zstep. zstep. zstep. rewrite H_bounded.v_remuw_small by lia.
    vat_open V. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. unfold dsl_u16_post_SU. do 7 eexists.
    split. { rewrite BV, (cap_clamp_ge cap) by lia. reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
    unfold u16_pc, u16_fun. rewrite H1, H2. cbn [snd]. vat_close. exact V.
Qed.
