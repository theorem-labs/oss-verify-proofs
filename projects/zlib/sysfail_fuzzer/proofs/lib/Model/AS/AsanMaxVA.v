(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: separate the native image values and relocate the AsanMaxVA proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AS/AsanMaxVA.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AsanMaxVAInstructionWords.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import PropExec CatExec CatSim SeqExec AgentLib AsanStartLoops.
 
Unset Lia Cache.
Unset Nia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

 

 
Definition W0 : bv 32 := AsanMaxVAInstructionWords.W0.
Definition D0 := AsanMaxVAInstructionWords.D0.
Global Opaque D0.
Definition E0 := AsanMaxVAInstructionWords.E0.
Global Opaque E0.
 
Definition W1 : bv 32 := AsanMaxVAInstructionWords.W1.
Definition D1 := AsanMaxVAInstructionWords.D1.
Global Opaque D1.
Definition E1 := AsanMaxVAInstructionWords.E1.
Global Opaque E1.
 
Definition W2 : bv 32 := AsanMaxVAInstructionWords.W2.
Definition D2 := AsanMaxVAInstructionWords.D2.
Global Opaque D2.
Definition E2 := AsanMaxVAInstructionWords.E2.
Global Opaque E2.
 
Definition W3 : bv 32 := AsanMaxVAInstructionWords.W3.
Definition D3 := AsanMaxVAInstructionWords.D3.
Global Opaque D3.
Definition E3 := AsanMaxVAInstructionWords.E3.
Global Opaque E3.
 
Definition W4 : bv 32 := AsanMaxVAInstructionWords.W4.
Definition D4 := AsanMaxVAInstructionWords.D4.
Global Opaque D4.
Definition E4 := AsanMaxVAInstructionWords.E4.
Global Opaque E4.
 
Definition W5 : bv 32 := AsanMaxVAInstructionWords.W5.
Definition D5 := AsanMaxVAInstructionWords.D5.
Global Opaque D5.
Definition E5 := AsanMaxVAInstructionWords.E5.
Global Opaque E5.
 
Definition W6 : bv 32 := AsanMaxVAInstructionWords.W6.
Definition D6 := AsanMaxVAInstructionWords.D6.
Global Opaque D6.
Definition E6 := AsanMaxVAInstructionWords.E6.
Global Opaque E6.
 
Definition W7 : bv 32 := AsanMaxVAInstructionWords.W7.
Definition D7 := AsanMaxVAInstructionWords.D7.
Global Opaque D7.
Definition E7 := AsanMaxVAInstructionWords.E7.
Global Opaque E7.
 
Definition W8 : bv 32 := AsanMaxVAInstructionWords.W8.
Definition D8 := AsanMaxVAInstructionWords.D8.
Global Opaque D8.
Definition E8 := AsanMaxVAInstructionWords.E8.
Global Opaque E8.
 
Definition W9 : bv 32 := AsanMaxVAInstructionWords.W9.
Definition D9 := AsanMaxVAInstructionWords.D9.
Global Opaque D9.
Definition E9 := AsanMaxVAInstructionWords.E9.
Global Opaque E9.
 
Definition W10 : bv 32 := AsanMaxVAInstructionWords.W10.
Definition D10 := AsanMaxVAInstructionWords.D10.
Global Opaque D10.
Definition E10 := AsanMaxVAInstructionWords.E10.
Global Opaque E10.
 
Definition W11 : bv 32 := AsanMaxVAInstructionWords.W11.
Definition D11 := AsanMaxVAInstructionWords.D11.
Global Opaque D11.
Definition E11 := AsanMaxVAInstructionWords.E11.
Global Opaque E11.
 
Definition W12 : bv 32 := AsanMaxVAInstructionWords.W12.
Definition D12 := AsanMaxVAInstructionWords.D12.
Global Opaque D12.
Definition E12 := AsanMaxVAInstructionWords.E12.
Global Opaque E12.
 
Definition W13 : bv 32 := AsanMaxVAInstructionWords.W13.
Definition D13 := AsanMaxVAInstructionWords.D13.
Global Opaque D13.
Definition E13 := AsanMaxVAInstructionWords.E13.
Global Opaque E13.
 
Definition W14 : bv 32 := AsanMaxVAInstructionWords.W14.
Definition D14 := AsanMaxVAInstructionWords.D14.
Global Opaque D14.
Definition E14 := AsanMaxVAInstructionWords.E14.
Global Opaque E14.
 
Definition W15 : bv 32 := AsanMaxVAInstructionWords.W15.
Definition D15 := AsanMaxVAInstructionWords.D15.
Global Opaque D15.
Definition E15 := AsanMaxVAInstructionWords.E15.
Global Opaque E15.
 
Definition W16 : bv 32 := AsanMaxVAInstructionWords.W16.
Definition D16 := AsanMaxVAInstructionWords.D16.
Global Opaque D16.
Definition E16 := AsanMaxVAInstructionWords.E16.
Global Opaque E16.
 
Definition W17 : bv 32 := AsanMaxVAInstructionWords.W17.
Definition D17 := AsanMaxVAInstructionWords.D17.
Global Opaque D17.
Definition E17 := AsanMaxVAInstructionWords.E17.
Global Opaque E17.
 
Definition W18 : bv 32 := AsanMaxVAInstructionWords.W18.
Definition D18 := AsanMaxVAInstructionWords.D18.
Global Opaque D18.
Definition E18 := AsanMaxVAInstructionWords.E18.
Global Opaque E18.
 
Definition W19 : bv 32 := AsanMaxVAInstructionWords.W19.
Definition D19 := AsanMaxVAInstructionWords.D19.
Global Opaque D19.
Definition E19 := AsanMaxVAInstructionWords.E19.
Global Opaque E19.
 
Definition W20 : bv 32 := AsanMaxVAInstructionWords.W20.
Definition D20 := AsanMaxVAInstructionWords.D20.
Global Opaque D20.
Definition E20 := AsanMaxVAInstructionWords.E20.
Global Opaque E20.
 
Definition W21 : bv 32 := AsanMaxVAInstructionWords.W21.
Definition D21 := AsanMaxVAInstructionWords.D21.
Global Opaque D21.
Definition E21 := AsanMaxVAInstructionWords.E21.
Global Opaque E21.
 
Definition W22 : bv 32 := AsanMaxVAInstructionWords.W22.
Definition D22 := AsanMaxVAInstructionWords.D22.
Global Opaque D22.
Definition E22 := AsanMaxVAInstructionWords.E22.
Global Opaque E22.
 
Definition W23 : bv 32 := AsanMaxVAInstructionWords.W23.
Definition D23 := AsanMaxVAInstructionWords.D23.
Global Opaque D23.
Definition E23 := AsanMaxVAInstructionWords.E23.
Global Opaque E23.
 
Definition W24 : bv 32 := AsanMaxVAInstructionWords.W24.
Definition D24 := AsanMaxVAInstructionWords.D24.
Global Opaque D24.
Definition E24 := AsanMaxVAInstructionWords.E24.
Global Opaque E24.
 
Definition W25 : bv 32 := AsanMaxVAInstructionWords.W25.
Definition D25 := AsanMaxVAInstructionWords.D25.
Global Opaque D25.
Definition E25 := AsanMaxVAInstructionWords.E25.
Global Opaque E25.
 
Definition W26 : bv 32 := AsanMaxVAInstructionWords.W26.
Definition D26 := AsanMaxVAInstructionWords.D26.
Global Opaque D26.
Definition E26 := AsanMaxVAInstructionWords.E26.
Global Opaque E26.
 
Definition W27 : bv 32 := AsanMaxVAInstructionWords.W27.
Definition D27 := AsanMaxVAInstructionWords.D27.
Global Opaque D27.
Definition E27 := AsanMaxVAInstructionWords.E27.
Global Opaque E27.
 
Definition W28 : bv 32 := AsanMaxVAInstructionWords.W28.
Definition D28 := AsanMaxVAInstructionWords.D28.
Global Opaque D28.
Definition E28 := AsanMaxVAInstructionWords.E28.
Global Opaque E28.
 
Definition W29 : bv 32 := AsanMaxVAInstructionWords.W29.
Definition D29 := AsanMaxVAInstructionWords.D29.
Global Opaque D29.
Definition E29 := AsanMaxVAInstructionWords.E29.
Global Opaque E29.
 
Definition W30 : bv 32 := AsanMaxVAInstructionWords.W30.
Definition D30 := AsanMaxVAInstructionWords.D30.
Global Opaque D30.
Definition E30 := AsanMaxVAInstructionWords.E30.
Global Opaque E30.
 
Definition W31 : bv 32 := AsanMaxVAInstructionWords.W31.
Definition D31 := AsanMaxVAInstructionWords.D31.
Global Opaque D31.
Definition E31 := AsanMaxVAInstructionWords.E31.
Global Opaque E31.
 
Definition W32 : bv 32 := AsanMaxVAInstructionWords.W32.
Definition D32 := AsanMaxVAInstructionWords.D32.
Global Opaque D32.
Definition E32 := AsanMaxVAInstructionWords.E32.
Global Opaque E32.
 
Definition W33 : bv 32 := AsanMaxVAInstructionWords.W33.
Definition D33 := AsanMaxVAInstructionWords.D33.
Global Opaque D33.
Definition E33 := AsanMaxVAInstructionWords.E33.
Global Opaque E33.
 
Definition W34 : bv 32 := AsanMaxVAInstructionWords.W34.
Definition D34 := AsanMaxVAInstructionWords.D34.
Global Opaque D34.
Definition E34 := AsanMaxVAInstructionWords.E34.
Global Opaque E34.
 
Definition W35 : bv 32 := AsanMaxVAInstructionWords.W35.
Definition D35 := AsanMaxVAInstructionWords.D35.
Global Opaque D35.
Definition E35 := AsanMaxVAInstructionWords.E35.
Global Opaque E35.
 
Definition W36 : bv 32 := AsanMaxVAInstructionWords.W36.
Definition D36 := AsanMaxVAInstructionWords.D36.
Global Opaque D36.
Definition E36 := AsanMaxVAInstructionWords.E36.
Global Opaque E36.
 
Definition W37 : bv 32 := AsanMaxVAInstructionWords.W37.
Definition D37 := AsanMaxVAInstructionWords.D37.
Global Opaque D37.
Definition E37 := AsanMaxVAInstructionWords.E37.
Global Opaque E37.
 
Definition W38 : bv 32 := AsanMaxVAInstructionWords.W38.
Definition D38 := AsanMaxVAInstructionWords.D38.
Global Opaque D38.
Definition E38 := AsanMaxVAInstructionWords.E38.
Global Opaque E38.
 
Definition W39 : bv 32 := AsanMaxVAInstructionWords.W39.
Definition D39 := AsanMaxVAInstructionWords.D39.
Global Opaque D39.
Definition E39 := AsanMaxVAInstructionWords.E39.
Global Opaque E39.
 
Definition W40 : bv 32 := AsanMaxVAInstructionWords.W40.
Definition D40 := AsanMaxVAInstructionWords.D40.
Global Opaque D40.
Definition E40 := AsanMaxVAInstructionWords.E40.
Global Opaque E40.
 
Definition W41 : bv 32 := AsanMaxVAInstructionWords.W41.
Definition D41 := AsanMaxVAInstructionWords.D41.
Global Opaque D41.
Definition E41 := AsanMaxVAInstructionWords.E41.
Global Opaque E41.
 
Definition W42 : bv 32 := AsanMaxVAInstructionWords.W42.
Definition D42 := AsanMaxVAInstructionWords.D42.
Global Opaque D42.
Definition E42 := AsanMaxVAInstructionWords.E42.
Global Opaque E42.
 
Definition W43 : bv 32 := AsanMaxVAInstructionWords.W43.
Definition D43 := AsanMaxVAInstructionWords.D43.
Global Opaque D43.
Definition E43 := AsanMaxVAInstructionWords.E43.
Global Opaque E43.
 
Definition W44 : bv 32 := AsanMaxVAInstructionWords.W44.
Definition D44 := AsanMaxVAInstructionWords.D44.
Global Opaque D44.
Definition E44 := AsanMaxVAInstructionWords.E44.
Global Opaque E44.
Definition MAXVA_WORDS : list (bv 32) := [W0; W1; W2; W3; W4; W5; W6; W7; W8; W9; W10; W11; W12; W13; W14; W15; W16; W17; W18; W19; W20; W21; W22; W23; W24; W25; W26; W27; W28; W29; W30; W31; W32; W33; W34; W35; W36; W37; W38; W39; W40; W41; W42; W43; W44].

 
Lemma step_or_at : forall segs regs pc mem rom w rd rs1 rs2 v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_OR rd rs1 rs2, 4%Z) -> bv_eqb rd 0 = false ->
  v_or (getr regs rs1) (getr regs rs2) = v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk (mkst (regupd regs rd v) (v_addi pc 4) mem rom).
Proof. intros * Hf He Hd Hrd Hv. rewrite (step_or segs regs pc mem rom w rd rs1 rs2 Hf He Hd). rewrite Hrd, Hv. reflexivity. Qed.
Lemma step_and_at : forall segs regs pc mem rom w rd rs1 rs2 v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_AND rd rs1 rs2, 4%Z) -> bv_eqb rd 0 = false ->
  v_and (getr regs rs1) (getr regs rs2) = v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk (mkst (regupd regs rd v) (v_addi pc 4) mem rom).
Proof. intros * Hf He Hd Hrd Hv. rewrite (step_and segs regs pc mem rom w rd rs1 rs2 Hf He Hd). rewrite Hrd, Hv. reflexivity. Qed.
Lemma step_sll_at : forall segs regs pc mem rom w rd rs1 rs2 v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SLL rd rs1 rs2, 4%Z) -> bv_eqb rd 0 = false ->
  v_sll (getr regs rs1) (getr regs rs2) = v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk (mkst (regupd regs rd v) (v_addi pc 4) mem rom).
Proof. intros * Hf He Hd Hrd Hv. rewrite (step_sll segs regs pc mem rom w rd rs1 rs2 Hf He Hd). rewrite Hrd, Hv. reflexivity. Qed.
Lemma step_subw_at : forall segs regs pc mem rom w rd rs1 rs2 v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 ALU_SUB rd rs1 rs2, 4%Z) -> bv_eqb rd 0 = false ->
  v_subw (getr regs rs1) (getr regs rs2) = v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk (mkst (regupd regs rd v) (v_addi pc 4) mem rom).
Proof. intros * Hf He Hd Hrd Hv. rewrite (step_subw segs regs pc mem rom w rd rs1 rs2 Hf He Hd). rewrite Hrd, Hv. reflexivity. Qed.

 
Definition topfull (k : Z) (v : Z) : Prop :=
  0 <= v /\ (forall i, 47 - k <= i <= 46 -> Z.testbit v i = true) /\ (forall i, 47 <= i -> Z.testbit v i = false).

Lemma topfull_init : forall x, 2 ^ 46 <= x < 2 ^ 47 -> topfull 1 x.
Proof.
  intros x Hx. split; [lia|]. split.
  - intros i Hi. assert (i = 46) by lia. subst i. apply Z.testbit_true; [lia|].
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    replace (x / 2 ^ 46) with 1 by nia. reflexivity.
  - intros i Hi. apply Z.testbit_false; [lia|].
    assert (Hp : 2 ^ 47 <= 2 ^ i) by (apply Z.pow_le_mono_r; lia).
    rewrite Z.div_small by lia. reflexivity.
Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma topfull_step : forall k j v, 1 <= j <= k -> topfull k v -> topfull (Z.min (k + j) 47) (Z.lor v (Z.shiftr v j)).
Proof.
  intros k j v Hj (H0 & H1 & H2). split; [|split].
  - apply Z.lor_nonneg. split; [exact H0 | apply Z.shiftr_nonneg; exact H0].
  - intros i Hi. rewrite Z.lor_spec. destruct (Z_le_dec (47 - k) i) as [Hle|Hgt].
    + rewrite (H1 i) by lia. reflexivity.
    + rewrite Z.shiftr_spec by lia. rewrite (H1 (i + j)) by lia. apply orb_true_r.
  - intros i Hi. rewrite Z.lor_spec, Z.shiftr_spec by lia. rewrite (H2 i), (H2 (i + j)) by lia. reflexivity.
Qed.

Lemma topfull_all : forall v, topfull 47 v -> v = 2 ^ 47 - 1.
Proof.
  intros v (H0 & H1 & H2). apply Z.bits_inj'. intros i Hi.
  change (2 ^ 47 - 1) with (Z.ones 47).
  destruct (Z_lt_dec i 47) as [Hlt|Hge].
  - rewrite Z.ones_spec_low by lia. apply H1. lia.
  - rewrite Z.ones_spec_high by lia. apply H2. lia.
Qed.

 
Lemma u_orsrl : forall (a : word) (j : Z), 0 <= j ->
  bv_unsigned (v_or a (v_srli a j)) = Z.lor (bv_unsigned a) (Z.shiftr (bv_unsigned a) j).
Proof.
  intros a j Hj. pose proof (u64_range a) as Ra.
  assert (Hs : 0 <= Z.shiftr (bv_unsigned a) j < 2 ^ 64).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 j ltac:(lia) Hj) as Hp.
    split; [apply Z.div_pos; lia|]. apply Z.le_lt_trans with (bv_unsigned a); [|lia].
    apply Z.div_le_upper_bound; [lia|]. nia. }
  unfold v_or, v_srli. rewrite (u64_lit (Z.shiftr (bv_unsigned a) j)) by lia.
  apply u64_lit. apply Z_lor_range; lia.
Qed.


Lemma smear47 : forall x : word, 2 ^ 46 <= bv_unsigned x < 2 ^ 47 ->
  (v_or (v_or (v_or (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) (v_srli (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) 8)) (v_srli (v_or (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) (v_srli (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) 8)) 16)) (v_srli (v_or (v_or (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) (v_srli (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) 8)) (v_srli (v_or (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) (v_srli (v_or (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) (v_srli (v_or (v_or x (v_srli x 1)) (v_srli (v_or x (v_srli x 1)) 2)) 4)) 8)) 16)) 32)) = Z_to_bv 64 0x7fffffffffff.
Proof.
  intros x Hx.
  set (s1 := v_or x (v_srli x 1)). set (s2 := v_or s1 (v_srli s1 2)). set (s3 := v_or s2 (v_srli s2 4)).
  set (s4 := v_or s3 (v_srli s3 8)). set (s5 := v_or s4 (v_srli s4 16)).
  pose proof (topfull_init _ Hx) as T0.
  pose proof (topfull_step 1 1 _ ltac:(lia) T0) as T1. rewrite <- (u_orsrl x 1) in T1 by lia. fold s1 in T1. change (Z.min (1 + 1) 47) with 2 in T1.
  pose proof (topfull_step 2 2 _ ltac:(lia) T1) as T2. rewrite <- (u_orsrl s1 2) in T2 by lia. fold s2 in T2. change (Z.min (2 + 2) 47) with 4 in T2.
  pose proof (topfull_step 4 4 _ ltac:(lia) T2) as T3. rewrite <- (u_orsrl s2 4) in T3 by lia. fold s3 in T3. change (Z.min (4 + 4) 47) with 8 in T3.
  pose proof (topfull_step 8 8 _ ltac:(lia) T3) as T4. rewrite <- (u_orsrl s3 8) in T4 by lia. fold s4 in T4. change (Z.min (8 + 8) 47) with 16 in T4.
  pose proof (topfull_step 16 16 _ ltac:(lia) T4) as T5. rewrite <- (u_orsrl s4 16) in T5 by lia. fold s5 in T5. change (Z.min (16 + 16) 47) with 32 in T5.
  pose proof (topfull_step 32 32 _ ltac:(lia) T5) as T6. rewrite <- (u_orsrl s5 32) in T6 by lia. change (Z.min (32 + 32) 47) with 47 in T6.
  apply topfull_all in T6. apply bv_eq. rewrite T6. reflexivity.
Qed.

 
Local Ltac greg := repeat first [ rewrite getr_same by reg_neq_tac | rewrite getr_other by reg_neq_tac ]; rewrite ?getr_zero.
Local Ltac wlit := greg; first [ reflexivity | apply bv_eq; vm_compute; reflexivity ].

Section Block.
  Variable SEGS : list Segment.
  Variable x : Z.
  Hypothesis Hx : 0 <= x /\ x + 180 < 2 ^ 64.
  Hypothesis CODE : forall i, (i < 45)%nat -> fetch_word SEGS (Z_to_bv 64 (x + 4 * Z.of_nat i)) = Some (nth i MAXVA_WORDS W0).

  Definition maxva_post (regs regs' : bvmap 5 word) : Prop :=

    getr regs' 10 = Z_to_bv 64 0x7fffffffffff /\ getr regs' 11 = Z_to_bv 64 0xffffffffffffffff /\ getr regs' 12 = Z_to_bv 64 0x3333333333333333 /\ getr regs' 13 = Z_to_bv 64 0xf0f0f0f0f0f0f0f /\ getr regs' 14 = Z_to_bv 64 0x101010101010101 /\ getr regs' 15 = Z_to_bv 64 0x7fffc00000000000
    /\ (forall r : reg, r <> 10%bv -> r <> 11%bv -> r <> 12%bv -> r <> 13%bv -> r <> 14%bv -> r <> 15%bv -> getr regs' r = getr regs r).

  Lemma maxva_block : forall regs M rom,
    2 ^ 46 <= bv_unsigned (getr regs 10) < 2 ^ 47 ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 x) M rom) (mkst regs' (Z_to_bv 64 (x + 180)) M rom)
      /\ maxva_post regs regs'.
  Proof.
    intros regs M rom Hx10.
    assert (C0 : fetch_word SEGS (Z_to_bv 64 x) = Some W0).
    { replace x with (x + 4 * Z.of_nat 0) at 1 by lia. exact (CODE 0%nat ltac:(lia)). }
    eexists. split.
    -
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W0 11 10 (1 : bv 6) (v_srli (getr regs 10%bv) 1) C0 E0 D0 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 1).
       
      eapply mst_step; [reflexivity | eapply (step_lui_at SEGS _ _ M rom W1 12 (349525 : bv 20) (Z_to_bv 64 0x55555000) (CODE 1%nat ltac:(lia)) E1 D1 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 2).
       
      eapply mst_step; [reflexivity | eapply (step_lui_at SEGS _ _ M rom W2 13 (209715 : bv 20) (Z_to_bv 64 0x33333000) (CODE 2%nat ltac:(lia)) E2 D2 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 3).
       
      eapply mst_step; [reflexivity | eapply (step_lui_at SEGS _ _ M rom W3 14 (61681 : bv 20) (Z_to_bv 64 0xf0f1000) (CODE 3%nat ltac:(lia)) E3 D3 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 4).
       
      eapply mst_step; [reflexivity | eapply (step_lui_at SEGS _ _ M rom W4 15 (4112 : bv 20) (Z_to_bv 64 0x1010000) (CODE 4%nat ltac:(lia)) E4 D4 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 5).
       
      eapply mst_step; [reflexivity | eapply (step_or_at SEGS _ _ M rom W5 10 10 11 (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (CODE 5%nat ltac:(lia)) E5 D5 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 6).
       
      eapply mst_step; [reflexivity | eapply (step_addiw_at SEGS _ _ M rom W6 11 12 (1365 : bv 12) (Z_to_bv 64 0x55555555) (CODE 6%nat ltac:(lia)) E6 D6 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 7).
       
      eapply mst_step; [reflexivity | eapply (step_addiw_at SEGS _ _ M rom W7 12 13 (819 : bv 12) (Z_to_bv 64 0x33333333) (CODE 7%nat ltac:(lia)) E7 D7 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 8).
       
      eapply mst_step; [reflexivity | eapply (step_addiw_at SEGS _ _ M rom W8 13 14 (3855 : bv 12) (Z_to_bv 64 0xf0f0f0f) (CODE 8%nat ltac:(lia)) E8 D8 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 9).
       
      eapply mst_step; [reflexivity | eapply (step_addiw_at SEGS _ _ M rom W9 14 15 (257 : bv 12) (Z_to_bv 64 0x1010101) (CODE 9%nat ltac:(lia)) E9 D9 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 10).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W10 15 10 (2 : bv 6) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2) (CODE 10%nat ltac:(lia)) E10 D10 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 11).
       
      eapply mst_step; [reflexivity | eapply (step_or_at SEGS _ _ M rom W11 10 10 15 (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (CODE 11%nat ltac:(lia)) E11 D11 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 12).
       
      eapply mst_step; [reflexivity | eapply (step_slli_at SEGS _ _ M rom W12 15 11 (32 : bv 6) (Z_to_bv 64 0x5555555500000000) (CODE 12%nat ltac:(lia)) E12 D12 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 13).
       
      eapply mst_step; [reflexivity | eapply (step_add_at SEGS _ _ M rom W13 11 11 15 (Z_to_bv 64 0x5555555555555555) (CODE 13%nat ltac:(lia)) E13 D13 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 14).
       
      eapply mst_step; [reflexivity | eapply (step_slli_at SEGS _ _ M rom W14 15 12 (32 : bv 6) (Z_to_bv 64 0x3333333300000000) (CODE 14%nat ltac:(lia)) E14 D14 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 15).
       
      eapply mst_step; [reflexivity | eapply (step_add_at SEGS _ _ M rom W15 12 12 15 (Z_to_bv 64 0x3333333333333333) (CODE 15%nat ltac:(lia)) E15 D15 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 16).
       
      eapply mst_step; [reflexivity | eapply (step_slli_at SEGS _ _ M rom W16 15 13 (32 : bv 6) (Z_to_bv 64 0xf0f0f0f00000000) (CODE 16%nat ltac:(lia)) E16 D16 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 17).
       
      eapply mst_step; [reflexivity | eapply (step_add_at SEGS _ _ M rom W17 13 13 15 (Z_to_bv 64 0xf0f0f0f0f0f0f0f) (CODE 17%nat ltac:(lia)) E17 D17 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 18).
       
      eapply mst_step; [reflexivity | eapply (step_slli_at SEGS _ _ M rom W18 15 14 (32 : bv 6) (Z_to_bv 64 0x101010100000000) (CODE 18%nat ltac:(lia)) E18 D18 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 19).
       
      eapply mst_step; [reflexivity | eapply (step_add_at SEGS _ _ M rom W19 14 14 15 (Z_to_bv 64 0x101010101010101) (CODE 19%nat ltac:(lia)) E19 D19 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 20).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W20 15 10 (4 : bv 6) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4) (CODE 20%nat ltac:(lia)) E20 D20 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 21).
       
      eapply mst_step; [reflexivity | eapply (step_or_at SEGS _ _ M rom W21 10 10 15 (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (CODE 21%nat ltac:(lia)) E21 D21 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 22).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W22 15 10 (8 : bv 6) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8) (CODE 22%nat ltac:(lia)) E22 D22 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 23).
       
      eapply mst_step; [reflexivity | eapply (step_or_at SEGS _ _ M rom W23 10 10 15 (v_or (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8)) (CODE 23%nat ltac:(lia)) E23 D23 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 24).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W24 15 10 (16 : bv 6) (v_srli (v_or (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8)) 16) (CODE 24%nat ltac:(lia)) E24 D24 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 25).
       
      eapply mst_step; [reflexivity | eapply (step_or_at SEGS _ _ M rom W25 10 10 15 (v_or (v_or (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8)) (v_srli (v_or (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8)) 16)) (CODE 25%nat ltac:(lia)) E25 D25 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 26).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W26 15 10 (32 : bv 6) (v_srli (v_or (v_or (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8)) (v_srli (v_or (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) (v_srli (v_or (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) (v_srli (v_or (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) (v_srli (v_or (getr regs 10%bv) (v_srli (getr regs 10%bv) 1)) 2)) 4)) 8)) 16)) 32) (CODE 26%nat ltac:(lia)) E26 D26 eq_refl); greg; reflexivity |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 27).
       
      eapply mst_step; [reflexivity | eapply (step_or_at SEGS _ _ M rom W27 10 10 15 (Z_to_bv 64 0x7fffffffffff) (CODE 27%nat ltac:(lia)) E27 D27 eq_refl); greg; exact (smear47 _ Hx10) |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 28).
       
      eapply mst_step; [reflexivity | eapply (step_xori_at SEGS _ _ M rom W28 10 10 (4095 : bv 12) (Z_to_bv 64 0xffff800000000000) (CODE 28%nat ltac:(lia)) E28 D28 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 29).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W29 15 10 (1 : bv 6) (Z_to_bv 64 0x7fffc00000000000) (CODE 29%nat ltac:(lia)) E29 D29 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 30).
       
      eapply mst_step; [reflexivity | eapply (step_and_at SEGS _ _ M rom W30 11 15 11 (Z_to_bv 64 0x5555400000000000) (CODE 30%nat ltac:(lia)) E30 D30 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 31).
       
      eapply mst_step; [reflexivity | eapply (step_sub_at SEGS _ _ M rom W31 10 10 11 (Z_to_bv 64 0xaaaa400000000000) (CODE 31%nat ltac:(lia)) E31 D31 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 32).
       
      eapply mst_step; [reflexivity | eapply (step_and_at SEGS _ _ M rom W32 11 10 12 (Z_to_bv 64 0x2222000000000000) (CODE 32%nat ltac:(lia)) E32 D32 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 33).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W33 10 10 (2 : bv 6) (Z_to_bv 64 0x2aaa900000000000) (CODE 33%nat ltac:(lia)) E33 D33 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 34).
       
      eapply mst_step; [reflexivity | eapply (step_and_at SEGS _ _ M rom W34 10 10 12 (Z_to_bv 64 0x2222100000000000) (CODE 34%nat ltac:(lia)) E34 D34 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 35).
       
      eapply mst_step; [reflexivity | eapply (step_add_at SEGS _ _ M rom W35 10 11 10 (Z_to_bv 64 0x4444100000000000) (CODE 35%nat ltac:(lia)) E35 D35 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 36).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W36 11 10 (4 : bv 6) (Z_to_bv 64 0x444410000000000) (CODE 36%nat ltac:(lia)) E36 D36 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 37).
       
      eapply mst_step; [reflexivity | eapply (step_add_at SEGS _ _ M rom W37 10 10 11 (Z_to_bv 64 0x4888510000000000) (CODE 37%nat ltac:(lia)) E37 D37 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 38).
       
      eapply mst_step; [reflexivity | eapply (step_and_at SEGS _ _ M rom W38 10 10 13 (Z_to_bv 64 0x808010000000000) (CODE 38%nat ltac:(lia)) E38 D38 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 39).
       
      eapply mst_step; [reflexivity | eapply (step_mul_at SEGS _ _ M rom W39 10 10 14 (Z_to_bv 64 0x1109010000000000) (CODE 39%nat ltac:(lia)) E39 D39 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 40).
       
      eapply mst_step; [reflexivity | eapply (step_srli_at SEGS _ _ M rom W40 10 10 (56 : bv 6) (Z_to_bv 64 0x11) (CODE 40%nat ltac:(lia)) E40 D40 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 41).
       
      eapply mst_step; [reflexivity | eapply (step_subw_at SEGS _ _ M rom W41 10 0 10 (Z_to_bv 64 0xffffffffffffffef) (CODE 41%nat ltac:(lia)) E41 D41 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 42).
       
      eapply mst_step; [reflexivity | eapply (step_addi_at SEGS _ _ M rom W42 11 0 (4095 : bv 12) (Z_to_bv 64 0xffffffffffffffff) (CODE 42%nat ltac:(lia)) E42 D42 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 43).
       
      eapply mst_step; [reflexivity | eapply (step_sll_at SEGS _ _ M rom W43 10 11 10 (Z_to_bv 64 0xffff800000000000) (CODE 43%nat ltac:(lia)) E43 D43 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 44).
       
      eapply mst_step; [reflexivity | eapply (step_xori_at SEGS _ _ M rom W44 10 10 (4095 : bv 12) (Z_to_bv 64 0x7fffffffffff) (CODE 44%nat ltac:(lia)) E44 D44 eq_refl); wlit |].
      rewrite v_addi_lit by lia. pc_is (x + 4 * Z.of_nat 45).
      pc_is (x + 180). apply mst_refl.
    - unfold maxva_post. repeat split; try (greg; reflexivity).    
      intros r N10 N11 N12 N13 N14 N15. repeat (rewrite getr_other by assumption). reflexivity.
  Qed.
End Block.
