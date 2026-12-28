(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: mem_is_zero_spec of F_mem_is_zero.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 3 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_mem_is_zero.v (lines
   16-192: its definitions, tactics and lemmas, mem_is_zero_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's upper end as the section variable
   img_hi); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 9 section lemmas; closing theorem
   mem_is_zero_c_w (the contract over the family's symbol record); the tactic is_Zlit is renamed p1_is_Zlit. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* MizPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN11__sanitizer11mem_is_zeroEPKcm_c.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition _ZN11__sanitizer11mem_is_zeroEPKcm_items (d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list item := [IW 0xff010113; IW 0x00113423; IW 0x00058693; IW 0x00100713; IW 0x02871713; IW 0x00170593; IW 0x08b6f263;
   IW 0x00000593; IW 0x00d50733; IW 0x00750793; IW 0xff87f793; IW 0xff877613; IW 0x02f57463; IW 0x02068263;
   IW 0x00000593; IW 0x00150693; IW 0x00068813; IW 0xfff6c683; IW 0x00d5e5b3; IW 0x00f87663; IW 0x00180693;
   IW 0xfee866e3; IW 0x00c7fa63; IW 0x0007b683; IW 0x00878793; IW 0x00b6e5b3; IW 0xfec7eae3; IW 0x02a66063;
   IW 0x00e67e63; IW 0x40c70733; IW 0x00064503; IW 0xfff70713; IW 0x00a5e5b3; IW 0x00160613; IW 0xfe0718e3;
   IW 0x0015b513; IW 0x00813083; IW 0x01010113; IW 0x00008067; IA 10 d_156; IA 11 d_160;
   IL (addi_word 10 10) d_156 8; IL (addi_word 12 11) d_160 8; IW 0x12b00593;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable img_hi : Z.
Variable za : Z.
Variable d_156 : Z.
Variable d_160 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy) = true.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_156, d_160, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, ZCA, ZOK) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.
Ltac p1_is_Zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <? b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =? b)%Z) with v
  | |- context [Z.add ?a ?b] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  end.
Ltac pr := match goal with |- evtF _ _ _ (MS ?r _ ?pc _ _ ?mm _) => idtac pc; idtac r end.

Section CANSEC2. Context {rc : runConstT}.
Definition mem_is_zero_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z).
  Notation B := (bv_unsigned a0).
  Notation n := (bv_unsigned a1).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 16)%Z.
  Hypothesis SB : shadow_bytes m B (B + n) (fun _ => 0%Z).
  Hypothesis BLO : (img_hi <= B)%Z.
  Hypothesis SEP : (B + n <= bv_unsigned sp - 16 \/ bv_unsigned sp <= B)%Z.
  Hypothesis SZ : (n <= 2^40)%Z.
  Hypothesis BHI : (B + n + 8 <= 2^64)%Z.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG B n.

  Notation POST := (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  Lemma B_bound : (0 <= B /\ B + n <= 2^64 /\ 0 <= n)%Z.
  Proof using a0 a1 m SB BHI. ltac2:(PinC.pin_clear [@a0; @a1; @m; @SB; @BHI; @segs; @za; @d_156; @d_160;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @ZCA; @ZOK]). destruct SB as (A & C & _). pose proof
    (bv_unsigned_in_range 64 a1). lia. Qed.

  Section Loops.
    Variables (m1 : word -> option byte) (junk8 : list byte).
    Hypothesis FR : rw_cells segs m1 (bv_unsigned sp + -16) [CB 8 junk8; C8 ra].
    Hypothesis ST1 : stk segs m1 lo (bv_unsigned sp + -16).
    Hypothesis MU1 : munch [(bv_unsigned sp + -16, bv_unsigned sp)]%Z m m1.
    Hypothesis WM1 : wmono segs m m1.
    Hypothesis MI1 : mem_inv segs m1.
    Hypothesis SB1 : shadow_bytes m1 B (B + n) (fun _ => 0%Z).
    Variables (AB AE : Z).
    Hypothesis RAB : (B <= AB <= B + 7 /\ AB mod 8 = 0)%Z.
    Hypothesis RAE : (B + n - 7 <= AE <= B + n /\ AE mod 8 = 0)%Z.
    Hypothesis BB : (0 <= B /\ B + n <= 2^64 /\ 0 <= n)%Z.
    Hypothesis LO0 : (0 <= lo)%Z.

    Notation AT pc x10 x11 x12 x13 x14 x15 x16 :=
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 pc) fc None m1 (seg_rom segs)).

    Lemma L_ret : forall x10 x12 x13 x14 x15 x16,
      evtF segs RNG POST (AT (za + 0x8c) x10 (Z_to_bv 64 0) x12 x13 x14 x15 x16).
    Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO RSTK m1 junk8 FR ST1 MU1 WM1 MI1 AB AE.
      ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @ZCA; @ZOK; @RNG;
      @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4;
      @t5; @t6; @F; @fc; @m; @lo; @LO; @RSTK; @m1; @junk8; @FR; @ST1; @MU1; @WM1; @MI1; @AB; @AE]).
      intros.
      zstep. fold_lits. zstep. zstep. zstep. fold_lits.
      release_frame FR ST1 (bv_unsigned sp). finish.
    Qed.

    Lemma L_epi : forall (k : nat) (c : Z) x10 x13 x15 x16,
      Z.to_nat (B + n - c) = k -> (B <= c < B + n)%Z ->
      evtF segs RNG POST (AT (za + 0x78) x10 (Z_to_bv 64 0) (Z_to_bv 64 c) x13 (Z_to_bv 64 (B + n - c)) x15 x16).
    Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a0
      a1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO SZ RSTK RB m1 junk8 FR ST1 MU1 WM1 MI1 SB1 AB AE
      RAB RAE BB LO0. ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
      @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @SZ; @RSTK; @RB; @m1; @junk8; @FR; @ST1; @MU1; @WM1;
      @MI1; @SB1; @AB; @AE; @RAB; @RAE; @BB; @LO0]).
      induction k as [|k IH]; intros c x10 x13 x15 x16 Hk Hc; [exfalso; lia|].
      pose proof (ov_read1_of_shadow_bytes segs m1 B (B + n) (fun _ => 0%Z) c SB1 ltac:(lia)) as RD; cbn beta in RD.
      zstep. cbv beta. zsimp. zstep. zstep. fold_lits.
      zstep. zstep.
      if_cases K; zify_cond K.
      - replace (B + n - c + -1)%Z with (B + n - (c + 1))%Z by lia. apply IH; lia.
      - apply L_ret.
    Qed.

    Lemma L_tail : forall x13 x15 x16,
      evtF segs RNG POST (AT (za + 0x6c) a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) x13 (Z_to_bv 64 (B + n)) x15 x16).
    Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a0
      a1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO SZ BHI RSTK RB m1 junk8 FR ST1 MU1 WM1 MI1 SB1 AB
      AE RAB RAE BB LO0. ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
      @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @SZ; @BHI; @RSTK; @RB; @m1; @junk8; @FR; @ST1; @MU1;
      @WM1; @MI1; @SB1; @AB; @AE; @RAB; @RAE; @BB; @LO0]).
      intros.
      zstep. if_cases K1; zify_cond K1. { apply L_ret. }
      zstep. if_cases K2; zify_cond K2. { apply L_ret. }
      zstep.
      apply (L_epi (Z.to_nat (B + n - AE)) AE); lia.
    Qed.

    Lemma L_word : forall (k : nat) (c : Z) x13 x16,
      Z.to_nat (AE - c) = k -> (AB <= c < AE)%Z -> (c mod 8 = 0)%Z ->
      evtF segs RNG POST (AT (za + 0x5c) a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) x13 (Z_to_bv 64 (B + n)) (Z_to_bv 64 c) x16).
    Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a0
      a1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO SZ BHI RSTK RB m1 junk8 FR ST1 MU1 WM1 MI1 SB1 AB
      AE RAB RAE BB LO0. ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
      @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @SZ; @BHI; @RSTK; @RB; @m1; @junk8; @FR; @ST1; @MU1;
      @WM1; @MI1; @SB1; @AB; @AE; @RAB; @RAE; @BB; @LO0]).
      intros k. induction k as [k IH] using (well_founded_induction Wf_nat.lt_wf). intros c x13 x16 Hk Hc Hal.
      assert (C8 : (c + 8 <= AE)%Z) by (Z.div_mod_to_equations; lia).
      pose proof (ov_read8_zero segs m1 B (B + n) (fun _ => 0%Z) c SB1 ltac:(lia) ltac:(lia) ltac:(intros; reflexivity)) as RD.
      zstep. zstep. zstep. fold_lits. zstep.
      if_cases K; zify_cond K.
      - apply (IH (Z.to_nat (AE - (c + 8)))); try lia; Z.div_mod_to_equations; lia.
      - replace (Z_to_bv 64 (c + 8)) with (Z_to_bv 64 AE) by (f_equal; lia). apply L_tail.
    Qed.

    Lemma L_mid : forall x13 x16,
      evtF segs RNG POST (AT (za + 0x58) a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) x13 (Z_to_bv 64 (B + n)) (Z_to_bv 64 AB) x16).
    Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a0
      a1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO SZ BHI RSTK RB m1 junk8 FR ST1 MU1 WM1 MI1 SB1 AB
      AE RAB RAE BB LO0. ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
      @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @SZ; @BHI; @RSTK; @RB; @m1; @junk8; @FR; @ST1; @MU1;
      @WM1; @MI1; @SB1; @AB; @AE; @RAB; @RAE; @BB; @LO0]).
      intros. zstep. if_cases K; zify_cond K. { apply L_tail. }
      apply (L_word (Z.to_nat (AE - AB)) AB); lia.
    Qed.

    Lemma L_pro : forall (k : nat) (c : Z) x16,
      Z.to_nat (AB - c) = k -> (B <= c < AB)%Z -> (c < B + n)%Z ->
      evtF segs RNG POST (AT (za + 0x40) a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) (Z_to_bv 64 (c + 1)) (Z_to_bv 64 (B + n)) (Z_to_bv 64 AB) x16).
    Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a0
      a1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO SZ BHI RSTK RB m1 junk8 FR ST1 MU1 WM1 MI1 SB1 AB
      AE RAB RAE BB LO0. ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
      @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @SZ; @BHI; @RSTK; @RB; @m1; @junk8; @FR; @ST1; @MU1;
      @WM1; @MI1; @SB1; @AB; @AE; @RAB; @RAE; @BB; @LO0]).
      induction k as [|k IH]; intros c x16 Hk Hc HcE; [exfalso; lia|].
      pose proof (ov_read1_of_shadow_bytes segs m1 B (B + n) (fun _ => 0%Z) c SB1 ltac:(lia)) as RD; cbn beta in RD.
      zstep. zstep. cbv beta. zsimp. zstep. fold_lits. zstep.
      if_cases K1; zify_cond K1. { apply L_mid. }
      zstep. zstep.
      if_cases K2; zify_cond K2.
      - replace (c + 2)%Z with ((c + 1) + 1)%Z by lia. apply IH; lia.
      - apply L_mid.
    Qed.
  End Loops.

  Lemma mem_is_zero_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof using segs za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1
    a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo MI ST LO SB SEP SZ BHI RSTK RB.
    ltac2:(PinC.pin_clear [@segs; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @ZCA; @ZOK; @RNG;
    @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7;
    @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @MI; @ST; @LO; @SB; @SEP; @SZ; @BHI; @RSTK; @RB; @BB;
    @LO0; @m1; @MU1; @SB1; @AB; @AE; @RAB; @RAE]).
    pose proof B_bound as BB.
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
    carve_frame 16%nat ST.
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      lazymatch goal with MU1 : munch _ m m1 |- _ =>
        pose proof (shadow_bytes_munch _ m m1 B (B + n) (fun _ => 0%Z) SB MU1 ltac:(cbn; lia)) as SB1 end end.
    do 5 zstep.
    if_cases K; zify_cond K. { exfalso. lia. }
    do 5 zstep.
    change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia.
    remember (B + 7 - (B + 7) mod 2 ^ 3)%Z as AB eqn:HAB.
    remember (B + n - (B + n) mod 2 ^ 3)%Z as AE eqn:HAE.
    assert (RAB : (B <= AB <= B + 7 /\ AB mod 8 = 0)%Z) by (subst AB; Z.div_mod_to_equations; lia).
    assert (RAE : (B + n - 7 <= AE <= B + n /\ AE mod 8 = 0)%Z) by (subst AE; Z.div_mod_to_equations; lia).
    clear HAB HAE.
    zstep. if_cases K1; zify_cond K1.
    { eapply L_mid; eassumption. }
    zstep. if_cases K2; zify_cond K2.
    { eapply L_mid; eassumption. }
    zstep. zstep.
    eapply (L_pro m0) with (c := B); try eassumption; [reflexivity | lia | lia].
  Qed.
End Proofs.

Lemma mem_is_zero_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) ->
  (lo <= bv_unsigned sp - 16)%Z ->
  shadow_bytes m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) (fun _ => 0%Z) ->
  (img_hi <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + bv_unsigned a1 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a1 <= 2^40)%Z ->
  (bv_unsigned a0 + bv_unsigned a1 + 8 <= 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a0) (bv_unsigned a1) ->
  evtF segs RNG (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_hi za d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA ZOK. ltac2:(PinC.pin_clear [@segs;
  @img_hi; @za; @d_156; @d_160; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @ZCA; @ZOK; @lo; @MI; @ST; @LO; @SB; @BLO;
  @SEP; @SZ; @BHI; @RSTK; @RB; @m]). zport_use. intros until lo. intros MI ST LO SB BLO SEP SZ BHI RSTK RB. eapply
  mem_is_zero_body; eassumption. Qed.
End CANSEC2.
End ZPORT.

(** The contract [mem_is_zero_c] over the family's symbol record [SY]: the walk with the record's fields, the
    image's upper end 0x5f7000 and the code fact [CODE] at the record's address.  [d_156] and [d_160] are the two
    strings of the CheckFailed call (no symbol). *)
Theorem mem_is_zero_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (d_156 d_160 : Z)
    (CODE : code_ok segs (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
      (_ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY))) :
  _ZN11__sanitizer11mem_is_zeroEPKcm_c.mem_is_zero.mem_is_zero_c segs SY.
Proof.
  unfold _ZN11__sanitizer11mem_is_zeroEPKcm_c.mem_is_zero.mem_is_zero_c.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)).
  exact (mem_is_zero_spec segs 0x5f7000 (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY) d_156 d_160
    (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) (proj1 CODE) (proj2 CODE)).
Qed.
