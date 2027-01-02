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
(* Modified by Theorem Labs, 2026-12: tryinit_spec of F_tryinit.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 2 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_tryinit.v (lines 15-47: its
   definitions, tactics and lemmas, tryinit_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 26: rt_inited), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address range as section variables
   img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 2 section lemmas; closing theorem tryinit_c_w (the contract over the family's
   symbol record), from the walk tryinit_w that ends in a continuation (tryinit_spec now follows from it). *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/MizPShared.v, SHA-256
   3dae3464c2e0f1fb512b8f7acbcbeada01dbdd3aa7c24811c4c7b80a1cbf440c and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/TriPShared.v, SHA-256
   436cd45e9880f5f84825c41a0980d1f00307559a4be5af66fc38c6885489793b; 2 files joined in one, each a module with its old
   name; the end of the image is a variable or a field, not a number; without its lists of instruction words, which have
   a file of their own; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MizPSharedAndTriPShared.v, SHA-256
   6141eef0159242c678a4478088b35792d0af7637cf5a7245852a2b77b09b82da and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P7.v, SHA-256
   4cc68d40d444e95b89089ebb62aed8db3676fa8700598d514f1994b440d5b34e; 3 modules of those files joined in this one; loads
   and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MizPSharedAnd2More.v, SHA-256
   9946089d5893dd21b990c7b5282385213f7a9e8a4ff0c7b90e7e545f35aef92e; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them MizPSharedAnd2More.<module>: MizPShared,
   TriPShared, P7. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ImgTop ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo MizPShared_general P3CodeAnd17More SymPlainAnd3More SymRet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AsanS _ZN11__sanitizer11mem_is_zeroEPKcm_c
  _ZN6__asan18TryAsanInitFromRtlEv_c adler32_c adler32_z_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals.

Module MizPShared.
(* module MizPShared (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ImgTop.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import StrFun.
Import Shadow.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymStepAndSymAcc.SymAcc
    SymAmoAddAnd5More.SymStore.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ZArithSel.
Export P3CodeAnd17More.MizPSharedCode.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Import MizPShared_general.MizPShared.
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
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.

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

  Local Abbreviation B_bound := (MizPShared_general.MizPShared.B_bound a0 a1 m SB BHI).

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
    image's upper end img_top and the code fact [CODE] at the record's address.  [d_156] and [d_160] are the two
    strings of the CheckFailed call (no symbol). *)
Theorem mem_is_zero_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (d_156 d_160 : Z)
    (CODE : code_ok segs (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
      (_ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY))) :
  _ZN11__sanitizer11mem_is_zeroEPKcm_c.mem_is_zero.mem_is_zero_c segs SY.
Proof.
  unfold _ZN11__sanitizer11mem_is_zeroEPKcm_c.mem_is_zero.mem_is_zero_c.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)).
  exact (mem_is_zero_spec segs (@img_top (AsanS.top SY)) (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY) d_156 d_160
    (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) (proj1 CODE) (proj2 CODE)).
Qed.
End MizPShared.

Module TriPShared.
(* module TriPShared (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ImgTop.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Shadow.
Import StepFAndExecF.StepF.
Import AFreeModelAnd4More.ShadowTac.
Import STRW_memsetAndRunDraw.RunDraw.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymStepAndSymAcc.SymAcc
    SymAmoAddAnd5More.SymStore.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ZArithSel.
Export P3CodeAnd17More.TriPSharedCode.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_12 : Z.
Variable c_128 : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN6__asan18TryAsanInitFromRtlEv_items d_12 c_128)).
Hypothesis ZOK : items_okb za 0 (_ZN6__asan18TryAsanInitFromRtlEv_items d_12 c_128) = true.
Hypothesis ZRG_d_12 : (img_lo <= d_12 /\ d_12 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_12, c_128, ZCA, ZOK, ZRG_d_12, ZIMG) as ZU;
  clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan18TryAsanInitFromRtlEv_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Notation rt_inited m := (rw_cells segs m d_12 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow ].
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
Definition tryinit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rt_inited m'.

(** The walk, ending in a continuation [KC]: the exit state's facts (frame munched, image monotone, the memory
    invariant, the stack and [rt_inited]) give [KC] of the return state. *)
Lemma tryinit_w : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (KC : machine_state -> Prop),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rt_inited m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
     munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' -> wmono segs m m' -> mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp) -> rt_inited m' ->
     KC (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
              t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evtF segs RNG KC
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_12 c_128 ZCA ZOK ZRG_d_12 ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @d_12; @c_128; @ZCA; @ZOK; @ZRG_d_12; @ZIMG]). zport_use.
  intros until KC. intros MI ST LO KLO INI RI RSTK KX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
  carve_frame 16%nat ST.
  do 5 zstep. fold_lits. zstep. rewrite sxb_sval. change (sval (Z_to_bv 8 1)) with 1%Z. zstep. zstep.
  zstep. if_cases K; zify_cond K. { exfalso. clear - K. cbv in K. lia. }
  do 4 zstep. release_frame FR ST (bv_unsigned sp). apply evtF_done. eapply KX; eassumption.
Qed.

(** The post form, for the walks that call tryinit through [call_sp] (IsnPShared, IrdPShared) and the links. *)
Lemma tryinit_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rt_inited m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (tryinit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_12 c_128 ZCA ZOK ZRG_d_12 ZIMG.
  intros. eapply tryinit_w; try eassumption. intros. finish.
Qed.
End CANSEC1.
End ZPORT.

(** The contract [tryinit_c] over the family's symbol record [SY]: the walk with the record's fields, the image's
    extent 0x10000 .. img_top (from [IMG]) and the code fact [CODE] at the record's address; [KC] is the contract's
    own [tryinit_post]. *)
Lemma tri_zimg {ZT : imgTopT} : (0 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= 0x7fff8000)%Z.
Proof. exact img_top_box. Qed.

Theorem tryinit_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN6__asan18TryAsanInitFromRtlEv SY)
      (_ZN6__asan18TryAsanInitFromRtlEv_items (AsanS.s__ZN6__asanL11asan_initedE SY)
         (AsanS.s__ZN6__asanL16AsanInitInternalEv SY)))
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? (@img_top (AsanS.top SY) - 0x10000))%Z = true) :
  _ZN6__asan18TryAsanInitFromRtlEv_c.tryinit.tryinit_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asan18TryAsanInitFromRtlEv_c.tryinit.tryinit_c. rewrite EI.
  intros. rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan18TryAsanInitFromRtlEv SY)).
  eapply (tryinit_w segs 0x10000 (@img_top (AsanS.top SY)) (AsanS.s__ZN6__asan18TryAsanInitFromRtlEv SY)
    (AsanS.s__ZN6__asanL11asan_initedE SY) (AsanS.s__ZN6__asanL16AsanInitInternalEv SY) (proj1 CODE) (proj2 CODE)
    (AsanS.s__ZN6__asanL11asan_initedE_rng SY) tri_zimg); try eassumption.
  intros. unfold _ZN6__asan18TryAsanInitFromRtlEv_c.tryinit.tryinit_post. finish.
Qed.
End TriPShared.

Module P7.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmoAddAnd5More.SymStep1 SymPlainAnd3More.SymData SymRet OffsetPairAnd3More.SymZb.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
Import ListNotations.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Export P3CodeAnd17More.P7Code.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).

(** ** adler32 (zlib's wrapper: it zero-extends len, then jumps to adler32_z): one walk for both ASan builds (the same
    masked code, 12 bytes); [s_tgt] is the jump's target *)

Section ZP_zj.
Variable segs : list Segment.
Variables (za s_tgt : Z).
Hypothesis ZCA : code_at segs za (fill za (zext_jump_items s_tgt)).
Hypothesis ZOK : items_okb za 0 (zext_jump_items s_tgt) = true.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments zext_jump_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

(* the wrapper's 3 instructions, up to the target's entry, where the walk ends in the continuation K *)
Lemma zext_jump_w : forall (RNG : footprint) (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (v : Z),
  0 <= v < 2^64 ->
  evtF segs RNG P
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 (v mod 2^32)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) FR (Z_to_bv 64 s_tgt) fc None m (seg_rom segs)) ->
  evtF segs RNG P
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za s_tgt ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @s_tgt; @ZCA; @ZOK]).
  intros RNG P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m v Hv K.
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  zstep. zstep. zstep.
  exact K.
Qed.
End ZP_zj.

(** The two contracts of adler32, for a buffer and for no buffer (fields [s_adler32] and [s_adler32_z]; [fr] is
    adler32_z's frame), from the walk and the contracts of adler32_z. *)
Theorem adler32_w (segs : list Segment) (SY : AsanS.t) (fr : Z)
    (CODE : code_ok segs (AsanS.s_adler32 SY) (zext_jump_items (AsanS.s_adler32_z SY)))
    (ADLZ : adler32_z_c.adler32_z.adler32_z_c segs SY fr) :
  adler32_c.adler32.adler32_c segs SY fr.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo adler A v bs MI ST LOS KLO GOT SHB A0 AR A1 A1R ALO A2 VR VL BUF RI RSTK.
  subst a2. unfold adler32_c.adler32.ACK_ADLER32.
  apply (zext_jump_w segs _ _ (proj1 CODE) (proj2 CODE)); [exact VR |].
  rewrite VL.
  exact (ADLZ RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              FR fc m lo adler A bs MI ST LOS KLO GOT SHB A0 AR A1 A1R ALO eq_refl BUF RI RSTK).
Qed.

Theorem adler32_null_w (segs : list Segment) (SY : AsanS.t) (fr : Z)
    (CODE : code_ok segs (AsanS.s_adler32 SY) (zext_jump_items (AsanS.s_adler32_z SY)))
    (ADLZ0 : adler32_z_c.adler32_z_null.adler32_z_null_c segs SY fr) :
  adler32_c.adler32_null.adler32_null_c segs SY fr.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo MI ST LOS KLO GOT SHB A1 A2 RI RSTK.
  subst a2. unfold adler32_c.adler32_null.ACK_ADLER32.
  apply (zext_jump_w segs _ _ (proj1 CODE) (proj2 CODE)); [exact (conj (Z.le_refl 0) eq_refl) |].
  exact (ADLZ0 RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc m lo MI ST LOS KLO GOT SHB A1 eq_refl RI RSTK).
Qed.
End P7.
