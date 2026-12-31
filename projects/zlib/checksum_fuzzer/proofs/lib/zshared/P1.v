(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: walks of internal_strlen, internal_strchr, internal_memset and internal_allocator
   of the sanitizer runtime, and of pop_arg and GetCurrentThreadStats, one module for each
   family of functions: each walk stated for any image and code address over code hypotheses, its callees as
   contract hypotheses, ending in a continuation, with closing theorems over the ASan record; made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_irt.v (lines 27-68, 91-109,
   119-222, 237-249, 259-320: the sections Strlen, Strchr and Memset, find_byte_Some, find_byte_None, list_all_repeat,
   lor_land15_ne); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aintal.v (lines
   28-117, 153-261: the section IMemset, internal_allocator_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_pop_arg.v (lines 49-50, 52-64,
   66-78, 86-90, 93-159: firstn4_le8, va_read8, va_read4, if_lit, pop_arg_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines 25-72:
   thread_stats_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (lines 59-71, 74-87:
   stk_cb, stk_of_cb, stk_merge3, cb_zero_le8), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; in the modules Irt and
   IAlloc, a goal of numerals alone closed by a boolean computation (zg5), not lia; removed: the module Atexit, with the
   walks of atexit and __funcs_on_exit, their closing theorems atexit_guard_c_w and funcs_on_exit_c_w, made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit_proof.v (atexit_guard_proofA,
   funcs_on_exit_proofA), the tactics z8 and istep, and the Require lines of DrvAgree, Shadow, atexit_c and
   __funcs_on_exit_c. *)
(* Modified by Theorem Labs, 2026-12: 20 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
Set Warnings "-require-in-module".

From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require StepF StrwF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SymZb SymRet.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN11__sanitizer15internal_strlenEPKc_c
  _ZN11__sanitizer15internal_strchrEPKci_c __sanitizer_internal_memset_c AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Module Irt.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF StrwF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SymPort SymAmo
  SymAmoAdd SymStep1 SymAcc SymStore SymZb SymRet.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SymZb SymRet.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN11__sanitizer15internal_strlenEPKc_c
  _ZN11__sanitizer15internal_strchrEPKci_c __sanitizer_internal_memset_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.

(** * internal_strlen, internal_strchr: one walk each for both ASan builds *)
Definition istrlen_items : list item :=
  [IW 0x00000593; IW 0x00b50633; IW 0x00064603; IW 0x00158593; IW 0xfe061ae3; IW 0xfff58513; IW 0x00008067].
Definition istrchr_items : list item :=
  [IW 0x00054683; IW 0x0ff5f613; IW 0x00c69463; IW 0x00008067; IW 0x00068e63; IW 0x00154683; IW 0x00150593;
   IW 0x00058513; IW 0xfec698e3; IW 0x00058513; IW 0x00008067; IW 0x00000513; IW 0x00008067].
Local Arguments istrlen_items : simpl never.
Local Arguments istrchr_items : simpl never.

Module SL := _ZN11__sanitizer15internal_strlenEPKc_c.istrlen.
Module SC := _ZN11__sanitizer15internal_strchrEPKci_c.istrchr.

Section ISTRLEN_W.
Variable segs : list Segment.
Variable za : Z.
Hypothesis ZCA : code_at segs za (fill za istrlen_items).
Hypothesis ZOK : items_okb za 0 istrlen_items = true.
Context {rc : runConstT}.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

Section Strlen.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str : list byte) (rest : list byte).
  Hypothesis MI : mem_inv segs m.
  Hypothesis STR : bytes_at segs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest).
  Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) str.
  Hypothesis RR : rng RNG (bv_unsigned a0) (Z.of_nat (length str) + 1).
  Abbreviation A := (bv_unsigned a0).
  Abbreviation len := (Z.of_nat (length str)).
  Abbreviation POST := (SL.istrlen_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a3 a4 a5 a6
    a7 t3 t4 t5 t6 str m).

  Lemma istrlen_loop : forall (k : nat) (i : Z) x12,
    Z.to_nat (len - i) = k -> (0 <= i <= len)%Z ->
    evtF segs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 i) x12 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 4)) fc None m (seg_rom segs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl segs m) as WM.
    induction k as [|k IH]; intros i x12 Hk Hi.
    - assert (Ei : i = len) by lia. subst i.
      pose proof (u8ro_read segs m A _ len (Z_to_bv 8 0) _ STR ltac:(rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by
        lia; reflexivity) ltac:(lia) eq_refl) as RD.
      do 2 zstep. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z. zstep. zstep. if_cases K; zify_cond K.
      { exfalso. clear - K. cbv in K. lia. }
      zstep. zstep. unfold SL.istrlen_post. finish.
    - destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
      assert (Hb : bv_unsigned b <> 0%Z). { rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto. }
      pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
      pose proof (u8ro_read segs m A _ i b _ STR ltac:(rewrite nth_error_app1 by lia; exact E) ltac:(lia) eq_refl) as
        RD.
      do 2 zstep. zstep. zstep. if_cases K; zify_cond K. 2:{ exfalso. lia. }
      apply IH; lia.
  Qed.

  Lemma istrlen_w :
    evtF segs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    zstep. apply (istrlen_loop (Z.to_nat len) 0); lia.
  Qed.
End Strlen.
End ISTRLEN_W.

Lemma find_byte_Some : forall c l i, SC.find_byte c l = Some i ->
  (i < length l)%nat /\ (exists b, nth_error l i = Some b /\ bv_unsigned b = c) /\
  forall j b, (j < i)%nat -> nth_error l j = Some b -> bv_unsigned b <> c.
Proof.
  intros c l. induction l as [|b l IH]; intros i H; cbn in H; [discriminate|].
  destruct (Z.eqb_spec (bv_unsigned b) c).
  - injection H as <-. cbn. split; [lia|]. split; [eauto|]. intros; lia.
  - destruct (SC.find_byte c l) as [i0|] eqn:E; cbn in H; [|discriminate]. injection H as <-.
    destruct (IH i0 eq_refl) as (L & (b0 & Hn & Hc) & NO). cbn. split; [lia|]. split; [eauto|].
    intros [|j] b' Hj Hn'; cbn in Hn'. { injection Hn' as <-. exact n. } eapply NO; [|exact Hn']. lia.
Qed.

Lemma find_byte_None : forall c l, SC.find_byte c l = None -> forall j b, nth_error l j = Some b -> bv_unsigned b <> c.
Proof.
  intros c l. induction l as [|b l IH]; intros H j b' Hn; [destruct j; discriminate|].
  cbn in H. destruct (Z.eqb_spec (bv_unsigned b) c); [discriminate|].
  destruct (SC.find_byte c l) eqn:E; [discriminate|].
  destruct j as [|j]; cbn in Hn. { injection Hn as <-. exact n. } eapply IH; eauto.
Qed.

Section ISTRCHR_W.
Variable segs : list Segment.
Variable za : Z.
Hypothesis ZCA : code_at segs za (fill za istrchr_items).
Hypothesis ZOK : items_okb za 0 istrchr_items = true.
Context {rc : runConstT}.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

Section Strchr.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str : list byte) (rest : list byte) (c : Z).
  Hypothesis MI : mem_inv segs m.
  Hypothesis STR : bytes_at segs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest).
  Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) str.
  Hypothesis C : a1 = Z_to_bv 64 c.
  Hypothesis CR : (0 < c < 256)%Z.
  Hypothesis RR : rng RNG (bv_unsigned a0) (Z.of_nat (length str) + 1).
  Abbreviation A := (bv_unsigned a0).
  Abbreviation len := (Z.of_nat (length str)).
  Abbreviation full := (str ++ (Z_to_bv 8 0) :: rest).
  Abbreviation POST := (SC.istrchr_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6
    a7 t3 t4 t5 t6 (bv_unsigned a0) str c m).

  Lemma full_nth : forall i, (0 <= i <= len)%Z -> exists b, nth_error full (Z.to_nat i) = Some b /\
     (i < len -> nth_error str (Z.to_nat i) = Some b /\ bv_unsigned b <> 0)%Z /\ (i = len -> b = Z_to_bv 8 0).
  Proof.
    intros i Hi. destruct (Z.eq_dec i len) as [->|].
    - exists (Z_to_bv 8 0). rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by lia. cbn. split; [reflexivity|]. split; [lia| auto].
    - destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
      exists b. rewrite nth_error_app1 by lia. split; [exact E|]. split; [|lia]. intros _. split; [reflexivity|].
      rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto.
  Qed.

  Lemma istrchr_loop : forall (k : nat) (i : Z) (b : byte) x10 x11,
    x10 = Z_to_bv 64 (A + i) ->
    Z.to_nat (len - i) = k -> (0 <= i <= len)%Z ->
    nth_error full (Z.to_nat i) = Some b -> bv_unsigned b <> c ->
    (forall j b', (j <= Z.to_nat i)%nat -> nth_error str j = Some b' -> bv_unsigned b' <> c) ->
    evtF segs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 (Z_to_bv 64 c) (Z_to_bv 64 (bv_unsigned b)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 16)) fc None m (seg_rom segs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl segs m) as WM.
    induction k as [|k IH]; intros i b x10 x11 -> Hk Hi Hn Hc NO.
    - assert (Ei : i = len) by lia. subst i.
      rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag in Hn by lia. cbn in Hn. injection Hn as <-.
      zstep. if_cases K; zify_cond K. 2:{ exfalso. clear - K. cbv in K. lia. }
      zstep. zstep. unfold SC.istrchr_post, SC.istrchr_res.
      destruct (SC.find_byte c str) as [i0|] eqn:FB.
      { exfalso. destruct (find_byte_Some _ _ _ FB) as (L & (b0 & Hb0 & Hc0) & _). eapply NO; [|exact Hb0| exact Hc0]. lia. }
      finish.
    - destruct (full_nth i ltac:(lia)) as (b0 & Hn0 & Hlt & _). rewrite Hn in Hn0. injection Hn0 as <-.
      destruct (Hlt ltac:(lia)) as [Hstr Hb0].
      pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
      zstep. if_cases K; zify_cond K. { exfalso. lia. }
      destruct (full_nth (i + 1) ltac:(lia)) as (b1 & Hn1 & Hlt1 & Heq1).
      pose proof (bv_unsigned_in_range 8 b1) as Rb1. unfold bv_modulus in Rb1. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb1.
      pose proof (u8ro_read segs m A _ (i + 1) b1 _ STR Hn1 ltac:(lia) eq_refl) as RD.
      zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
      +
        apply (IH (i + 1)%Z b1); [f_equal; lia | lia | lia | assumption | lia |].
        intros j b' Hj Hn'. destruct (Nat.eq_dec j (Z.to_nat (i + 1))).
        * subst j. destruct (Z.eq_dec (i + 1) len) as [E|].
          { exfalso. apply nth_error_some_bound in Hn'. lia. }
          destruct (Hlt1 ltac:(lia)) as [Hs1 _]. rewrite Hs1 in Hn'. injection Hn' as <-. lia.
        * eapply NO; [|exact Hn']. lia.
      +
        zstep. zstep. unfold SC.istrchr_post, SC.istrchr_res.
        assert (FB : SC.find_byte c str = Some (Z.to_nat (i + 1))).
        { destruct (SC.find_byte c str) as [i0|] eqn:FB.
          - destruct (find_byte_Some _ _ _ FB) as (L & (bb & Hbb & Hcc) & NOi).
            destruct (Nat.lt_trichotomy i0 (Z.to_nat (i + 1))) as [Hl|[He|Hg]].
            + exfalso. eapply NO; [|exact Hbb|exact Hcc]. lia.
            + rewrite He. reflexivity.
            + exfalso. destruct (Z.eq_dec (i + 1) len) as [E|].
              { lia. }
              destruct (Hlt1 ltac:(lia)) as [Hs1 _]. eapply NOi; [exact Hg| exact Hs1| lia].
          - exfalso. destruct (Z.eq_dec (i + 1) len) as [E|].
            { rewrite (Heq1 E) in K2. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z in K2. lia. }
            destruct (Hlt1 ltac:(lia)) as [Hs1 _]. eapply (find_byte_None _ _ FB); [exact Hs1| lia]. }
        rewrite FB. replace (A + Z.of_nat (Z.to_nat (i + 1)))%Z with (A + i + 1)%Z by lia. finish.
  Qed.

  Lemma istrchr_w :
    evtF segs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl segs m) as WM. subst a1.
    destruct (full_nth 0 ltac:(lia)) as (b0 & Hn0 & Hlt0 & Heq0).
    pose proof (bv_unsigned_in_range 8 b0) as Rb0. unfold bv_modulus in Rb0. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb0.
    pose proof (u8ro_read segs m A _ 0 b0 _ STR Hn0 ltac:(zg5) eq_refl) as RD.
    replace (wa (A + 0)) with a0 in RD by (unfold wa; rewrite Z.add_0_r; symmetry; apply Z_to_bv_bv_unsigned).
    zstep. zstep.
    replace (Z.land c 255) with c
        by (change 255%Z with (Z.ones 8); rewrite Z.land_ones, Z.mod_small by zg5; reflexivity).
    zstep. if_cases K; zify_cond K.
    - eapply (istrchr_loop (Z.to_nat len) 0 b0); [rewrite Z.add_0_r; symmetry; apply Z_to_bv_bv_unsigned | lia | lia | exact Hn0 | lia |].
      intros j b' Hj Hn'. assert (j = 0%nat) by lia. subst j.
      destruct (Z.eq_dec 0 len) as [E|]. { exfalso. apply nth_error_some_bound in Hn'. lia. }
      destruct (Hlt0 ltac:(lia)) as [Hs _]. change (Z.to_nat 0) with 0%nat in Hs. rewrite Hs in Hn'. injection Hn' as <-. lia.
    - zstep. unfold SC.istrchr_post, SC.istrchr_res.
      assert (FB : SC.find_byte c str = Some 0%nat).
      { destruct (Z.eq_dec 0 len) as [E|]. { rewrite (Heq0 E) in K. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z in K. lia. }
        destruct (Hlt0 ltac:(lia)) as [Hs _]. destruct str as [|bb l]; [discriminate|]. cbn in Hs. injection Hs as ->.
        cbn. rewrite (proj2 (Z.eqb_eq _ _) K). reflexivity. }
      rewrite FB. cbn [Z.of_nat]. rewrite Z.add_0_r.
      replace (Z_to_bv 64 A) with a0 by (symmetry; apply Z_to_bv_bv_unsigned). finish.
  Qed.
End Strchr.
End ISTRCHR_W.

(** * internal_memset: one walk for both ASan builds; the byte loop for any byte (as F_irt's statement) and both loops
    for the byte 0 (as F_aintal's statement). *)
Definition imemset_items : list item :=
  [IW 0x00a666b3; IW 0x00f6f693; IW 0x02068063; IW 0x04060863; IW 0x00c50633; IW 0x00050693; IW 0x00b68023;
   IW 0x00168693; IW 0xfec69ce3; IW 0x0380006f; IW 0x02060a63; IW 0x00c50633; IW 0x00859693; IW 0x00b6e5b3;
   IW 0x01059693; IW 0x00b6e5b3; IW 0x02059693; IW 0x00b6e5b3; IW 0x00050693; IW 0x00b6b023; IW 0x00b6b423;
   IW 0x01068693; IW 0xfec6eae3; IW 0x00008067].
Local Arguments imemset_items : simpl never.

Module MI := __sanitizer_internal_memset_c.imemset_spec_F_irt.
Module MA := __sanitizer_internal_memset_c.imemset_spec_F_aintal.

Lemma list_all_repeat : forall {X} (l : list X) (x : X) k,
  length l = k -> (forall j, (j < k)%nat -> nth_error l j = Some x) -> l = repeat x k.
Proof.
  intros X l x k Hl H. apply nth_error_ext. intros j.
  destruct (Nat.lt_ge_cases j k).
  - rewrite H, nth_error_repeat by lia. reflexivity.
  - rewrite (proj2 (nth_error_None l j)) by lia. rewrite (proj2 (nth_error_None _ j)) by (rewrite repeat_length; lia). reflexivity.
Qed.

Lemma lor_land15_ne : forall n x, (0 <= n)%Z -> (0 <= x)%Z -> Z.land n 15 <> 0%Z -> Z.land (Z.lor n x) 15 <> 0%Z.
Proof.
  intros n x Hn Hx H. rewrite Z.land_lor_distr_l. intros E. apply Z.lor_eq_0_iff in E. lia.
Qed.

Section IMEMSET_W.
Variable segs : list Segment.
Variable za : Z.
Hypothesis ZCA : code_at segs za (fill za imemset_items).
Hypothesis ZOK : items_okb za 0 imemset_items = true.
Context {rc : runConstT}.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.

Section Memset.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (n : Z) (junk : list byte).
  Hypothesis MI0 : mem_inv segs m.
  Hypothesis DST : u8arr segs m (bv_unsigned a0) junk.
  Hypothesis LEN : length junk = Z.to_nat n.
  Hypothesis N : a2 = Z_to_bv 64 n.
  Hypothesis NR : (1 <= n)%Z.
  Hypothesis NB : (bv_unsigned a0 + n < 2^64)%Z.
  Hypothesis BYTEPATH : Z.land n 15 <> 0%Z.
  Hypothesis RR : rng RNG (bv_unsigned a0) n.
  Abbreviation D := (bv_unsigned a0).
  Abbreviation cb := (Z_to_bv 8 (bv_unsigned a1)).
  Abbreviation POST := (MI.imemset_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a0 a1 a4 a5
    a6 a7 t3 t4 t5 t6 m n).

  Lemma imemset_loop : forall (k : nat) (i : Z) (mc : word -> option byte) (bs : list byte),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z ->
    u8arr segs mc D bs -> length bs = Z.to_nat n -> (forall j, (j < Z.to_nat i)%nat -> nth_error bs j = Some cb) ->
    munch [(D, D + n)]%Z m mc -> wmono segs m mc -> mem_inv segs mc ->
    evtF segs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (D + i)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 24)) fc None mc (seg_rom segs)).
  Proof.
    pose proof (u8arr_bound _ _ _ _ DST) as AB. rewrite LEN in AB.
    induction k as [|k IH]; intros i mc bs Hk Hi ARR LBS DONE MU WM MI1; [exfalso; lia|].
    pose proof (u8arr_store_ok segs mc D bs i (wa (D + i)) ARR ltac:(rewrite LBS; lia) eq_refl) as SOK.
    zstep.
    pose proof (u8arr_write segs mc D bs i cb ARR ltac:(rewrite LBS; lia)) as ARR'.
    change (le1 a1) with [cb].
    store_done.
    zstep. zstep. if_cases K; zify_cond K.
    - replace (D + i + 1)%Z with (D + (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [lia | lia | exact ARR' | rewrite upd_length; exact LBS | | assumption | assumption | assumption].
      intros j Hj. destruct (Nat.eq_dec j (Z.to_nat i)).
      + subst j. rewrite nth_error_upd_same by (rewrite LBS; lia). reflexivity.
      + rewrite nth_error_upd_other by lia. apply DONE. lia.
    - zstep. zstep. unfold MI.imemset_post.
      assert (E : upd bs (Z.to_nat i) cb = repeat cb (Z.to_nat n)).
      { apply list_all_repeat. { rewrite upd_length; exact LBS. }
        intros j Hj. destruct (Nat.eq_dec j (Z.to_nat i)).
        + subst j. rewrite nth_error_upd_same by (rewrite LBS; lia). reflexivity.
        + rewrite nth_error_upd_other by lia. apply DONE. lia. }
      rewrite E in ARR'. finish.
  Qed.

  Lemma imemset_w :
    evtF segs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof.
    pose proof (u8arr_bound _ _ _ _ DST) as AB. rewrite LEN in AB.
    pose proof (munch_refl [(D, D + n)]%Z m) as MU. pose proof (wmono_refl segs m) as WM. subst a2.
    zstep. zstep. zstep. if_cases K; zify_cond K.
    { exfalso. apply (lor_land15_ne n D); try lia; first [exact K | rewrite Z.lor_comm; exact K]. }
    zstep. if_cases K1; zify_cond K1. { exfalso; lia. }
    zstep. zstep.
    replace a0 with (Z_to_bv 64 (D + 0)) at 2 by (rewrite Z.add_0_r; apply Z_to_bv_bv_unsigned).
    eapply (imemset_loop (Z.to_nat n) 0 m junk); try assumption; try lia.
  Qed.
End Memset.

Section ZMemset.
  Local Open Scope Z_scope.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
             t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
  Hypothesis MI0 : mem_inv segs m.
  Hypothesis AB : bv_unsigned a0 + bv_unsigned a2 < 2^64 /\ 0 < bv_unsigned a2.
  Hypothesis RR : rng RNG (bv_unsigned a0) (bv_unsigned a2).

  Abbreviation A := (bv_unsigned a0).
  Abbreviation n := (bv_unsigned a2).
  Abbreviation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
  Abbreviation POST := (MA.imemset_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a4 a5 a6 a7
    (bv_unsigned a0) (bv_unsigned a2) m).
  Abbreviation ST pc mm x11 x12 x13 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 x12 x13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom segs)).

  Local Ltac with_arr tac :=
    lazymatch goal with
    | ARR : u8arr ?segs ?m ?A ?bs, FIL : filled ?cb ?bs _, LEN : length ?bs = _ |- _ => tac segs ARR FIL LEN A cb
    end.
  Local Ltac fin_with cover :=
    zstep;
    with_arr ltac:(fun segs ARR FIL LEN A cb =>
      let E := fresh "E" in
      pose proof (filled_all _ _ _ FIL ltac:(cover)) as E;
      rewrite LEN in E; rewrite E in ARR;
      apply rw_cells_of_u8arr in ARR; rewrite repeat_length in ARR);
    unfold MA.imemset_post; finish; subst; assumption.

  Lemma imemset_bloop : forall (K : nat) (i : Z) (m1 : word -> option byte) (bs : list byte) (Q : Z -> Prop),
    Z.to_nat (n - i) = K ->
    u8arr segs m1 A bs -> filled (Z_to_bv 8 0) bs Q -> length bs = Z.to_nat n ->
    mem_inv segs m1 -> munch W m m1 -> wmono segs m m1 ->
    (forall j, 0 <= j < i -> Q j) -> 0 <= i < n ->
    forall x13, x13 = Z_to_bv 64 (A + i) ->
    evtF segs RNG POST (ST (za + 24) m1 (Z_to_bv 64 0) (Z_to_bv 64 (A + n)) x13).
  Proof.
    pose proof (bv_unsigned_in_range 64 a0) as R0. unfold bv_modulus in R0. cbn in R0.
    induction K as [K IH] using lt_wf_ind; intros i m1 bs Q HK ARR FIL LEN MI MU WM HQ Hi x13 ->.
    mst i 1%nat ltac:(reflexivity).
    zstep. zstep. if_cases KK; zify_cond KK.
    -
      eapply (IH (Z.to_nat (n - (i + 1))) ltac:(lia) (i + 1) _ _ _ eq_refl ARR FIL LEN MI MU WM); [|lia|f_equal; lia].
      intros j Hj. destruct (Z_lt_le_dec j i); [left; apply HQ; lia| right; lia].
    - zstep. fin_with ltac:(intros j Hj; destruct (Z_lt_le_dec j i); [left; apply HQ; lia| right; lia]).
  Qed.

  Lemma imemset_wloop : forall (K : nat) (i : Z) (m1 : word -> option byte) (bs : list byte) (Q : Z -> Prop),
    Z.to_nat (n - i) = K ->
    u8arr segs m1 A bs -> filled (Z_to_bv 8 0) bs Q -> length bs = Z.to_nat n ->
    mem_inv segs m1 -> munch W m m1 -> wmono segs m m1 ->
    (forall j, 0 <= j < i -> Q j) -> 0 <= i < n -> (exists q, i = 16 * q) -> (exists q, n = 16 * q) ->
    forall x13, x13 = Z_to_bv 64 (A + i) ->
    evtF segs RNG POST (ST (za + 76) m1 (Z_to_bv 64 0) (Z_to_bv 64 (A + n)) x13).
  Proof.
    pose proof (bv_unsigned_in_range 64 a0) as R0. unfold bv_modulus in R0. cbn in R0.
    induction K as [K IH] using lt_wf_ind; intros i m1 bs Q HK ARR FIL LEN MI MU WM HQ Hi [qi Hqi] [qn Hqn] x13 ->.
    mst i 8%nat ltac:(reflexivity).
    mst (i + 8)%Z 8%nat ltac:(reflexivity).
    zstep. zstep. if_cases KK; zify_cond KK.
    - eapply (IH (Z.to_nat (n - (i + 16))) ltac:(lia) (i + 16) _ _ _ eq_refl ARR FIL LEN MI MU WM); [|lia| exists (qi + 1); lia| exists qn; lia| f_equal; lia].
      intros j Hj. destruct (Z_lt_le_dec j i); [left; left; apply HQ; lia|]. destruct (Z_lt_le_dec j (i + 8)); [left; right; lia| right; lia].
    - fin_with ltac:(intros j Hj; destruct (Z_lt_le_dec j i); [left; left; apply HQ; lia|];
                      destruct (Z_lt_le_dec j (i + 8)); [left; right; lia| right; lia]).
  Qed.

  Lemma imemset_zw : forall junk,
    rw_cells segs m A [CB (Z.to_nat n) junk] ->
    evtF segs RNG POST (ST (za + 0x0) m (Z_to_bv 64 0) a2 a3).
  Proof.
    intros junk DST. pose proof MI0 as MI.
    pose proof (bv_unsigned_in_range 64 a0) as R0. unfold bv_modulus in R0. cbn in R0.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as ARR.
    pose proof (rw_cells_CB_length _ _ _ _ _ DST) as LEN.
    pose proof (filled_init (Z_to_bv 8 0) junk) as FIL.
    zstep. zstep.
    zstep. if_cases K0; zify_cond K0.
    -
      zstep. if_cases K1; zify_cond K1; [exfalso; lia|].
      do 7 zstep. zstep.
      assert (HA : A mod 16 = 0 /\ n mod 16 = 0).
      { rewrite Z.land_lor_distr_l in K0. apply Z.lor_eq_0_iff in K0. destruct K0 as [Kn KA].
        change 15 with (Z.ones 4) in Kn, KA. rewrite Z.land_ones in Kn, KA by zg5.
        change (2^4) with 16 in Kn, KA. lia. }
      eapply (imemset_wloop (Z.to_nat (n - 0)) 0 m _ _ eq_refl ARR FIL LEN MI MU WM); [intros j Hj; lia| lia| exists 0; lia| exists (n / 16); lia| symmetry; apply Z_to_bv_plus0].
    -
      zstep. if_cases K1; zify_cond K1; [exfalso; lia|].
      zstep. zstep.
      eapply (imemset_bloop (Z.to_nat (n - 0)) 0 m _ _ eq_refl ARR FIL LEN MI MU WM); [intros j Hj; lia| lia| symmetry; apply Z_to_bv_plus0].
  Qed.
End ZMemset.
End IMEMSET_W.

(** The contracts over the family's symbol record [SY]: each walk at the record's address with the code fact [CODE]
    there. *)
Module MZ := __sanitizer_internal_memset_c.imemset_specZ.

Theorem istrlen_c_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN11__sanitizer15internal_strlenEPKc SY) istrlen_items) :
  SL.istrlen_c segs SY.
Proof.
  unfold SL.istrlen_c. intros. rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer15internal_strlenEPKc SY)).
  eapply (istrlen_w segs _ (proj1 CODE) (proj2 CODE)); eassumption.
Qed.

Theorem istrchr_c_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN11__sanitizer15internal_strchrEPKci SY) istrchr_items) :
  SC.istrchr_c segs SY.
Proof.
  unfold SC.istrchr_c. intros. rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer15internal_strchrEPKci SY)).
  eapply (istrchr_w segs _ (proj1 CODE) (proj2 CODE)); eassumption.
Qed.

Theorem imemset_irt_c_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s___sanitizer_internal_memset SY) imemset_items) :
  MI.imemset_spec_F_irt_c segs SY.
Proof.
  unfold MI.imemset_spec_F_irt_c. intros. rewrite <- (Z.add_0_r (AsanS.s___sanitizer_internal_memset SY)).
  eapply (imemset_w segs _ (proj1 CODE) (proj2 CODE)); eassumption.
Qed.

Theorem imemset_aintal_c_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s___sanitizer_internal_memset SY) imemset_items) :
  MA.imemset_spec_F_aintal_c segs SY.
Proof.
  unfold MA.imemset_spec_F_aintal_c. intros until junk. intros -> -> -> HA Hn HAn DST MI RR.
  rewrite <- (Z.add_0_r (AsanS.s___sanitizer_internal_memset SY)).
  pose proof (imemset_zw segs _ (proj1 CODE) (proj2 CODE) RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) (Z_to_bv 64 n)
    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m MI) as H.
  rewrite !unsigned_lit in H by lia. apply (H ltac:(lia) RR junk DST).
Qed.

Theorem imemset_specZ_c_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s___sanitizer_internal_memset SY) imemset_items) :
  MZ.imemset_specZ_c segs SY.
Proof.
  unfold MZ.imemset_specZ_c. intros until junk. intros MI DST LEN NR D0 NB BP RR.
  rewrite <- (Z.add_0_r (AsanS.s___sanitizer_internal_memset SY)).
  assert (U : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  eapply evtF_mono.
  { eapply (imemset_w segs _ (proj1 CODE) (proj2 CODE) RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 (Z_to_bv 64 n)
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n junk);
      rewrite ?U; try eassumption; try reflexivity; lia. }
  intros ms' P. unfold MI.imemset_post in P. rewrite !U in P. exact P.
Qed.
End Irt.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require SoftFloat SFW1_lemmas.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals
  Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymData.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require pop_arg_c __extenddftf2_c.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Module PopArg.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RunConst Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SymPort SymAmo
  SymAmoAdd SymStep1 SymAcc SymStore SymZb SymData SymRet.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SymZb SymData SymRet.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require pop_arg_c __extenddftf2_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(** * pop_arg (musl): one walk for every build *)
Definition pop_arg_items (d_16 s___extenddftf2 : Z) : list item :=
  [IW 0xff758593; IW 0x01100693; IW 0x0eb6ec63; IW 0x00259593; IA 13 d_16; IL (addi_word 13 13) d_16 4;
   IW 0x00d585b3; IW 0x0005a583; IW 0x00d585b3; IW 0x00058067; IW 0x00063583; IW 0x00858693; IW 0x00d63023;
   IW 0x0005b583; IW 0x00b53023; IW 0x00008067; IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x00063583;
   IW 0x00858693; IW 0x00d63023; IW 0x0005b507; IW 0x00050413; IJ 1 s___extenddftf2; IW 0x00a43023; IW 0x00b43423;
   IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023;
   IW 0x00058583; IW 0x00b53023; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005e583;
   IW 0x00b53023; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x00059583; IW 0x00b53023;
   IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005c583; IW 0x00b53023; IW 0x00008067;
   IW 0x00063583; IW 0x00f58593; IW 0xff05f593; IW 0x01058693; IW 0x00d63023; IW 0x0005b603; IW 0x0085b583;
   IW 0x00c53023; IW 0x00b53423; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005d583;
   IW 0x00b53023; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005a583; IW 0x00b53023;
   IW 0x00008067].

Lemma firstn4_le8 : forall w : word, firstn 4 (le8 w) = le4 w.
Proof. intros w. reflexivity. Qed.

Lemma va_read8 : forall segs m VA slots (i : Z) w a,
  bytes_at segs m VA (u64s slots) -> nth_error slots (Z.to_nat i) = Some w -> (0 <= i)%Z -> a = wa (VA + 8 * i) ->
  ov_read_bytes segs m a 8 = Some (le8 w).
Proof.
  intros segs m VA slots i w a Hb Hn Hi ->.
  destruct (u64s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (8 * i)%Z with (Z.of_nat (8 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m VA (u64s slots) (8 * Z.to_nat i) 8 Hb).
  2:{ rewrite Eu, !length_app, length_le8, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le8; lia).
  rewrite length_le8, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma va_read4 : forall segs m VA slots (i : Z) w a,
  bytes_at segs m VA (u64s slots) -> nth_error slots (Z.to_nat i) = Some w -> (0 <= i)%Z -> a = wa (VA + 8 * i) ->
  ov_read_bytes segs m a 4 = Some (le4 w).
Proof.
  intros segs m VA slots i w a Hb Hn Hi ->.
  destruct (u64s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (8 * i)%Z with (Z.of_nat (8 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m VA (u64s slots) (8 * Z.to_nat i) 4 Hb).
  2:{ rewrite Eu, !length_app, length_le8, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app. rewrite length_le8. change (4 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r.
  rewrite firstn4_le8. reflexivity.
Qed.

Lemma sym_ro_c4_image : forall segs m A v, mem_inv segs m ->
  ro_bytes_b segs A (cbytes (C4 v)) = true -> (0 <= A)%Z -> (A + 4 <= 2^64)%Z -> ro_cells segs m A [C4 v].
Proof.
  intros segs m A v MI B L H.
  assert (C : ro_cells segs m A [CB (length (cbytes (C4 v))) (cbytes (C4 v))]).
  { apply ro_cells_image; [exact MI | exact B | exact L | cbn; lia]. }
  destruct C as [_ C]. split; [split; exact I | exact C].
Qed.

(** lw sign-extends a 32-bit word: pop_arg's jump-table entries and atexit's slot count are below 2^31. *)
Lemma pa_sx32_small : forall z, (0 <= z < 2^31)%Z -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold sx32. rewrite unsigned_lit by lia. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite Z.mod_small by lia. lia.
Qed.

Local Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.

Section POPARG.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variables za d_16 s___extenddftf2 : Z.
Hypothesis ZCA : code_at segs za (fill za (pop_arg_items d_16 s___extenddftf2)).
Hypothesis ZOK : items_okb za 0 (pop_arg_items d_16 s___extenddftf2) = true.
Hypothesis ZRG_d_16 : (img_lo <= d_16 /\ d_16 + 0x1000 <= img_hi)%Z.
(** The jump table at [d_16]: the four entries that the four types read (9, 10, 11, 25), each the distance from
    [d_16] to its case, which lies above the table and less than 2^31 after it. *)
Hypothesis ZJT : (d_16 <= za /\ za + 0x200 - d_16 < 2^31)%Z.
Hypothesis ZRO_jt : zbundle (ro_bytes_b segs d_16 (cbytes (C4 (Z_to_bv 64 (za + 0x28 - d_16))))%Z = true
  /\ ro_bytes_b segs (d_16 + 4) (cbytes (C4 (Z_to_bv 64 (za + 0x11c - d_16))))%Z = true
  /\ ro_bytes_b segs (d_16 + 8) (cbytes (C4 (Z_to_bv 64 (za + 0x94 - d_16))))%Z = true
  /\ ro_bytes_b segs (d_16 + 64) (cbytes (C4 (Z_to_bv 64 (za + 0x40 - d_16))))%Z = true).
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Context {rc : runConstT}.
Variable RNG : footprint.
(** The callee's contract (__extenddftf2), at the walk's footprint. *)
Hypothesis ZB_ext : zbundle (forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv segs m ->
  evtF segs RNG (__extenddftf2_c.extenddftf2.extenddftf2_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      F fc (f128_of_d (bv_unsigned (reg_get F 10))) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s___extenddftf2) fc None m (seg_rom segs))).

Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, img_lo, img_hi, za, d_16, s___extenddftf2, ZCA, ZOK,
  ZRG_d_16, ZJT, ZRO_jt, ZIMG, RNG, ZB_ext) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments pop_arg_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
(** The type test, the jump-table load at [d_16 + 4 * (ty - 9)] and the jump to [za + entry]. *)
Local Ltac jt_addr :=
  first [ rewrite Z.add_0_l
        | match goal with |- context [(?k + d_16)%Z] => is_Zlit k; rewrite (Z.add_comm k d_16) end ].
Local Ltac jt_jump :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 (?z + ?k - ?d + ?d))) _ _ _ _) =>
    replace (z + k - d + d)%Z with (z + k)%Z by ring; ret_norm end;
  repeat match goal with
    | H : ro_cells _ _ _ [C4 _] |- _ => clear H
    | H : ro_bytes_b _ _ (cbytes (C4 _)) = true |- _ => clear H
    | H : rng _ d_16 68 |- _ => clear H
    end.
Local Ltac jt_dispatch :=
  zstep; zstep; zstep; if_lit; zstep; zstep; zstep; jt_addr; zstep; rewrite pa_sx32_small by lia; zstep; zstep; jt_jump.

(** The walk ends in the continuation [K]: the exit state, with the facts the walk proves of it. *)
Lemma pop_arg_w : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte)
    (VA : Z) (slots : list word) (i ty : Z) (slot x y : word) (K : machine_state -> Prop),
  rw_cells segs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
  pop_arg_c.pop_arg.va_area segs m VA slots -> nth_error slots (Z.to_nat i) = Some slot -> (0 <= i)%Z ->
  rw_cells segs m (bv_unsigned a0) [C8 x; C8 y] ->
  stk segs m (bv_unsigned sp - 16) (bv_unsigned sp) ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 ty ->
  (ty = pop_arg_c.pop_arg.T_PTR \/ ty = pop_arg_c.pop_arg.T_INT \/ ty = pop_arg_c.pop_arg.T_UINT
   \/ ty = pop_arg_c.pop_arg.T_DBL) ->
  (16 <= bv_unsigned sp)%Z ->
  (bv_unsigned sp <= bv_unsigned a2)%Z -> (bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a2 + 8 <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= bv_unsigned a2)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a2 \/ bv_unsigned a2 + 8 <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= VA)%Z ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG (bv_unsigned sp - 16) 16 -> rng RNG (bv_unsigned a2) 8 ->
  rng RNG (bv_unsigned a0) 16 -> rng RNG VA (8 * Z.of_nat (length slots)) ->
  (forall t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' (Ft : bvmap 5 word) m',
     munch [(bv_unsigned sp - 16, bv_unsigned sp); (bv_unsigned a2, bv_unsigned a2 + 8);
            (bv_unsigned a0, bv_unsigned a0 + 16)]%Z m m' ->
     wmono segs m m' -> mem_inv segs m' -> stk segs m' (bv_unsigned sp - 16) (bv_unsigned sp) ->
     rw_cells segs m' (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * (i + 1)))] ->
     rw_cells segs m' (bv_unsigned a0)
       [C8 (pop_arg_c.pop_arg.pop_arg_lo ty slot); C8 (pop_arg_c.pop_arg.pop_arg_hi ty slot y)] ->
     pop_arg_c.pop_arg.va_area segs m' VA slots ->
     (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k) ->
     K (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4'
              t5' t6')
           Ft (ret_pc ra) fc None m' (seg_rom segs))) ->
  evtF segs RNG K
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof. zport_use.
  intros until K. intros APC VAA NTH Hi ARGC ST MI -> TY SPLO A2 A0 SEP1 SEP2 SEP3 SEP4 RIMG RFR RAP RARG RVA HK.
  pose_word_ranges.
  pose proof (bytes_at_bound _ _ _ _ VAA) as VB. rewrite u64s_length in VB. unfold pop_arg_c.pop_arg.va_area in VAA.
  assert (IL : (Z.to_nat i < length slots)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
  destruct ZRO_jt as (J0 & J1 & J2 & J16).
  pose proof (sym_ro_c4_image segs m d_16 _ MI J0 ltac:(lia) ltac:(lia)) as JC0.
  pose proof (sym_ro_c4_image segs m (d_16 + 4) _ MI J1 ltac:(lia) ltac:(lia)) as JC1.
  pose proof (sym_ro_c4_image segs m (d_16 + 8) _ MI J2 ltac:(lia) ltac:(lia)) as JC2.
  pose proof (sym_ro_c4_image segs m (d_16 + 64) _ MI J16 ltac:(lia) ltac:(lia)) as JC16.
  set (AP := bv_unsigned a2) in *. replace a2 with (Z_to_bv 64 AP) by (unfold AP; rewrite Z_to_bv_bv_unsigned; reflexivity).
  set (ARG := bv_unsigned a0) in *. replace a0 with (Z_to_bv 64 ARG) by (unfold ARG; rewrite Z_to_bv_bv_unsigned; reflexivity).
  assert (RJT : rng RNG d_16 68) by (eapply rng_sub'; [exact RIMG | lia]).
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AP, AP + 8); (ARG, ARG + 16)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  destruct TY as [-> | [-> | [-> | ->]]];
    unfold pop_arg_c.pop_arg.T_PTR, pop_arg_c.pop_arg.T_INT, pop_arg_c.pop_arg.T_UINT, pop_arg_c.pop_arg.T_DBL.
  -
    jt_dispatch.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 segs mc VA slots i slot _ VAA NTH Hi
      eq_refl) as RD end.
    zstep. clear RD. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    apply evtF_done. eapply HK; try eassumption. intros k Hk. reflexivity.
  -
    jt_dispatch.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read4 segs mc VA slots i slot _ VAA NTH Hi
      eq_refl) as RD end.
    zstep. clear RD. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    apply evtF_done. eapply HK; try eassumption. intros k Hk. reflexivity.
  -
    jt_dispatch.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read4 segs mc VA slots i slot _ VAA NTH Hi
      eq_refl) as RD end.
    zstep. clear RD. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    apply evtF_done. eapply HK; try eassumption. intros k Hk. reflexivity.
  -
    jt_dispatch.
    carve_frame 16%nat ST.
    zstep. zstep. zstep.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 segs mc VA slots i slot _ VAA NTH Hi
      eq_refl) as RD end.
    zstep. clear RD. zstep.
    zstep. call_sp ZB_ext. 1:{ assumption. }
    rewrite freg_get_same by reflexivity.
    zstep. zstep. zstep. zstep. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; try eassumption.
    { intros k Hk. apply freg_get_other. unfold bv_eqb. apply Z.eqb_neq. change (bv_unsigned 10) with 10%Z. lia. }
Qed.
End POPARG.

(** The contract [pop_arg_c] over the family's symbol record [SY]: the walk at the record's address, the image's
    extent 0x10000 .. 0x10000 + (img_hi - img_lo), the code fact [CODE], the jump table at [d_16] (no symbol) with
    its four entries ([RO_jt]) and range facts, and the callee's contract [HE]. *)
Theorem pop_arg_c_w (segs : list Segment) (SY : AsanS.t) (d_16 : Z)
    (CODE : code_ok segs (AsanS.s_pop_arg SY) (pop_arg_items d_16 (AsanS.s___extenddftf2 SY)))
    (RG_d_16 : (0x10000 <= d_16 /\ d_16 + 0x1000 <= 0x10000 + (AsanS.img_hi segs - AsanS.img_lo segs))%Z)
    (JT : (d_16 <= AsanS.s_pop_arg SY /\ AsanS.s_pop_arg SY + 0x200 - d_16 < 2^31)%Z)
    (RO_jt : zbundle (ro_bytes_b segs d_16 (cbytes (C4 (Z_to_bv 64 (AsanS.s_pop_arg SY + 0x28 - d_16))))%Z = true
      /\ ro_bytes_b segs (d_16 + 4) (cbytes (C4 (Z_to_bv 64 (AsanS.s_pop_arg SY + 0x11c - d_16))))%Z = true
      /\ ro_bytes_b segs (d_16 + 8) (cbytes (C4 (Z_to_bv 64 (AsanS.s_pop_arg SY + 0x94 - d_16))))%Z = true
      /\ ro_bytes_b segs (d_16 + 64) (cbytes (C4 (Z_to_bv 64 (AsanS.s_pop_arg SY + 0x40 - d_16))))%Z = true))
    (IMG : (0 <= AsanS.img_hi segs - AsanS.img_lo segs <= 0x7ffe8000)%Z)
    (HE : __extenddftf2_c.extenddftf2.extenddftf2_c segs SY) :
  pop_arg_c.pop_arg.pop_arg_c segs SY.
Proof.
  unfold pop_arg_c.pop_arg.pop_arg_c. intros RNG.
  rewrite <- (Z.add_0_r (AsanS.s_pop_arg SY)).
  assert (ZI : (0 <= 0x10000 /\ 0x10000 + (0x10000 + (AsanS.img_hi segs - AsanS.img_lo segs) - 0x10000)
                <= 0x7fff8000)%Z) by lia.
  pose proof (pop_arg_w segs 0x10000 (0x10000 + (AsanS.img_hi segs - AsanS.img_lo segs)) (AsanS.s_pop_arg SY) d_16
    (AsanS.s___extenddftf2 SY) (proj1 CODE) (proj2 CODE) RG_d_16 JT RO_jt ZI RNG (HE RNG)) as W.
  replace (0x10000 + (AsanS.img_hi segs - AsanS.img_lo segs) - 0x10000)%Z
    with (AsanS.img_hi segs - AsanS.img_lo segs)%Z in W by ring.
  intros until y. intros. eapply W; try eassumption.
  intros t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft m' MU WM MI' ST' AP' ARG' VA' RG'.
  unfold pop_arg_c.pop_arg.pop_arg_post.
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', Ft, m'.
  split; [cbv delta [mkR]; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
  split; [exact ST'|].
  split; [exact AP'|]. split; [exact ARG'|]. split; [exact VA'|exact RG'].
Qed.
End PopArg.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN6__asan16GetCurrentThreadEv_c
  _ZN6__asan21GetCurrentThreadStatsEv_c.
Module TStats.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SymPort SymAmo
  SymAmoAdd SymStep1 SymAcc SymStore SymZb.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SymZb.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN6__asan16GetCurrentThreadEv_c
  _ZN6__asan21GetCurrentThreadStatsEv_c.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(** The image box of the closing theorems: the record's [_rng] facts lie in [0x10000, 0x5f7000), below ASan's low
    shadow; a boolean computation. *)
Lemma zimg_box : 0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000.
Proof. split; apply Z.leb_le; reflexivity. Qed.

(** * GetCurrentThreadStats *)
Definition _ZN6__asan21GetCurrentThreadStatsEv_items (s__ZN6__asan16GetCurrentThreadEv d_36 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IJ 1 s__ZN6__asan16GetCurrentThreadEv; IW 0x00050c63; IW 0x7ff50513;
   IW 0x2f150513; IW 0x00813083; IW 0x01010113; IW 0x00008067; IA 10 d_36; IL (addi_word 10 10) d_36 4;
   IW 0x00813083; IW 0x01010113; IW 0x00008067].

Section TSTATS.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable s__ZN6__asan16GetCurrentThreadEv : Z.
Variable s__ZN6__asanL20unknown_thread_statsE : Z.
Variable s__ZN6__asanL14tsd_key_initedE : Z.
Variable s__ZN6__asanL7tsd_keyE : Z.
Variable s____environ : Z.
Variable s___pthread_tsd_main : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN6__asan21GetCurrentThreadStatsEv_items s__ZN6__asan16GetCurrentThreadEv
  s__ZN6__asanL20unknown_thread_statsE)).
Hypothesis ZOK : items_okb za 0 (_ZN6__asan21GetCurrentThreadStatsEv_items s__ZN6__asan16GetCurrentThreadEv
  s__ZN6__asanL20unknown_thread_statsE) = true.
Hypothesis ZRG_s__ZN6__asanL14tsd_key_initedE :
  img_lo <= s__ZN6__asanL14tsd_key_initedE /\ s__ZN6__asanL14tsd_key_initedE + 0x1000 <= img_hi.
Hypothesis ZRG_s__ZN6__asanL7tsd_keyE : img_lo <= s__ZN6__asanL7tsd_keyE /\ s__ZN6__asanL7tsd_keyE + 0x1000 <= img_hi.
Hypothesis ZRG_s____environ : img_lo <= s____environ /\ s____environ + 0x1000 <= img_hi.
Hypothesis ZRG_s___pthread_tsd_main : img_lo <= s___pthread_tsd_main /\ s___pthread_tsd_main + 0x1000 <= img_hi.
Hypothesis ZIMG : 0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000.
Context {rc : runConstT}.
Variable RNG : footprint.
(** The callee's contract (GetCurrentThread), over the walk's variables and footprint. *)
Hypothesis ZB_gct : zbundle (forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (ctx t lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 208) ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 120) [C8 (Z_to_bv 64 s___pthread_tsd_main)] ->
  rw_cells segs m s___pthread_tsd_main [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 t) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom segs))).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, img_lo, img_hi, za, s__ZN6__asan16GetCurrentThreadEv,
  s__ZN6__asanL20unknown_thread_statsE, s__ZN6__asanL14tsd_key_initedE, s__ZN6__asanL7tsd_keyE, s____environ,
  s___pthread_tsd_main, ZCA, ZOK, ZRG_s__ZN6__asanL14tsd_key_initedE, ZRG_s__ZN6__asanL7tsd_keyE, ZRG_s____environ,
  ZRG_s___pthread_tsd_main, ZIMG, RNG, ZB_gct) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan21GetCurrentThreadStatsEv_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

Lemma thread_stats_w : forall (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
  s10
    s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 208) ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 120) [C8 (Z_to_bv 64 s___pthread_tsd_main)] ->
  rw_cells segs m s___pthread_tsd_main [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> _ZN6__asan21GetCurrentThreadStatsEv_c.thread_stats.iclr t 4096 -> t + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof. zport_use.
  intros until m. intros ST CEIL LO MI TP TI TK T88 TSD CT CX0 CX1 T0 T1 RIMG RSTK RCTX.
  unfold _ZN6__asan21GetCurrentThreadStatsEv_c.thread_stats.iclr,
    _ZN6__asan21GetCurrentThreadStatsEv_c.thread_stats.AIMG_LO,
    _ZN6__asan21GetCurrentThreadStatsEv_c.thread_stats.AIMG_HI in T0.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  carve_frame 16%nat ST.
  do 2 step.
  step. call_sp ZB_gct.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ (_ + 152) _ => exact CT
       | |- rw_cells _ _ _ _ => assumption
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- rng _ _ _ => solve_rng
       | |- _ => atop_facts; lia
       end.
  rename POST into ST.
  step. if_cases K0; zify_cond K0. { exfalso. lia. }
  zstep. zstep.
  do 3 step.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
End TSTATS.

(** The contract, over the record: the callee's contract is a hypothesis; the image's extent is [IMG]. *)
Theorem thread_stats_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN6__asan21GetCurrentThreadStatsEv SY)
      (_ZN6__asan21GetCurrentThreadStatsEv_items (AsanS.s__ZN6__asan16GetCurrentThreadEv SY)
         (AsanS.s__ZN6__asanL20unknown_thread_statsE SY)))
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000) = true)
    (HG : _ZN6__asan16GetCurrentThreadEv_c.get_current_thread.get_current_thread_c segs SY) :
  _ZN6__asan21GetCurrentThreadStatsEv_c.thread_stats.thread_stats_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asan16GetCurrentThreadEv_c.get_current_thread.get_current_thread_c in HG. rewrite EI in HG.
  unfold _ZN6__asan21GetCurrentThreadStatsEv_c.thread_stats.thread_stats_c. rewrite EI. intros RNG.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan21GetCurrentThreadStatsEv SY)).
  exact (thread_stats_w segs 0x10000 0x5f7000 (AsanS.s__ZN6__asan21GetCurrentThreadStatsEv SY)
    (AsanS.s__ZN6__asan16GetCurrentThreadEv SY) (AsanS.s__ZN6__asanL20unknown_thread_statsE SY)
    (AsanS.s__ZN6__asanL14tsd_key_initedE SY) (AsanS.s__ZN6__asanL7tsd_keyE SY) (AsanS.s____environ SY)
    (AsanS.s___pthread_tsd_main SY) (proj1 CODE) (proj2 CODE) (AsanS.s__ZN6__asanL14tsd_key_initedE_rng SY)
    (AsanS.s__ZN6__asanL7tsd_keyE_rng SY) (AsanS.s____environ_rng SY) (AsanS.s___pthread_tsd_main_rng SY) zimg_box
    RNG (HG RNG)).
Qed.
End TStats.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN11__sanitizer18internal_allocatorEv_c.
Module IAlloc.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF StrwF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RunConst InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SymPort SymAmo
  SymAmoAdd SymStep1 SymAcc SymStore SymZb SymRet.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SymZb SymRet.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require __sanitizer_internal_memset_c
  _ZN11__sanitizer18internal_allocatorEv_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::=
  first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.

Module MSA := __sanitizer_internal_memset_c.imemset_spec_F_aintal.

(** The lr/sc pair on the spin mutex masks its address with -4: below a byte address, the 4-aligned word. *)
Lemma land_m4_down : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551612 = x - x mod 4.
Proof.
  intros x Hx.
  replace 18446744073709551612 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 2))) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by zg5. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by zg5.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by zg5. change (2^2) with 4.
  Z.div_mod_to_equations. lia.
Qed.

(** The flag word (flag byte, mutex byte, two zero bytes) as one 4-byte cell, both ways, for the two values that the
    walk meets. *)
Lemma rw_c1x4_c4 : forall segs m A, rw_cells segs m A [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
  C1 (Z_to_bv 8 0)] -> rw_cells segs m A [C4 (Z_to_bv 64 0)].
Proof.
  intros segs m A H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn. repeat match goal with
  | |- (_ :: _) = (_ :: _) => f_equal
  | |- @eq (bv _) _ _ => apply bv_eq; reflexivity
  end.
Qed.
Lemma rw_c4_c1x4 : forall segs m A, rw_cells segs m A [C4 (Z_to_bv 64 256)] ->
  rw_cells segs m A [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Proof.
  intros segs m A H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn. repeat match goal with
  | |- (_ :: _) = (_ :: _) => f_equal
  | |- @eq (bv _) _ _ => apply bv_eq; reflexivity
  end.
Qed.

(** A stack-like range as one cell and back; three adjacent ranges as one; eight zero bytes in a zeroed cell. *)
Lemma ia_stk_cb : forall segs m lo hi, stk segs m lo hi -> lo <= hi ->
  exists bs, rw_cells segs m lo [CB (Z.to_nat (hi - lo)) bs].
Proof.
  intros segs m lo hi ST Hle. destruct (stk_carve segs m lo hi (Z.to_nat (hi - lo)) ST ltac:(lia)) as [_ [bs H]].
  exists bs. rewrite Z2Nat.id in H by lia. replace (hi - (hi - lo)) with lo in H by lia. exact H.
Qed.
Lemma ia_stk_of_cb : forall segs m lo n bs, rw_cells segs m lo [CB (Z.to_nat n) bs] -> 0 <= n ->
  stk segs m lo (lo + n).
Proof.
  intros segs m lo n bs H Hn. pose proof (stk_of_rw_cells segs m lo _ H) as S. cbn [cells_size csize] in S.
  rewrite Nat.add_0_r, Z2Nat.id in S by lia. exact S.
Qed.
Lemma ia_stk_merge3 : forall segs m a b c d, stk segs m a b -> stk segs m b c -> stk segs m c d -> a <= b <= c ->
  c <= d -> stk segs m a d.
Proof. intros. eapply stk_merge; [| eapply stk_merge; [| | ]|]; eauto; lia. Qed.
Lemma ia_cb_zero_le8 : forall segs m A n j,
  rw_cells segs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
  0 <= j -> 8 * j + 8 <= n ->
  bytes_at segs m (A + 8 * j) (le8 (Z_to_bv 64 0)).
Proof.
  intros segs m A n j [[_ HB] _] Hj Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  destruct HB as (H0 & H1 & HB). rewrite repeat_length in H1, HB.
  split; [lia|]. split; [rewrite length_le8; lia|].
  intros i Hi. rewrite length_le8 in Hi.
  replace (A + 8 * j + Z.of_nat i) with (A + Z.of_nat (Z.to_nat (8 * j) + i)) by lia.
  rewrite HB by lia. rewrite nth_error_repeat' by lia.
  replace (le8 (Z_to_bv 64 0)) with (repeat (Z_to_bv 8 0) 8) by reflexivity.
  rewrite nth_error_repeat' by lia. reflexivity.
Qed.

(** A word term [Z_to_bv 64 e] with [e] closed: [e] as its numeral. *)
Local Ltac zclosed :=
  repeat match goal with |- context [Z_to_bv 64 ?e] =>
    tryif is_Zlit e then fail else (let v := eval cbn in e in is_Zlit v; change e with v)
  end.

(** * internal_allocator: one walk for both ASan builds *)
Definition _ZN11__sanitizer18internal_allocatorEv_items (d_24 d_124 s___sanitizer_internal_memset d_228 c_244
    s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z) : list item :=
  [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IA 10 d_24;
   IL (addi_word 8 10) d_24 4; IW 0x00040503; IW 0x0230000f; IW 0x0e051e63; IW 0x00140513; IW 0x0ff00593;
   IW 0x00100613; IW 0xffc57693; IW 0x00357713; IW 0x00371713; IW 0x00e595bb; IW 0x00e6163b; IW 0x1406a7af;
   IW 0x00060813; IW 0x0107c833; IW 0x00b87833; IW 0x0107c833; IW 0x1906a82f; IW 0xfe0814e3; IW 0x00e7d5bb;
   IW 0x0ff5f593; IW 0x0c059c63; IW 0x00040503; IW 0x0a051263; IA 10 d_124; IW 0x000815b7;
   IL (addi_word 9 10) d_124 8; IW 0x0085851b; IW 0x00a48533; IW 0x02800613; IW 0x00000593;
   IJ 1 s___sanitizer_internal_memset; IW 0x00048023; IW 0x00848513; IW 0x00040637; IW 0x000409b7; IW 0x00000593;
   IJ 1 s___sanitizer_internal_memset; IW 0x0409851b; IW 0x00a48533; IW 0x01b00613; IW 0x00761613; IW 0x00000593;
   IJ 1 s___sanitizer_internal_memset; IW 0x00041937; IW 0xdc09051b; IW 0x00a48533; IW 0x2489861b; IW 0x00000593;
   IJ 1 s___sanitizer_internal_memset; IA 10 d_228; IL (load_word 3 19 10) d_228 4; IW 0x0009b503; IW 0x00051663;
   IJ 1 c_244; IW 0x00a9b023; IW 0x012485b3; IW 0xdd09061b; IW 0x00c48633; IW 0x00100693; IW 0xdca5b023;
   IW 0xdcc5b423; IW 0x0310000f; IW 0x00d40023; IW 0x0310000f; IW 0x000400a3; IA 10 d_124;
   IL (addi_word 10 10) d_124 4; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983;
   IW 0x03010113; IW 0x00008067; IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; IW 0x00040503; IW 0xfc0516e3;
   IW 0xf29ff06f].

Section IALLOC_W.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable s__ZN11__sanitizerL30internal_allocator_initializedE : Z.
Variable s__ZN11__sanitizerL26internal_alloc_placeholderE : Z.
Variable s___sanitizer_internal_memset : Z.
Variable g__ZN11__sanitizer14PageSizeCachedE : Z.
Variable s__ZN11__sanitizer11GetPageSizeEv : Z.
Variable s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z.
Variable s__ZN11__sanitizer14PageSizeCachedE : Z.
Abbreviation FL := s__ZN11__sanitizerL30internal_allocator_initializedE.
Abbreviation BA := s__ZN11__sanitizerL26internal_alloc_placeholderE.
Abbreviation GP := g__ZN11__sanitizer14PageSizeCachedE.
Abbreviation PS := s__ZN11__sanitizer14PageSizeCachedE.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer18internal_allocatorEv_items FL BA
  s___sanitizer_internal_memset GP s__ZN11__sanitizer11GetPageSizeEv s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer18internal_allocatorEv_items FL BA s___sanitizer_internal_memset GP
  s__ZN11__sanitizer11GetPageSizeEv s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv) = true.
Hypothesis ZRG_s__ZN11__sanitizerL30internal_allocator_initializedE : img_lo <= FL /\ FL + 0x1000 <= img_hi.
Hypothesis ZRG_s__ZN11__sanitizerL26internal_alloc_placeholderE : img_lo <= BA /\ BA + 0x1000 <= img_hi.
Hypothesis ZRG_g__ZN11__sanitizer14PageSizeCachedE : img_lo <= GP /\ GP + 0x1000 <= img_hi.
Hypothesis ZRG_s__ZN11__sanitizer14PageSizeCachedE : img_lo <= PS /\ PS + 0x1000 <= img_hi.
(** Order facts: the GOT slot lies below the placeholder, the placeholder below the flag word, the flag word below
    the page size; the flag word is 8-aligned. *)
Hypothesis ZORD : ((GP + 8 <=? BA) && (BA + 0x81030 <=? FL) && (FL + 4 <=? PS) && (FL mod 8 =? 0))%Z = true.
Hypothesis ZIMG : 0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000.
Context {rc : runConstT}.
Variable RNG : footprint.
(** The callee's contract (internal_memset), at the walk's footprint. *)
Hypothesis ZB_ms : zbundle (forall (A n : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 n -> 0 <= A -> 0 < n -> A + n < 2^64 ->
  rw_cells segs m A [CB (Z.to_nat n) junk] ->
  mem_inv segs m ->
  rng RNG A n ->
  evtF segs RNG (MSA.imemset_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a4 a5 a6 a7 A n m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s___sanitizer_internal_memset) fc None m (seg_rom segs))).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, img_lo, img_hi, za, FL, BA,
  s___sanitizer_internal_memset, GP, s__ZN11__sanitizer11GetPageSizeEv, s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv,
  PS, ZCA, ZOK, ZRG_s__ZN11__sanitizerL30internal_allocator_initializedE,
  ZRG_s__ZN11__sanitizerL26internal_alloc_placeholderE, ZRG_g__ZN11__sanitizer14PageSizeCachedE,
  ZRG_s__ZN11__sanitizer14PageSizeCachedE, ZORD, ZIMG, RNG, ZB_ms) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer18internal_allocatorEv_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.
Local Ltac ia_side :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- @eq word _ _ => reflexivity
  | |- rw_cells _ _ _ _ => eassumption
  | |- mem_inv _ _ => assumption
  | |- _ => zg5
  end.
Local Ltac ia_amo := pcnorm; let HF := fresh "HF" in sfetchq ZCA ZOK HF; first [ sstep_lr HF | sstep_sc HF ]; zsimp;
  pcnorm.

Lemma ialloc_w : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (ia : bool) (lo : Z) (K : machine_state -> Prop),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  rw_cells segs m FL [C1 (Z_to_bv 8 (if ia then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  stk segs m BA (BA + 0x81030) ->
  (ia = true -> forall j, 0 <= j < 32768 -> bytes_at segs m (BA + 8 + 8 * j) (le8 (Z_to_bv 64 0))) ->
  rw_cells segs m GP [C8 (Z_to_bv 64 PS)] -> rw_cells segs m PS [C8 (Z_to_bv 64 4096)] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall t0' t1' t2' a1' a2' a3' a4' a5' a6' t3' t4' t5' t6' m',
     munch [(bv_unsigned sp - 48, bv_unsigned sp); (BA, BA + 0x81030); (FL, FL + 4)] m m' ->
     wmono segs m m' -> mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) ->
     rw_cells segs m' FL [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
     stk segs m' BA (BA + 0x81030) ->
     (forall j, 0 <= j < 32768 -> bytes_at segs m' (BA + 8 + 8 * j) (le8 (Z_to_bv 64 0))) ->
     K (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 BA) a1' a2' a3' a4' a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
              s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evtF segs RNG K
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof. zport_use.
  intros until K. intros ST CEIL LO MI FLC IA Z2 PG1 PG2 RIMG RSTK HK.
  pose proof ZORD as ZO. apply andb_prop in ZO as [O123 O4]. apply andb_prop in O123 as [O12 O3].
  apply andb_prop in O12 as [O1 O2]. apply Z.leb_le in O1, O2, O3. apply Z.eqb_eq in O4.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  carve_frame 48%nat ST.
  do 6 zstep.
  zstep. zstep.
  destruct ia.
  -
    zstep. zstep. zstep. if_lit.
    zstep. zstep.
    do 6 zstep.
    release_frame FR ST (bv_unsigned sp). apply evtF_done. eapply HK; try eassumption.
    + eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros q Hq; lia.
    + intros j Hj. eapply bytes_at_transport; [exact (Z2 eq_refl j Hj) | exact MU |].
      cbn [disjoint_from]. rewrite length_le8. lia.
  -
    apply (munch_weaken _ [(bv_unsigned sp + -48, bv_unsigned sp); (BA, BA + 0x81030); (FL, FL + 4)]%Z) in MU.
    2:{ unfold sub_fp; cbn [outside]; intros q Hq; lia. }
    clear Z2.
    zstep. zstep. zstep. if_lit.
    do 8 zstep.
    assert (E3 : Z.land (FL + 1) 3 = 1).
    { change 3 with (Z.ones 2). rewrite Z.land_ones by zg5. change (2^2) with 4. Z.div_mod_to_equations. lia. }
    assert (E4 : Z.land (FL + 1) 18446744073709551612 = FL).
    { rewrite land_m4_down by lia. Z.div_mod_to_equations. lia. }
    rewrite ?E3, ?E4. zclosed.
    apply rw_c1x4_c4 in FLC.
    ia_amo. rewrite PopArg.pa_sx32_small by zg5.
    do 4 zstep. zclosed.
    ia_amo.
    zstep. if_lit.
    zstep. zstep. zclosed. zstep. if_lit.
    apply rw_c4_c1x4 in FLC.
    zstep. zstep. if_lit.
    do 7 zstep.
    carve_frame 40%nat IA.
    step. call_sp (ZB_ms (BA + 528392) 40).
    all: try ia_side.
    rename POST into Z1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm BA (BA + 8) (BA + 528392) IA ltac:(lia)) as [IA0 IA1];
      destruct (ia_stk_cb segs mm BA (BA + 8) IA0 ltac:(lia)) as [junk1 FR1] end.
    clear IA IA0. replace (Z.to_nat (BA + 8 - BA)) with 8%nat in FR1 by lia.
    zstep.
    do 4 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm (BA + 8) (BA + 262152) (BA + 528392) IA1 ltac:(lia)) as [IA2 IA3];
      destruct (ia_stk_cb segs mm (BA + 8) (BA + 262152) IA2 ltac:(lia)) as [junk2 DST2] end.
    clear IA1 IA2. replace (BA + 262152 - (BA + 8)) with 262144 in DST2 by lia.
    step. call_sp (ZB_ms (BA + 8) 262144).
    all: try ia_side.
    rename POST into Z2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (MAP : forall j, 0 <= j < 32768 -> bytes_at segs mm (BA + 8 + 8 * j) (le8 (Z_to_bv 64 0)))
        by (intros j Hj; apply (ia_cb_zero_le8 _ _ _ _ _ Z2); lia);
      pose proof (ia_stk_of_cb segs mm (BA + 8) 262144 _ Z2 ltac:(zg5)) as IA2;
      pose proof (munch_refl [(BA + 262208, BA + 528392); (FL, FL + 4)]%Z mm) as MUm;
      pose proof (wmono_refl segs mm) as WMm end.
    clear Z2.
    do 5 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm (BA + 262152) (BA + 262208) (BA + 528392) IA3 ltac:(lia)) as [IAg IA4];
      destruct (stk_split segs mm (BA + 262208) (BA + 265664) (BA + 528392) IA4 ltac:(lia)) as [IA5 IA6];
      destruct (ia_stk_cb segs mm (BA + 262208) (BA + 265664) IA5 ltac:(lia)) as [junk3 DST3] end.
    clear IA3 IA4 IA5. replace (BA + 265664 - (BA + 262208)) with 3456 in DST3 by lia.
    step. call_sp (ZB_ms (BA + 262208) 3456).
    all: try ia_side.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ia_stk_of_cb segs mm (BA + 262208) 3456 _ POST ltac:(zg5)) as IA5 end.
    clear POST.
    do 5 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (ia_stk_cb segs mm (BA + 265664) (BA + 528392) IA6 ltac:(lia)) as [junk4 DST4] end.
    clear IA6. replace (BA + 528392 - (BA + 265664)) with 262728 in DST4 by lia.
    step. call_sp (ZB_ms (BA + 265664) 262728).
    all: try ia_side.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ia_stk_of_cb segs mm (BA + 265664) 262728 _ POST ltac:(zg5)) as IA6 end.
    clear POST.
    do 3 zstep. zstep. if_lit.
    do 4 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm (BA + 265664) (BA + 265680) (BA + 265664 + 262728) IA6 ltac:(lia)) as [IA7 IA8];
      destruct (ia_stk_cb segs mm (BA + 265664) (BA + 265680) IA7 ltac:(lia)) as [junk5 FR5] end.
    clear IA6 IA7. replace (Z.to_nat (BA + 265680 - (BA + 265664))) with 16%nat in FR5 by lia.
    zstep. zstep.
    do 4 zstep.
    zstep. zstep. do 6 zstep.
    release_frame FR ST (bv_unsigned sp). apply evtF_done.
    lazymatch goal with |- K (MS _ _ _ _ _ ?mm _) =>
      pose proof (stk_of_rw_cells segs mm _ _ FR1) as Q0; cbn [cells_size csize Nat.add] in Q0;
      pose proof (stk_of_rw_cells segs mm _ _ FR5) as Q5; cbn [cells_size csize Nat.add] in Q5;
      pose proof (ia_stk_of_cb segs mm _ _ _ Z1 ltac:(zg5)) as Q1 end.
    lazymatch type of Q0 with stk _ _ _ ?h => replace h with (BA + 8) in Q0 by lia end.
    lazymatch type of Q5 with stk _ _ _ ?h => replace h with (BA + 265680) in Q5 by lia end.
    lazymatch type of Q1 with stk _ _ _ ?h => replace h with (BA + 528432) in Q1 by lia end.
    replace (BA + 8 + 262144) with (BA + 262152) in IA2 by lia.
    replace (BA + 262208 + 3456) with (BA + 265664) in IA5 by lia.
    replace (BA + 265664 + 262728) with (BA + 528392) in IA8 by lia.
    eapply HK; try eassumption.
    + eapply ia_stk_merge3; [exact Q0| exact IA2| | lia| lia].
      eapply ia_stk_merge3; [exact IAg| exact IA5| | lia| lia].
      eapply ia_stk_merge3; [exact Q5| exact IA8| exact Q1| lia| lia].
    + intros j Hj. eapply bytes_at_transport; [exact (MAP j Hj) | exact MUm |].
      cbn [disjoint_from]. rewrite length_le8. lia.
Qed.
End IALLOC_W.

Module IAC := _ZN11__sanitizer18internal_allocatorEv_c.internal_allocator.

(** internal_allocator's contract, over the record: the callee's contract is a hypothesis; the image's extent is
    [IMG]. ZORD's conjuncts: PageSizeCached's GOT slot + 8 <= internal_alloc_placeholder; the placeholder + 0x81030 <=
    internal_allocator_initialized; that flag word + 4 <= PageSizeCached; the flag word is 8-aligned; AIA_SIZE is
    0x81030. Each link proves ZORD by computation. *)
Theorem internal_allocator_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN11__sanitizer18internal_allocatorEv SY)
      (_ZN11__sanitizer18internal_allocatorEv_items (AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE SY)
         (AsanS.s__ZN11__sanitizerL26internal_alloc_placeholderE SY) (AsanS.s___sanitizer_internal_memset SY)
         (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY) (AsanS.s__ZN11__sanitizer11GetPageSizeEv SY)
         (AsanS.s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv SY)))
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000) = true)
    (ZORD : ((AsanS.g__ZN11__sanitizer14PageSizeCachedE SY + 8
                <=? AsanS.s__ZN11__sanitizerL26internal_alloc_placeholderE SY)
             && (AsanS.s__ZN11__sanitizerL26internal_alloc_placeholderE SY + 0x81030
                   <=? AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE SY)
             && (AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE SY + 4
                   <=? AsanS.s__ZN11__sanitizer14PageSizeCachedE SY)
             && (AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE SY mod 8 =? 0)
             && (AsanS.AIA_SIZE SY =? 0x81030)) = true)
    (HMS : MSA.imemset_spec_F_aintal_c segs SY) :
  IAC.internal_allocator_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  apply andb_prop in ZORD as [ZO ZS]. apply Z.eqb_eq in ZS.
  unfold IAC.internal_allocator_c. rewrite EI.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ia
    lo ST CEIL LO MI FLC IA Z2 PG1 PG2 RIMG RSTK.
  unfold IAC.AIA_FLAG, IAC.AIA_BASE, IAC.AIA_SIZE, IAC.AIA_MAP1, IAC.AIA_MAP1_LEN in *. rewrite ZS in IA.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer18internal_allocatorEv SY)).
  refine (ialloc_w segs 0x10000 0x5f7000 (AsanS.s__ZN11__sanitizer18internal_allocatorEv SY)
    (AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE SY)
    (AsanS.s__ZN11__sanitizerL26internal_alloc_placeholderE SY) (AsanS.s___sanitizer_internal_memset SY)
    (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY) (AsanS.s__ZN11__sanitizer11GetPageSizeEv SY)
    (AsanS.s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv SY) (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY)
    (proj1 CODE) (proj2 CODE) (AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE_rng SY)
    (AsanS.s__ZN11__sanitizerL26internal_alloc_placeholderE_rng SY)
    (AsanS.g__ZN11__sanitizer14PageSizeCachedE_rng SY) (AsanS.s__ZN11__sanitizer14PageSizeCachedE_rng SY) ZO
    TStats.zimg_box RNG (fun A n => HMS A n RNG) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
    a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ia lo _ ST CEIL LO MI FLC IA Z2 PG1 PG2 RIMG RSTK _).
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' t3' t4' t5' t6' m' MU WM MI' ST' FLC' IA' MAP'.
  unfold IAC.ia_post. rewrite ZS.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', t3', t4', t5', t6', m'.
  split; [cbv delta [mkR]; reflexivity|]. exact (conj MU (conj WM (conj MI' (conj ST' (conj FLC' (conj IA' MAP')))))).
Qed.
End IAlloc.
