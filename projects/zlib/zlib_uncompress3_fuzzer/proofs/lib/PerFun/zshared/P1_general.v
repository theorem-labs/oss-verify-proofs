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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P1.v, SHA-256
   f380e924cf3a7db2ba90a383bc5a6fd8513e677b1f90a8e6483fefc917c699c9; items without data of zshared/P1.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P1_general.v,
   SHA-256 368d36a25aa74c2f916457b95ee82cc682e5711ca661a5a5d559ada55f481c8b; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from P1 (Irt, Irt_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require _ZN11__sanitizer15internal_strchrEPKci_c
  __sanitizer_internal_memset_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr LiaTuning
  StoreFast ZifyLit.

Module Irt.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Lemma find_byte_Some : forall c l i, _ZN11__sanitizer15internal_strchrEPKci_c.istrchr.find_byte c l = Some i ->
  (i < length l)%nat /\ (exists b, nth_error l i = Some b /\ bv_unsigned b = c) /\
  forall j b, (j < i)%nat -> nth_error l j = Some b -> bv_unsigned b <> c.
Proof.
  intros c l. induction l as [|b l IH]; intros i H; cbn in H; [discriminate|].
  destruct (Z.eqb_spec (bv_unsigned b) c).
  - injection H as <-. cbn. split; [lia|]. split; [eauto|]. intros; lia.
  - destruct (_ZN11__sanitizer15internal_strchrEPKci_c.istrchr.find_byte c l) as [i0|] eqn:E; cbn in H; [|discriminate].
    injection H as <-.
    destruct (IH i0 eq_refl) as (L & (b0 & Hn & Hc) & NO). cbn. split; [lia|]. split; [eauto|].
    intros [|j] b' Hj Hn'; cbn in Hn'. { injection Hn' as <-. exact n. } eapply NO; [|exact Hn']. lia.
Qed.
Local Open Scope Z_scope.
Lemma find_byte_None : forall c l, _ZN11__sanitizer15internal_strchrEPKci_c.istrchr.find_byte c l = None -> forall j b,
  nth_error l j = Some b -> bv_unsigned b <> c.
Proof.
  intros c l. induction l as [|b l IH]; intros H j b' Hn; [destruct j; discriminate|].
  cbn in H. destruct (Z.eqb_spec (bv_unsigned b) c); [discriminate|].
  destruct (_ZN11__sanitizer15internal_strchrEPKci_c.istrchr.find_byte c l) eqn:E; [discriminate|].
  destruct j as [|j]; cbn in Hn. { injection Hn as <-. exact n. } eapply IH; eauto.
Qed.
Local Open Scope Z_scope.
Section Strchr.
Local Open Scope Z_scope.
Variables (str : list byte) (rest : list byte).
Local Open Scope Z_scope.
Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) str.
Local Abbreviation len := (Z.of_nat (length str)).
Local Abbreviation full := (str ++ (Z_to_bv 8 0) :: rest).
Local Open Scope Z_scope.
Lemma full_nth : forall i, (0 <= i <= len)%Z -> exists b, nth_error full (Z.to_nat i) = Some b /\
     (i < len -> nth_error str (Z.to_nat i) = Some b /\ bv_unsigned b <> 0)%Z /\ (i = len -> b = Z_to_bv 8 0).
  Proof.
    intros i Hi. destruct (Z.eq_dec i len) as [->|].
    - exists (Z_to_bv 8 0). rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by lia. cbn. split; [reflexivity|]. split; [lia| auto].
    - destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
      exists b. rewrite nth_error_app1 by lia. split; [exact E|]. split; [|lia]. intros _. split; [reflexivity|].
      rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto.
  Qed.
End Strchr.
End Irt.

Module Irt_2.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun StepFAndExecF.StepF Arr asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Lemma list_all_repeat : forall {X} (l : list X) (x : X) k,
  length l = k -> (forall j, (j < k)%nat -> nth_error l j = Some x) -> l = repeat x k.
Proof.
  intros X l x k Hl H. apply nth_error_ext. intros j.
  destruct (Nat.lt_ge_cases j k).
  - rewrite H, nth_error_repeat by lia. reflexivity.
  - rewrite (proj2 (nth_error_None l j)) by lia. rewrite (proj2 (nth_error_None _ j)) by (rewrite repeat_length; lia). reflexivity.
Qed.
Local Open Scope Z_scope.
Lemma lor_land15_ne : forall n x, (0 <= n)%Z -> (0 <= x)%Z -> Z.land n 15 <> 0%Z -> Z.land (Z.lor n x) 15 <> 0%Z.
Proof.
  intros n x Hn Hx H. rewrite Z.land_lor_distr_l. intros E. apply Z.lor_eq_0_iff in E. lia.
Qed.
Local Open Scope Z_scope.
Ltac with_arr tac :=
    lazymatch goal with
    | ARR : u8arr ?segs ?m ?A ?bs, FIL : filled ?cb ?bs _, LEN : length ?bs = _ |- _ => tac segs ARR FIL LEN A cb
    end.
Ltac fin_with cover :=
    zstep;
    with_arr ltac:(fun segs ARR FIL LEN A cb =>
      let E := fresh "E" in
      pose proof (filled_all _ _ _ FIL ltac:(cover)) as E;
      rewrite LEN in E; rewrite E in ARR;
      apply rw_cells_of_u8arr in ARR; rewrite repeat_length in ARR);
    unfold __sanitizer_internal_memset_c.imemset_spec_F_aintal.imemset_post; finish; subst; assumption.
End Irt_2.
