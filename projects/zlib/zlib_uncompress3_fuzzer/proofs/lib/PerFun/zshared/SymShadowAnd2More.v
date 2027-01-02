(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: direct footprint lemmas for ASan shadow accesses (acc_shad1, acc_shad8,
   acc_shad1w, acc_shad8w) and the tactic acc_hint_shadow2, which tries them before ShadowTac's solve_acc_shadow, over
   the ASan library; its access-goal match lines are ShadowTac's, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (lines 69-72:
   acc_hint_shadow), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; a Local alias for the tactic is_closed_lits,
   renamed in ShadowTac. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ABase.v (release lines 18,
   42-47, 79-84, 87, 109, 135-151, 153-170; 3 names not in the release; addresses written as Symbols names), ADepot.v
   (release lines 17-27, 29-31, 36-59, 70-78, 80-86, 90, 92-94, 96-104, 115-116, 118-125, 127-131, 133-136, 138-149,
   151-161, 163-176, 178-191, 193-200, 203-211, 213-219, 221-231, 233-288, 290-295, 297-305, 307-313, 315-316, 318-328,
   330-333, 335-336, 338-361; addresses written as Symbols names), ADepot_tabscan.v (release lines 21-28, 30-46, 49-51,
   54-55, 57-58, 60-68), AKit.v (release lines 18-24, 73-76, 81-88, 90-96, 140-143), AKitQ.v (release lines 17-27,
   29-58, 60-72, 75-88, 90-102, 105-110, 117-141, 143-146, 148-149, 151-152), AProto.v (release lines 37-45, 81-91, 98,
   114-116), AQConst.v (release lines 13-17, 19-24, 27, 29-43; addresses written as Symbols names), ARep.v (its Require,
   Import, Unset and Open Scope lines only), AFrameD.v (release lines 18-19, 21-26, 28-34, 36-44, 52-64, 66-78, 80-82),
   AHeapP.v (release lines 36-37, 39-45, 47-49, 51-52, 54-69, 71-88, 90-104, 106-115, 117-126, 128-134, 136-149,
   151-152, 184-185), ARefill_iface.v (release lines 20-29, 31-35, 37-38, 40-43, 45-48, 51-58, 61-75, 77-93; addresses
   written as Symbols names), ARepQ.v (release lines 20, 22-26, 39-43, 45-47, 50-56, 58-64, 66-69, 71-73, 75-78, 81-85,
   87-91, 96-104, 106-109, 111-117, 119-120, 122), AFreeGeo.v (release lines 28-47, 49-56, 58-67, 70-82, 84-91, 93-97,
   112-120, 122-134), ARepQP.v (release lines 18-19, 21-26, 28-38, 40-55, 57-63, 65-70, 73-81, 83-85, 92-101, 103-113,
   115-122, 124-134, 136-142, 145-150, 152-198), AFreeRep.v (release lines 18-25, 27-35, 39, 43-47, 49-54, 56-66, 68-78,
   80-81, 83-87, 89-95, 97-105, 110-112, 116-120, 122-127, 129-133, 135-145, 147-157, 159-169, 171-172, 174-183,
   185-191, 193-200, 202-242, 247-250, 256-257, 259-268, 270-287, 289-292, 294-335, 338-339, 341-362, 364-416, 426-451,
   453-477, 479-512, 514-523, 526-556, 558-563, 565-574, 576-586, 588-597, 605-619, 621-624, 628-647), AFreeStoreK.v
   (release lines 20-25, 27-35, 55-66, 78-82, 84-86, 88-90, 92-95, 97-102, 104-109, 111-118, 120-124, 132-152, 154-173,
   176-182; addresses written as Symbols names), F_aalloc_s.v (release lines 19-25, 27-50, 52-75, 77-89, 91-102,
   104-119, 121-146; 6 names not in the release; addresses written as Symbols names), F_acache.v (release lines 25-26,
   29-39), F_acache2.v (release lines 24-25, 28-38; addresses written as Symbols names), F_adepot1.v (release lines
   28-34, 40-41, 52, 54-89, 91-105, 109-115, 117-135, 137-150, 187-193, 195-217, 266-277, 279-387, 401-438, 459-461,
   463-500; addresses written as Symbols names), F_adepot.v (release lines 31-44, 46-57, 84-86, 89-135, 167, 169-347,
   350-351, 353; addresses written as Symbols names), F_aunwind.v (release lines 26-37, 39-70, 365-366, 369-380,
   382-462; 9 names not in the release; addresses written as Symbols names), F_aalloc1.v (release lines 25, 27-60,
   62-85, 87-93), F_aunwind2.v (release lines 27-28, 76-152; 9 names not in the release), F_extenddftf2.v (release lines
   29-34, 42-93; 1 name not in the release), F_memset.v (release lines 43-50, 187-200; 1 name not in the release;
   addresses written as Symbols names), F_apoison.v (release lines 30-40, 42-49, 133-164; 1 name not in the release;
   addresses written as Symbols names), F_apoison0.v (release lines 134-141, 143-159, 161-177; 1 name not in the
   release; addresses written as Symbols names); the modules Defaults_ShadowTac, Defaults_Step, Defaults_StepFast,
   Defaults_Tac, Defaults_ZBridge and Defaults_StepF hold copies of the release bodies of tactic hooks, each renamed
   with _default, and of the bodies that Lib/StepFast.v gives step_core and zstep, renamed with _set1, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (line 52),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 426-440, 620-635,
   637-661, 663-667, 768-790, 887),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StepFast.v (lines 2350-2351),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines 904-907),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines 313-328) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 211-246, 300-309, 342-366,
   406), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a
   Require Import of the file it copies from; in the 28 modules made from release files, these sentences that the
   release texts do not have: 72 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in 24 of the 28 modules); 12 Local redefinitions that
   set the tactic hooks zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 4 release sentences in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions); Proof
   using lines on 244 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the
   section variables that its list does not name, but not one that the goal depends on, nor a section Let whose
   hypotheses all stay; in those modules, besides the Requires of ZArithSel, 277 Require, Import and Export sentences
   that the release texts do not have (69 Import sentences of modules of the merged ck/ files (for example Import
   C8_1.ABase); 57 release sentences with some of their names only; 110 release sentences (whole, or with only some of
   their names) in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release
   sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 13 Requires of lib/Symbols.v; 21 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)), in place of 134 of theirs; in the 28
   modules made from release files, against the release texts, leaving out changes only of white space or of these kinds
   (Require, Import and Export sentences; numbers written as Symbols names; module paths of
   asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear
   steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 43 new or changed proofs,
   in the modules F_aalloc_s, F_aunwind, F_aunwind2, F_extenddftf2, F_memset, F_apoison and F_apoison0; 28 new or
   changed lemma statements, in the modules F_aalloc_s, F_aunwind, F_aunwind2, F_extenddftf2, F_memset, F_apoison and
   F_apoison0; 19 other new or changed sentences, in the modules ABase, AKit, F_aalloc_s, F_aunwind, F_aunwind2,
   F_extenddftf2, F_memset, F_apoison and F_apoison0; besides the cited lines, the modules with cited lines copy word
   for word these lines of the same release files (each release line counted once): 173 lines of Require and Import
   sentences; 225 lines of Section, Variable, Variables, Hypothesis and End sentences; 9 lines of Let definitions; 27
   lines of Unset sentences; 33 lines of Open Scope sentences; 236 lines of Ltac definitions, Ltac redefinitions and
   Tactic Notations; and 2 lines of Arguments sentences; outside the cited lines, the modules with cited lines hold 41
   release lines whose only change is white space (line breaks or indentation), and 110 whose only change, apart from
   white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as paths of
   asan_agrees_alloc_forced_only (106 lines of Require sentences and 4 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 45 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 26 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the tactic kind starts with kpre_free of that file, through
   the new tactic kpre, in place of its own first step; the lemmas KF_ctx, KF_t, KF_res and KF_obj start with kpre and
   name, for each written range, the hypothesis that keeps it apart (for the list's block and the global list's word,
   one for each of their two cases), with the tactics kws, kw, klst and kgl of that file. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: the cell matches of StoreFast.transport_chunks_with and Tac.transport_chunks used by a rule that moves cells at section-variable addresses past every store by their range facts, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StoreFast.v (lines 253-258, 286-288: transport_chunks_with_sc, transport_chunks_with); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines 638-642, 714: transport_chunks_orig, transport_chunks), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: transport_chunks_with_sym2 calls transport_chunks_with_body of Lib/StoreFast.v in
   place of a copy of its text; comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymShadow.v, SHA-256
   1f3511fe24c8d201ba733bda36e973150e63aa0bb7e001ea71054dc5c5cf8e19 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_1.v, SHA-256
   ddcd81843289992ffe585c87c6bdee7e7d89650e3c8419c835a79d5110984a85 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymStore2.v, SHA-256
   90b0a00b71111c0d4af227e8491913c7133d79e997c37e343ce877338c2b1298; 3 files joined in one, each a module with its old
   name; the target's name and the library's path; items without data of ck/C8_1.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SymShadowAnd2More.v, SHA-256
   c073addaa1bf2d204247d11a11cd4f3f2e2f22009b93c966b1eac253112e28be; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them SymShadowAnd2More.<module>: SymShadow,
   C8_1_general2, SymStore2. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool ZArith.ZArith NArith.NArith
  Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude LinuxProcessSem.Specs Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  WalkAndLiaTier0U MachineStepsAndNumberGoals.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general
  SymAmoAddAnd5More.

Module SymShadow.
(* module SymShadow (shared walk): direct shadow-access lemmas over the A library. *)
(* Direct footprint lemmas for ASan shadow accesses.
   A shadow access of a walk is at ASHOFF + (x >> 3) (1 byte) or at that address aligned down to 8 (8 bytes), and the
   footprint holds the shadow of [RLO, RHI) as rng RNG (shad RLO) (shad RHI - shad RLO). The lemmas below prove
   acc_in for these two forms once, so a walk needs only linear side goals (RLO <= x < RHI and the alignment of RLO
   and RHI), with no Z.div_mod_to_equations over the walk's context.
   acc_hint_shadow2 tries them first and falls back to ShadowTac's solve_acc_shadow. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import Shadow.
Import StepFAndExecF.StepF.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning
  WalkAndLiaTier0U.LiaTier0U.
Import AFreeModelAnd4More.ShadowTac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(* An 8-byte access at A aligned down to 8, inside a range whose ends are aligned to 8. *)
Import ZArithSel.
Local Ltac is_closed_lits E := AFreeModelAnd4More.ShadowTac.is_closed_lits_ShadowTac E.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Lemma rng_acc_al8 : forall RNG lo len A,
  rng RNG lo len -> lo mod 8 = 0 -> (lo + len) mod 8 = 0 -> lo <= A < lo + len ->
  acc_in RNG (Z_to_bv 64 (A - A mod 8), 8%nat).
Proof.
  intros RNG lo len A R L0 L1 HA.
  apply (rng_acc_litZ' RNG lo len (A - A mod 8) 8 8 R eq_refl eq_refl).
  clear R. Z.div_mod_to_equations. lia.
Qed.

(* The shadow byte of x. RHI aligned to 8 suffices; walks often state the alignment to 64, so either is taken. *)
Lemma acc_shad1 : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RHI mod 8 = 0 \/ RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr x 3), 1%nat).
Proof.
  intros RNG RLO RHI x R H8 Hx.
  assert (H8' : RHI mod 8 = 0) by (destruct H8 as [H8|H8]; [exact H8|]; Z.div_mod_to_equations; lia). clear H8.
  apply (rng_acc_litZ' RNG (shad RLO) (shad RHI - shad RLO) _ 1 1 R eq_refl eq_refl).
  clear R. rewrite !shad_div, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold ASHOFF.
  Z.div_mod_to_equations. lia.
Qed.

(* The 8 shadow bytes around the shadow byte of x, aligned down to 8. *)
Lemma acc_shad8 : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RLO mod 64 = 0 -> RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr x 3 - (2147450880 + Z.shiftr x 3) mod 8), 8%nat).
Proof.
  intros RNG RLO RHI x R H1 H2 Hx.
  assert (E : 2147450880 + Z.shiftr x 3 = shad x) by (unfold shad, ASHOFF; reflexivity). rewrite E.
  apply (rng_acc_al8 RNG _ _ _ R); rewrite ?shad_div; unfold ASHOFF;
    [ | replace (2147450880 + RLO / 8 + (2147450880 + RHI / 8 - (2147450880 + RLO / 8))) with (2147450880 + RHI / 8) by lia
      | ]; Z.div_mod_to_equations; lia.
Qed.

(* The same two accesses when the walk keeps the shadow address wrapped mod 2^64. *)
Lemma shad_addr_small : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RHI mod 8 = 0 \/ RHI mod 64 = 0 -> RLO <= x < RHI ->
  (2147450880 + Z.shiftr x 3) mod 18446744073709551616 = 2147450880 + Z.shiftr x 3.
Proof.
  intros RNG RLO RHI x R H8 Hx. pose proof (rng_bounds RNG _ _ R) as [R0 R1]. clear R.
  assert (H8' : RHI mod 8 = 0) by (destruct H8 as [H8|H8]; [exact H8|]; Z.div_mod_to_equations; lia). clear H8.
  assert (A : shad RLO <= 2147450880 + Z.shiftr x 3 < shad RHI).
  { clear R0 R1. rewrite !shad_div, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold ASHOFF.
    Z.div_mod_to_equations. lia. }
  change (2 ^ 64) with 18446744073709551616 in R1. apply Z.mod_small. lia.
Qed.

Lemma acc_shad1w : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RHI mod 8 = 0 \/ RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 ((2147450880 + Z.shiftr x 3) mod 18446744073709551616), 1%nat).
Proof.
  intros RNG RLO RHI x R H8 Hx. rewrite (shad_addr_small RNG RLO RHI x R H8 Hx). exact (acc_shad1 RNG RLO RHI x R H8 Hx).
Qed.

Lemma acc_shad8w : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RLO mod 64 = 0 -> RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 ((2147450880 + Z.shiftr x 3) mod 18446744073709551616
                          - ((2147450880 + Z.shiftr x 3) mod 18446744073709551616) mod 8), 8%nat).
Proof.
  intros RNG RLO RHI x R H1 H2 Hx. rewrite (shad_addr_small RNG RLO RHI x R (or_intror H2) Hx).
  exact (acc_shad8 RNG RLO RHI x R H1 H2 Hx).
Qed.

(* Side goals of the direct path: the cheap lia tier only, so that a wrong range hypothesis fails fast; a goal it
   cannot prove goes to ShadowTac's solve_acc_shadow. *)
Ltac sas_lia := zify_prune_relevant_nog; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Ltac sas_side := let B := fresh "B" in acc_facts B; sas_lia.

Ltac sas_direct H :=
  lazymatch type of H with
  | rng ?RNG (shad ?RLO) (shad ?RHI - shad ?RLO) =>
      lazymatch goal with
      | |- acc_in RNG (Z_to_bv 64 (?A - ?A mod 8), 8%nat) =>
          lazymatch A with
          | _ + Z.shiftr ?x 3 =>
              let G := fresh "G" in
              assert (G : RLO <= x < RHI) by sas_side;
              refine (acc_shad8 RNG RLO RHI x H _ _ G); sas_side
          | (_ + Z.shiftr ?x 3) mod 18446744073709551616 =>
              let G := fresh "G" in
              assert (G : RLO <= x < RHI) by sas_side;
              refine (acc_shad8w RNG RLO RHI x H _ _ G); sas_side
          end
      | |- acc_in RNG (Z_to_bv 64 (_ + Z.shiftr ?x 3), 1%nat) =>
          let G := fresh "G" in
          assert (G : RLO <= x < RHI) by sas_side;
          refine (acc_shad1 RNG RLO RHI x H _ G); sas_side
      | |- acc_in RNG (Z_to_bv 64 ((_ + Z.shiftr ?x 3) mod 18446744073709551616), 1%nat) =>
          let G := fresh "G" in
          assert (G : RLO <= x < RHI) by sas_side;
          refine (acc_shad1w RNG RLO RHI x H _ G); sas_side
      end
  end.

Ltac acc_hint_shadow2 :=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 ?E, _) =>
      first [ assumption
            | is_closed_lits E; match goal with H : rng _ 65536 _ |- _ => solve_acc_with H end
            | lazymatch E with context [Z.shiftr _ 3] =>
                first [ match goal with H : rng _ (shad _) _ |- _ => sas_direct H end
                      | match goal with H : rng _ (shad _) _ |- _ => solve_acc_shadow H end ]
              end ]
  end.
End SymShadow.

Module C8_1_general2.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C8_1 (F_extenddftf2). *)

Module F_extenddftf2.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu SFModel_generalAndF_memset_general.SFModel_general.SFModel StepFAndExecF.ExecF
    MachineStepsAndNumberGoals.ZBridge.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac sf_finish_of_F_extenddftf2 round_even_idiom :=
  apply evtF_done;
  lazymatch goal with |- ?P ?ms => try unfold P end; hnf;
  rewrite ?lo64_mk128, ?hi64_mk128 by zrange;
  repeat (lazymatch goal with |- ex _ => eexists end);
  split; [ SFModel_generalAndF_memset_general.SFModel_general.SFModel.ms_eq_with round_even_idiom | repeat match goal
    with |- _ /\ _ => split end; try
    assumption ].
End F_extenddftf2.
End C8_1_general2.

Module SymStore2.
(* module SymStore2 (shared walk): a rule for the cells at section-variable addresses, for every store, on both of the
   library's store paths.
   In a walk of one build a store moves each cell fact at a literal address past it by computation (tr_lit). In a shared
   walk such a cell is at [Y + k], Y a section variable with a range fact ZRG [65536 <= Y /\ Y + margin <= hi].  The
   kept facts of Lib/Tac.v (chunk_apart) move it too, with lia once for each pair of chunks, on hypotheses chosen from
   the whole context.  The rules below come first: after one tlia for each X, their lia sees only the few facts named
   here.
   - A store of n bytes at [a = X + d] with X not a ZRG variable: the fact [hi + 64 KiB <= X] (the stack) or
     [X + 4 KiB <= 64 KiB \/ hi <= X] (a mapping, a thread) by tlia once per X and kept; if tlia fails, a marker
     [zno X] so that it is not tried again.
     Then [a + n <= 64 KiB \/ hi <= a], and each ZRG cell by lia on its range fact and that alone.
   - A store at [X + d] with X a ZRG variable (a runtime cell in the image): each cell at another ZRG variable by
     lia on the two range facts and the order facts ([P + c <= Q]); a cell at X itself is left to the library's
     same-base rule (tr_sb).
   Cells this does not move go on to the library's rules.  [transport_chunks_with_sym2]: StoreFast's path
   (zsfast stores); [transport_chunks_sym2]: Tac.transport_chunks's (store_done, mem_after_store). *)
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
Import SymAmoAddAnd5More.SymStore.
Open Scope Z_scope.

Definition zno (x : Z) : Prop := True.

Ltac is_zrg Y := is_var Y; lazymatch goal with _ : (65536 <= Y /\ Y + _ <= _)%Z |- _ => idtac end.

(* the kept fact, by tlia once, or the marker zno X; never fails.  At the stack (X = bv_unsigned r, stores below
   the base) hi + 64 KiB <= X; elsewhere X + 4 KiB <= 65536 \/ hi <= X (a thread: iclr, below or above the
   image; a mapping: its ablk fact gives AIMG_HI <= X and no more) *)
Ltac zrg_ims X hi :=
  lazymatch goal with
  | _ : (hi + 65536 <= X)%Z |- _ => idtac
  | _ : (X + 4096 <= 65536 \/ hi <= X)%Z |- _ => idtac
  | _ : zno X |- _ => idtac
  | _ => first [ lazymatch X with bv_unsigned _ =>
                   let IMS := fresh "dIMS" in assert (IMS : (hi + 65536 <= X)%Z) by tlia end
               | lazymatch X with bv_unsigned _ => fail | _ =>
                   let IMS := fresh "dIMS" in assert (IMS : (X + 4096 <= 65536 \/ hi <= X)%Z) by tlia end
               | let N := fresh "dZNO" in assert (N : zno X) by exact I ]
  end.

(* lia on the range facts ZR, ZRX and the order facts: these into the goal, the rest cleared *)
Ltac zord_lia ZR ZRX :=
  repeat (once (match goal with H : (?P + _ <= ?Q)%Z |- _ => is_var P; is_var Q; revert H end));
  clear - ZR ZRX; intros; Stdlib.micromega.Lia.lia.

(* each cell fact at a ZRG variable Y: [frw H A2 cs2] / [fro H A2 cs2] move it, with the disjointness as the second
   goal, proved by [side Y ZR] *)
Ltac zrg_cells segs m frw fro side :=
  repeat match goal with
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      let Y := leftmost A2 in is_var Y;
      lazymatch goal with ZR : (65536 <= Y /\ Y + _ <= _)%Z |- _ =>
        frw H A2 cs2; [ | simpl_sizes_goal; side Y ZR ]
      end
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      let Y := leftmost A2 in is_var Y;
      lazymatch goal with ZR : (65536 <= Y /\ Y + _ <= _)%Z |- _ =>
        fro H A2 cs2; [ | simpl_sizes_goal; side Y ZR ]
      end
  end.

(* n: the store's size, a literal *)
Ltac zrg_move segs m a n frw fro :=
  let X := leftmost a in
  tryif is_zrg X then
    lazymatch goal with ZRX : (65536 <= X /\ X + _ <= _)%Z |- _ =>
      zrg_cells segs m frw fro ltac:(fun Y ZR => tryif constr_eq Y X then fail else zord_lia ZR ZRX)
    end
  else
    let hi := zrg_cell_hi m in
    zrg_ims X hi;
    let go IMS :=
      let IM := fresh "dIM" in
      assert (IM : (a + n <= 65536 \/ hi <= a)%Z) by (clear - IMS; Stdlib.micromega.Lia.lia);
      zrg_cells segs m frw fro ltac:(fun Y ZR => clear - ZR IM; Stdlib.micromega.Lia.lia);
      clear IM in
    try lazymatch goal with
    | IMS : (hi + 65536 <= X)%Z |- _ => go IMS
    | IMS : (X + 4096 <= 65536 \/ hi <= X)%Z |- _ => go IMS
    end.

(** StoreFast's path: its transport_chunks_with after zrg_move. *)
Ltac transport_chunks_with_sym2 segs m a bs n Hn Ha Hl :=
  try zrg_move segs m a n
        ltac:(fun H A2 cs2 => apply (rw_cells_frame_n segs m A2 cs2 a bs n Hn Ha Hl) in H)
        ltac:(fun H A2 cs2 => apply (ro_cells_frame_n segs m A2 cs2 a bs n Hn Ha Hl) in H);
  transport_chunks_with_body segs m a bs n Hn Ha Hl.

(** Tac's path: Tac.transport_chunks word for word, zrg_move before transport_chunks_sc. *)
Ltac zrg_sc segs m a bs SC X b :=
  try (let n := len_term bs in
       zrg_move segs m a n
        ltac:(fun H A2 cs2 => apply (rw_cells_frame_h segs m a bs X b A2 cs2 SC) in H)
        ltac:(fun H A2 cs2 => apply (ro_cells_frame_h segs m a bs X b A2 cs2 SC) in H)).

Ltac transport_chunks_sym2 segs m a bs :=
  lazymatch goal with
  | SC : store_ctx a _ ?X ?b |- _ => zrg_sc segs m a bs SC X b; transport_chunks_sc segs m a bs SC X b
  | _ => store_ctx_pose true a bs ltac:(fun SC X b => zrg_sc segs m a bs SC X b; transport_chunks_sc segs m a bs SC X b)
                                ltac:(transport_chunks_orig segs m a bs)
  end.
End SymStore2.
