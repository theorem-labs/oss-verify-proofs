(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_kit.v, SHA-256
   c5c04cd46dbbe7a936f1d417f1305f4919b92930823590fc2a63b758931bb8a3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_B2.v, SHA-256
   8f8f5df4cf150220e02c08ace301ba6cf9d859c6abed76a84e4df969eefd7a33 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_B3.v, SHA-256
   db0dc62726d4994f3b950f2717833f40a1298b3f9e7f7377e9ccbec6ce451ab6 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_C.v, SHA-256
   8ec07a11b0fd2cda44d0b7fed6c18db59cc31ce8f9ba4a241ed7456c88808b7e; items without data of
   asan_agrees_alloc_forced_only/AsanW/AD_kit.v, asan_agrees_alloc_forced_only/AsanW/AD_main_B2.v,
   asan_agrees_alloc_forced_only/AsanW/AD_main_B3.v, asan_agrees_alloc_forced_only/AsanW/AD_main_C.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_B2_facts.v, SHA-256
   53414c13072daf2adf0dc6cd6506db7fd8d8c5ce31f54a2c89cfdbf1ca4e2ded; with the module paths of this target. *)
(* 4 modules: statements about the program's image that state no address, word or byte of it, from AsanW.AD_kit
   (AD_kit); AsanW.AD_main_B2 (AD_main_B2); AsanW.AD_main_B3 (AD_main_B3); AsanW.AD_main_CAndAD_main_D.AD_main_C
   (AD_main_C). *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem Riscv.Instr Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals ITree LiaTuning ZifyLit Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw Stdio_pureAndMM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  AsanEmbed AsanProgDepsAnd2More RSimAnd8More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase
  MonadFAndAProto CProtoAnd2More AsanStatementsAndWalkKit_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.

Module AD_kit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem SFW1_lemmasAnd2More.DrvAgree AsanEmbed Shadow AsanW.AImg AsanW.ABase AsanW.ABase
    KitCore_general.ABase
  STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Transport.
Variable P : Z -> Prop.
Variables (m m' : amem).
Hypothesis AG : magree asegs P m m'.
Lemma shadow_bytes_magree : forall s1 s2 f, (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m s1 s2 f -> shadow_bytes m'
  s1 s2 f.
  Proof.
    intros s1 s2 f HP SB. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
    intros s Hs. destruct (AG s ltac:(lia) ltac:(apply HP; lia)) as [E _]. exact E.
  Qed.
Lemma unpoisoned_magree : forall lo hi, (forall a, shad lo <= a <= shad (hi - 1) -> P a) -> 0 <= lo -> hi <= KEND ->
    unpoisoned m lo hi -> unpoisoned m' lo hi.
  Proof.
    intros lo hi HP H0 H1 U. eapply unpoisoned_agree; [exact U|].
    intros s Hs. destruct (AG s ltac:(rewrite !shad_div in Hs; unfold ASHOFF, KEND in *; Z.div_mod_to_equations; lia) ltac:(apply HP; lia)) as [E _]. exact E.
  Qed.
End Transport.
End AD_kit.

Module AD_main_B2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu AsanW.AImg
  AsanW.ABase AsanW.ABase Stdio_pureAndMM_syscalls.Stdio_pure Cells MachineStepsAndNumberGoals.Step
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma rw_cells_CB_join : forall m A n1 n2 (b1 b2 : list byte),
  rw_cells asegs m A [CB n1 b1] -> rw_cells asegs m (A + Z.of_nat n1) [CB n2 b2] ->
  rw_cells asegs m A [CB (n1 + n2)%nat (b1 ++ b2)].
Proof.
  intros m A n1 n2 b1 b2 H1 H2.
  assert (H : rw_cells asegs m A ([CB n1 b1] ++ [CB n2 b2])).
  { apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact H1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact H2. }
  destruct H as [[Hwf HB] HW]. cbn in Hwf. destruct Hwf as (L1 & L2 & _).
  split; [split|].
  - cbn. rewrite length_app. split; [lia| exact I].
  - cbn [cells_bytes cbytes app] in HB |- *. rewrite !app_nil_r in HB |- *. exact HB.
  - replace (Z.of_nat (cells_size [CB (n1 + n2)%nat (b1 ++ b2)])) with (Z.of_nat (cells_size ([CB n1 b1] ++ [CB n2 b2]))) by (cbn; lia). exact HW.
Qed.
End AD_main_B2.

Module AD_main_B3.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu ITree
    StdioAnd5More.Monad
  AsanProgDepsAnd2More.AsanProgDeps AsanW.AImg AsanW.ABase AsanW.ABase AsanStatementsAndWalkKit_facts.AUri_kit
    MonadFAndAProto.MonadF.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Lemma implMA_bind_assoc : forall {X Y W} RNG (ma : @StdioAnd5More.Monad.M APS X) (g : X -> @StdioAnd5More.Monad.M APS Y)
  (f : Y -> @StdioAnd5More.Monad.M APS W) s Q ms,
  implMA RNG (StdioAnd5More.Monad.mbind ma (fun a => StdioAnd5More.Monad.mbind (g a) f)) s Q ms -> implMA RNG
    (StdioAnd5More.Monad.mbind (StdioAnd5More.Monad.mbind ma g) f) s Q ms.
Proof.
  intros X Y W RNG ma g f s Q ms H. unfold implMA, StdioAnd5More.Monad.mbind, ebind in *.
  apply implF_bind_assoc. eapply implF_bind_cong; [| exact H].
  intros [|[a s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
Qed.
End AD_main_B3.

Module AD_main_C.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StdioAnd5More.Monad
  AsanProgDepsAnd2More.AsanProgDeps RSimAnd8More.CMonad StepFAndExecF.ExecF AsanW.AImg AsanW.ABase AsanW.ABase
    AsanStatementsAndWalkKit_facts.AUri_kit CProtoAnd2More.CProto
  CProtoAnd2More.CProtoX.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Lemma implMAC_lift_bindA : forall {X Y} RNG (m : @StdioAnd5More.Monad.M APS X) (f : X -> MC APS Y) s (Q1 : X -> APS ->
  footprint ->
  machine_state -> Prop) Q ms,
  implMA RNG m s Q1 ms -> (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMAC RNG' (f a) s' Q ms') -> implMAC RNG (cmbind (clift m) f) s Q ms.
Proof. intros X Y RNG m f s Q1 Q ms H K. eapply implMAC_lift_bind; [exact H| exact K]. Qed.
End AD_main_C.
