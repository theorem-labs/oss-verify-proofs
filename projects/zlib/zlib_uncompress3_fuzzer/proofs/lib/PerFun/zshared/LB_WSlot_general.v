(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_m2s_b.v, SHA-256
   40367126de962c48a55dd00fd3a3b97c2e8558fd8b962d77995d4d7a021ac859 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Fuzz_bridge.v, SHA-256
   792d0d00a636b6ccc384d6866bf2b1131f25f120c2f8c004701c4ce7def4487d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WSlot.v, SHA-256
   8268759866db25e50dec290d3688160ed97fef9d5e65b5028a6adcda38a34629 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfATables.v, SHA-256
   ad968d9a02fa25c89a75b7001459bc197b060e8127e4b8bd9c1427614831a963 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_base.v, SHA-256
   d4c3aae4a1df74101fc5e8f3b12af3fc23286a6302e71e5c113471de76468f88 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_fill.v, SHA-256
   6606c8a60433f4ad612612e1edc63c4179c9a4bf43e4837405ca0279b79fb076 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_exit.v, SHA-256
   ddc63b54ef906e03e74403dfb4270f50f0840f890ed81388d63499512c2d111d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBTables.v, SHA-256
   ba2018f1809c28f3c1fae8d483599a5e5a9e56578b1f1495a3a13803ec2f00ac; items without data of
   asan_agrees_alloc_forced_only/AsanW/F_m2s_b.v, asan_agrees_alloc_forced_only/OrigPlain/Fuzz_bridge.v,
   asan_agrees_alloc_forced_only/Spec/LB_WSlot.v, asan_agrees_alloc_forced_only/U2A/InfATables.v,
   asan_agrees_alloc_forced_only/U2A/ItA_base.v, asan_agrees_alloc_forced_only/U2A/ItA_fill.v,
   asan_ubsan_agrees_alloc_forced_only/U2B/IfB_exit.v, asan_ubsan_agrees_alloc_forced_only/U2B/InfBTables.v; names of
   files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: repeated tactics left out; items that other files hold now left out; loads and
   names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/LB_WSlot_general.v, SHA-256
   deed3ad019ac0835da03d3b9ec6c23956718777d770e0073117734258c6790a1; with the module paths of this target. *)
(* 6 modules: definitions, lemmas and tactics that hold no data of the program, from AsanW.F_m2s_b (F_m2s_b);
   OrigPlain.Fuzz_bridge (Fuzz_bridge); LB_WSlotAnd7More.LB_WSlot (LB_WSlot);
   asan_agrees_alloc_forced_only.U2A.It_baseAndIt_ldefs.ItA_base (ItA_base); ItA_fill (ItA_fill); IfB_exit (IfB_exit).
   *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Vectors.FinFun.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Specs.
From Ltac2 Require Ltac2.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit
  MachineStepsAndNumberGoals MemAnd3More Cells RegsEquivAnd2More RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  MallocAnd3More LB_Inv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.

Module F_m2s_b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => MachineStepsAndNumberGoals.Step.is_Zlit a;
    MachineStepsAndNumberGoals.Step.is_Zlit b; let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <?
    b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => MachineStepsAndNumberGoals.Step.is_Zlit a;
    MachineStepsAndNumberGoals.Step.is_Zlit b; let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =?
    b)%Z) with v
  | |- context [Z.add ?a ?b] => MachineStepsAndNumberGoals.Step.is_Zlit a; MachineStepsAndNumberGoals.Step.is_Zlit b;
    let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => MachineStepsAndNumberGoals.Step.is_Zlit a; MachineStepsAndNumberGoals.Step.is_Zlit b;
    let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  end.
End F_m2s_b.

Module Fuzz_bridge.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem RegsEquivAnd2More.Frame Prelim RunConst Plain.RunDraw.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Lemma outside_Forall : forall (P : Z * Z -> Prop) (W : list (Z * Z)) x,
  Forall P W -> (forall iv, P iv -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros P W x HF HP. induction HF as [|[a b] W Hiv _ IH]; cbn; [exact I|]. split; [exact (HP _ Hiv)| exact IH].
Qed.
Lemma nodup_app_disj : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; cbn; intros l2 x ND H1 H2; [exact H1|]. inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
Qed.
Section CALL.
Context {rc : runConstT}.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (D : Z) (payload : list Z).
Local Notation n := (zlength payload).
Lemma n_nonneg : 0 <= n. Proof using D ra rc sp. unfold zlength.
  lia. Qed.
End CALL.
End Fuzz_bridge.

Module LB_WSlot.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs MallocAnd3More.Malloc
    MI_Inv_general.MI_Inv
  LB_Inv.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Record qsame (st st1 : mstate) : Prop := mkQS {
  qs_groups : s_groups st1 = s_groups st;
  qs_slots : s_slots st1 = s_slots st;
  qs_metas : s_metas st1 = s_metas st;
  qs_regions : s_regions st1 = s_regions st;
  qs_amc : c_avail_meta_count (s_ctx st1) = c_avail_meta_count (s_ctx st);
  qs_amas : c_avail_meta_areas (s_ctx st1) = c_avail_meta_areas (s_ctx st);
  qs_shift : c_meta_alloc_shift (s_ctx st1) = c_meta_alloc_shift (s_ctx st) }.
Lemma qsame_trans a b c : qsame a b -> qsame b c -> qsame a c.
Proof. intros [A1 A2 A3 A4 A5 A6 A7] [B1 B2 B3 B4 B5 B6 B7]; constructor; congruence. Qed.
Definition BLF (st0 st1 : mstate) (BL : list blk) : Prop :=
  forall k, In k BL -> slotcls st1 (bslot k) = slotcls st0 (bslot k).
Lemma BLF_trans a b c BL : BLF a b BL -> BLF b c BL -> BLF a c BL.
Proof. intros H1 H2 k Hk. rewrite (H2 k Hk). exact (H1 k Hk). Qed.
Lemma BLF_qsame st st1 BL : qsame st st1 -> BLF st st1 BL.
Proof. intros [_ ES EM _ _ _ _] k _. unfold slotcls, cls, MR, get_meta_rec. rewrite ES, EM. reflexivity. Qed.
End LB_WSlot.

Module ItA_base.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Lemma shl2_4x : forall v, Z.shiftl v 2 = 4 * v.
Proof. intros v. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia. Qed.
Lemma zbv_congr : forall x y, (x - y) mod 18446744073709551616 = 0 -> Z_to_bv 64 x = Z_to_bv 64 y.
Proof.
  intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  apply Z.mod_divide in H; [|lia]. destruct H as [q Hq].
  replace x with (y + q * 18446744073709551616) by lia. apply Z.mod_add. lia.
Qed.
Lemma zbv_sub_mod_l : forall a b, Z_to_bv 64 (a mod 18446744073709551616 - b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply zbv_congr. rewrite (Z.mod_eq a 18446744073709551616) by lia.
  replace (a - 18446744073709551616 * (a / 18446744073709551616) - b - (a - b)) with ((- (a / 18446744073709551616)) * 18446744073709551616) by lia.
  apply Z.mod_mul. lia.
Qed.
End ItA_base.

Module ItA_fill.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells MemAnd3More.Mem.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac cell_of_bytes_of_ItA_fill bs :=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 ?v => constr:(C1 (Z_to_bv 8 (bv_unsigned v)))
  end.
End ItA_fill.

Module IfB_exit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac flag_dec :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)] =>
      first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ];
      change (Z.b2z true) with 1; change (Z.b2z false) with 0
  end.
End IfB_exit.
