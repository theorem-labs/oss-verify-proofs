(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AFake_iface.v, SHA-256
   6ee97eed29ae220b966698c34f9ecb7661fb0b5e14dd7f5f1f14b5c1472e008a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v, SHA-256
   2df803c0e8e47a247e909d3a72187b514a0dd1d981f13a27b958915761d543ee and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ALayout.v, SHA-256
   41400fdf0074df2e93b15a7cdadefe62b4a3e25cea7a7d6737387b3c8febc06e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/FsKit.v, SHA-256
   ec594f34bf02e48b4b3b35ee9c0b129d3360463366672ad0a49932b9ae800e94; 2 files joined in one, each a module with its old
   name; the items that hold data of asan_agrees_alloc_forced_only/AsanW/AFake_iface.v; items of the older library that
   the new framework lacks, in a file of their own; lemmas name the section variables that they use; names the joined
   files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/FakeCellsAndAFake_iface_data.v,
   SHA-256 103c177f3973b74dbb93ef010b68c3d5e624938bc280f95f3c377db5d80aecdf; with the module paths and addresses of this
   target. *)
(* 2 modules, each named after the file that it was; other files name them FakeCellsAndAFake_iface_data.<module>:
   AFake_iface_data, FakeCells. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool ZArith.ZArith NArith.NArith
  Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells
  MachineStepsAndNumberGoals Tac InitMem LiaTuning ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  AsanRuntimeState ABase ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.

Module AFake_iface_data.
(* 1 module: data of the program that stood in AsanW.AFake_iface (AFake_iface). *)

Module AFake_iface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude Cells MachineStepsAndNumberGoals.Step
  AsanW.AImg BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase C7_Iface.ABase
    BothRuntimeState_general.ALayout C7_Iface.FsKit.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition afake_cells (L : alayout) (m : amem) : Prop :=
     rw_cells asegs m 0xd1f78 [C8 (Z_to_bv 64 0xc70bc)]
  /\ rw_cells asegs m 0x65bb30 [C8 (Z_to_bv 64 0x65bb58); C8 (Z_to_bv 64 (al_fake L))]
  /\ rw_cells asegs m 0x65bb40 [C8 (Z_to_bv 64 (al_dtls L))]
  /\ rw_cells asegs m 0x65bb60 [C8 (Z_to_bv 64 0x65c338)]
  /\ rw_cells asegs m (al_dtls L + 24) [C8 (Z_to_bv 64 0x65bb38)]
  /\ rw_cells asegs m 0x16a531 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0x168418 [C4 (Z_to_bv 64 0)]
  /\ dc_at m (al_t L + 48) 16.
End AFake_iface.
End AFake_iface_data.

Module FakeCells.
(* Defined, writable bytes (dc_at) and two addresses of the image: only the proofs about live fake frames use them. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import KitCore_general.ABase C7_Iface.ABase AsanRuntimeState.ALayout C7_Iface.FsKit.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ACFLAGS : Z := 0x16a4a8.
Definition GOT_CFLAGS : Z := 0xd0180.
Lemma dc_split : forall m A a b, dc_at m A (a + b) -> 0 <= a -> 0 <= b ->
  dc_at m A a /\ dc_at m (A + a) b.
Proof.
  intros m A a b [bs H] Ha Hb.
  pose proof (rw_cells_split_CB asegs m A [] (Z.to_nat (a + b)) bs [] [Z.to_nat a; Z.to_nat b] H ltac:(cbn; lia)) as H2.
  cbn [app mk_CB_cells] in H2. apply (proj1 (rw_cells_app asegs m A [_] [_])) in H2. destruct H2 as [H1 H2].
  cbn [cells_size csize Nat.add] in H2. rewrite Nat.add_0_r, Z2Nat.id in H2 by lia.
  split; [eexists; exact H1 | eexists; exact H2].
Qed.
Lemma dc_take : forall m A n k, dc_at m A n -> 0 <= k <= n -> dc_at m A k /\ dc_at m (A + k) (n - k).
Proof. intros m A n k H Hk. apply dc_split; [replace (k + (n - k)) with n by lia; exact H| lia| lia]. Qed.
Lemma dc_sub : forall m A n B k, dc_at m A n -> A <= B -> 0 <= k -> B + k <= A + n -> dc_at m B k.
Proof.
  intros m A n B k H H1 H2 H3.
  destruct (dc_take m A n (B - A) H ltac:(lia)) as [_ D]. replace (A + (B - A)) with B in D by lia.
  destruct (dc_take m B (n - (B - A)) k D ltac:(lia)) as [D' _]. exact D'.
Qed.
Lemma c8_of_dc : forall m A, dc_at m A 8 -> exists w : word, rw_cells asegs m A [C8 w].
Proof. intros m A [bs H]. destruct (c8_of_CB m A bs H) as [w [H' _]]. exists w. exact H'. Qed.
Lemma c8c8_of_dc : forall m A, dc_at m A 16 -> exists w1 w2 : word, rw_cells asegs m A [C8 w1; C8 w2].
Proof. intros m A [bs H]. exact (c8c8_of_CB m A bs H). Qed.
Lemma c1_of_dc : forall m A, dc_at m A 1 -> exists b : byte, rw_cells asegs m A [C1 b].
Proof.
  intros m A [bs H]. pose proof H as H0. destruct H0 as [[[L _] _] _]. cbn in L.
  destruct bs as [|b [|]]; cbn in L; try lia. exists b.
  eapply rw_cells_recast; [exact H | cbn; tauto | reflexivity | reflexivity].
Qed.
Lemma dc_of_cells : forall m A cs, rw_cells asegs m A cs -> dc_at m A (Z.of_nat (cells_size cs)).
Proof.
  intros m A cs H. exists (cells_bytes cs). rewrite Nat2Z.id.
  pose proof H as H0. destruct H0 as [[WF _] _].
  eapply rw_cells_recast; [exact H | cbn; split; [symmetry; symmetry; apply cells_bytes_length; exact WF| exact I]
    | cbn; rewrite app_nil_r; reflexivity | cbn; lia].
Qed.
Lemma rw_C1_high : forall m a (b : byte), rw_cells asegs m a [C1 b] -> 0x67e000 <= a -> m (wa a) = Some b.
Proof.
  intros m a b [[WF [B0 [B1 BR]]] _] Ha. specialize (BR 0%nat ltac:(cbn; lia)). cbn in BR, B1.
  rewrite Z.add_0_r in BR. rewrite <- mrd_high by lia. exact BR.
Qed.
Section CANSEC1.
Context {rc : runConstT}.
Lemma alayout_t_lin : forall L, alayout_ok L -> 4096 <= al_t L /\ al_t L + 4096 <= ATOP.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros L H. pose proof (ao_t L H) as T. unfold aobj in *. tauto. Qed.
End CANSEC1.
End FakeCells.
