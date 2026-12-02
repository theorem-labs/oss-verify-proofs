(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Import ListNotations.
Local Open Scope Z_scope.



Definition GZA_RT_MEMSET (rt_cellsS : (word -> option byte) -> Prop) : Prop :=
  forall m : word -> option byte, rt_cellsS m ->
    rt_got m /\ rt_shbase m /\ rt_layout m
    /\ ro_cells asegs m AddrAUS.a___asan_memset_1 [C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan21replace_intrin_cachedE)]
    /\ ro_cells asegs m AddrAUS.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)]
    /\ ro_cells asegs m AddrAUS.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrAUS.f_memset)].

 
Lemma cell_ro_cells_C1A : forall (segs : list Segment) (m : word -> option byte) (a v : Z),
  MemRel.cell segs m a 1 v -> 0 <= a -> a + 1 <= 2 ^ 64 -> ro_cells segs m a [C1 (Z_to_bv 8 v)].
Proof.
  intros segs m a v H Ha Hb. apply CellBridge.cell_ov in H. change (Z_to_bv 64 a) with (wa a) in H.
  unfold ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r.
  apply CellBridge.ov_bytes_at; [exact Ha| cbn; lia| ].
  cbn [length]. exact H.
Qed.

 
Lemma gzc_rt_memset_lawA : GZA_RT_MEMSET RtCellsA.rt_cellsA.
Proof.
  intros m H.
  unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, ShadowA.shbase_ok in H.
  destruct H as ((_ & HV) & _ & _ & (G1 & G2 & _ & G4) & (L1 & L2)).
  split; [exact L1|]. split; [exact HV|]. split; [exact L2|].
  split; [|split].
  - exact (CellBridge.cell_ro_cells_C8 _ _ _ _ G1 ltac:(lia) ltac:(lia)).
  - exact (cell_ro_cells_C1A _ _ _ _ G2 ltac:(lia) ltac:(lia)).
  - exact (CellBridge.cell_ro_cells_C8 _ _ _ _ G4 ltac:(lia) ltac:(lia)).
Qed.
