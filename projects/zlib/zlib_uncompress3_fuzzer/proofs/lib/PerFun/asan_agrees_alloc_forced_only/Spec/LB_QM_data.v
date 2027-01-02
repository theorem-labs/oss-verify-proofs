(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_QM.v, SHA-256
   41cd938079d5d1ae70eb74cfd84931b6049422b13fba1f15a05ff8eccc711ad0; the items that hold data of
   asan_agrees_alloc_forced_only/Spec/LB_QM.v; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_QM_data.v, SHA-256
   fdffd80ff40592bc830631952ae7ae431b65b2f20006d161afe70cf7a024099c; with the module paths of this target. *)
(* 1 module: data of the program that stood in LB_WNtfAnd7More.LB_QM (LB_QM). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More
  LB_Inv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.

Module LB_QM.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc MI_Inv_general.MI_Inv MallocAnd3More.LB_Tables LB_Inv.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Record SG (st : mstate) (BL : list blk) : Prop := mkSG {
  sg_cls : forall k, In k BL -> exists m i, s_slots st !! bslot k = Some (m, i)
      /\ (m_sizeclass (MR st m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (MR st m) \/ size_to_class (bsize k) = m_sizeclass (MR st m) - 1))
      /\ (m_sizeclass (MR st m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (MR st m) * 4096 = round_up_pg (bsize k + IB + UNIT));
  sg_mis : forall c, MIS st BL c <= 13;
  sg_map : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) < 48 -> m_maplen (MR st m) <> 0 ->
      m_maplen (MR st m) * 4096 <= cnt_of (MR st m) * S_ (m_sizeclass (MR st m)) + 4111;
  sg_std : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> stdg st m = true ->
      (m_maplen (MR st m) = 0 <-> std_nested (m_sizeclass (MR st m)) = true)
      /\ (m_maplen (MR st m) = 0 -> exists p i, s_slots st !! b = Some (p, i) /\ m_sizeclass (MR st p) = bighost (m_sizeclass (MR st m)))
      /\ (m_maplen (MR st m) <> 0 -> m_maplen (MR st m) * 4096 = std_len (m_sizeclass (MR st m)));
  sg_small : forall c, 0 <= c < 48 -> nsc st c < 160;
  sg_63 : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) = 63 ->
      In (slot_start' (MR st m) 0) (map bslot BL);
  sg_host : forall b m ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_maplen (MR st m) = 0 ->
      s_slots st !! b = Some (p, i) -> m_sizeclass (MR st p) <= 23
}.
End LB_QM.
