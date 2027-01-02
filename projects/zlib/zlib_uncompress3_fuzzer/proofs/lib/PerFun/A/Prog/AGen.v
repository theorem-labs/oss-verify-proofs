(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the one definitions of AMallocIface and ADepotIface and the type uchain, copied with the image's parts as parameters, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 135-151: amem, uchain); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMalloc_iface.v (lines 202-237: AMallocIface); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot_iface.v (lines 65-69: ADepotIface), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   comments that gave a merged file's path give its new place; lines that got too long are broken; 2 comments are
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/AGen.v, SHA-256
   cde494c885194ca26ffcb3178d6123f67ba2ad004c611cc4659966831081bdb9; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/AGen.v, SHA-256
   25730ea065763ccc01dc62ad34be659d88b7ec34f42b30b2b92e6f6c7e32cc49; with the module paths of this target. *)
(** * The ASan contracts' image-dependent types that name no symbol record

    [G_AMallocIface] and [G_ADepotIface] take the image's parts as parameters; [T_uchain] is over the
    image's segments [segs] only.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Cells.
Import MemAnd3More.Exec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More.
Import RegsEquivAnd2More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  SysStepAndMonadX.
Import SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
Import ListNotations.
Import Exc.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

(** The one definition of [AMallocIface] and the one of [ADepotIface]: the image's segments and the sentences about the
    image that they need are parameters.  Module AMalloc_iface and module ADepot_iface of
    asan_agrees_alloc_forced_only/AsanW/ and asan_ubsan_agrees_alloc_forced_only/BothW/ apply each to their own image's
    sentences. *)



Module G_AMallocIface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Local Notation amem := (word -> option byte).
Local Notation HB p A n := (mkABlock (ABHeap p) A n).
Section G.
Local Open Scope Z_scope.
Context (segs : list Segment) (AIMG_HI : Z) (aclient_range : list (Z * Z) -> list ablock -> Z -> Z -> Z -> Prop)
  (AREQMAX : Z) (ablock_range : Z -> Z -> Prop) (ablock_shadow : amem -> Z -> Z -> Prop)
  (hb_ids : list ablock -> list aptr) (al_top al_bot al_space_beg al_fake : alayout -> Z)
  (AUMAX ARELRO_LO ARELRO_HI : Z) (artcells : amem -> Prop)
  (amalloc_stmt afree_stmt afree_null_stmt :
     list (Z * Z) -> (alayout -> footprint -> astate -> list ablock -> amem -> Prop) -> Prop).
Context {rc : runConstT}.
Record AMallocIfaceG := mkAMallocIfaceG {
  aci : list (Z * Z);
  AHEAP : alayout -> footprint -> astate -> list ablock -> amem -> Prop;
  AI_aci_img : forall iv, In iv aci -> snd iv <= AIMG_HI;
  AI_aci_lo : forall iv, In iv aci -> 0 <= fst iv;
  AI_rng_mono : forall L RNG RNG' st LB m, fp_le RNG RNG' -> AHEAP L RNG st LB m -> AHEAP L RNG' st LB m;
  AI_perm : forall L RNG st LB LB' m, Permutation.Permutation LB LB' -> AHEAP L RNG st LB m -> AHEAP L RNG st LB' m;
  AI_frame : forall L RNG st LB m m' (W : list ivl),
      AHEAP L RNG st LB m -> munch W m m' -> wmono segs m m' ->
      Forall (fun iv => aclient_range aci LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) W ->
      AHEAP L RNG st LB m';
  AI_block : forall L RNG st LB m p A n,
      AHEAP L RNG st LB m -> In (HB p A n) LB ->
      1 <= n <= AREQMAX /\
      ablock_range A n /\ rng RNG A n /\ rng RNG (shad A) (shlen (n + 7)) /\ ablock_shadow m A n
      /\ wr_at segs m A n
      /\ (exists ch, (a_live st) !! p = Some ch /\ chunk_size ch = n /\ (is_primary n = false -> A = chunk_user_beg ch))
      /\ exists RLO RHI, RLO mod 4096 = 0 /\ RHI mod 4096 = 0 /\ RLO + 64 <= A /\ A + n + 64 <= RHI
           /\ rng RNG (shad RLO) (shlen (RHI - RLO)) /\ wr_at segs m (shad RLO) (shlen (RHI - RLO));
  AI_block_bounds : forall L RNG st LB m b,
      AHEAP L RNG st LB m -> In b LB -> AIMG_HI <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP;
  AI_blocks_disjoint : forall L RNG st LB m b1 b2,
      AHEAP L RNG st LB m -> In b1 LB -> In b2 LB -> b1 <> b2 ->
      ab_addr b1 + ab_size b1 <= ab_addr b2 \/ ab_addr b2 + ab_size b2 <= ab_addr b1;
  AI_blocks_nodup : forall L RNG st LB m, AHEAP L RNG st LB m -> List.NoDup LB;
  AI_hb_ids : forall L RNG st LB m, AHEAP L RNG st LB m -> List.NoDup (hb_ids LB);
  AI_layout : forall L RNG st LB m, AHEAP L RNG st LB m ->
      al_bot L + 0x800000 = al_top L /\ al_top L mod 4096 = 0 /\ al_top L <= 2^47 /\ (ATOP - 160 <= al_bot L <= ATOP + 3936)
      /\ a_space_beg st = al_space_beg L /\ (length (al_U L) <= Z.to_nat AUMAX)%nat
      /\ AIMG_HI <= al_fake L /\ al_fake L + 0xb09000 <= ATOP;
  AI_relro : forall L RNG st LB m, AHEAP L RNG st LB m -> forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None;
  AI_rtcells : forall L RNG st LB m, AHEAP L RNG st LB m -> artcells m;
  AI_malloc : amalloc_stmt aci AHEAP;
  AI_free : afree_stmt aci AHEAP;
  AI_free_null : afree_null_stmt aci AHEAP
}.
End G.
Arguments aci {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AHEAP {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_aci_img {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_aci_lo {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_rng_mono {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_perm {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_frame {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_block {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_block_bounds {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_blocks_disjoint {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_blocks_nodup {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_hb_ids {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_layout {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_relro {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_rtcells {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_malloc {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_free {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
Arguments AI_free_null {segs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt rc} _.
End G_AMallocIface.

Module G_ADepotIface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Section G.
Context (depot_put_stmt depot_frame_stmt : (alayout -> (word -> option byte) -> Prop) -> Prop).
Record ADepotIfaceG := mkADepotIfaceG {
  ADEPOT : alayout -> (word -> option byte) -> Prop;
  adi_put : depot_put_stmt ADEPOT;
  adi_frame : depot_frame_stmt ADEPOT
}.
End G.
Arguments ADEPOT {depot_put_stmt depot_frame_stmt} _.
Arguments adi_put {depot_put_stmt depot_frame_stmt} _.
Arguments adi_frame {depot_put_stmt depot_frame_stmt} _.
End G_ADepotIface.

Module T_uchain.
Section Img.
Context (segs : list Segment).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Inductive uchain (m : amem) (top pc : Z) : Z -> Z -> nat -> list Z -> Prop :=
    | uc_stop : forall prev frame k,
        ~ (prev < frame /\ frame < top - 16 /\ frame mod 8 = 0 /\ (0 < k)%nat) ->
        uchain m top pc prev frame k []
    | uc_lowpc : forall prev frame k fp ra,
        prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
        bytes_at segs m (frame - 16) (le8 (Z_to_bv 64 fp)) ->
        bytes_at segs m (frame - 8) (le8 (Z_to_bv 64 ra)) ->
        0 <= ra < 4096 ->
        uchain m top pc prev frame k []
    | uc_step : forall prev frame k fp ra tr,
        prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
        bytes_at segs m (frame - 16) (le8 (Z_to_bv 64 fp)) ->
        bytes_at segs m (frame - 8) (le8 (Z_to_bv 64 ra)) ->
        4096 <= ra < 2^64 -> 0 <= fp < 2^64 ->
        uchain m top pc frame fp (if ra =? pc then k else Nat.pred k) tr ->
        uchain m top pc prev frame k ((if ra =? pc then [] else [ra]) ++ tr).
End B1.
End Img.
End T_uchain.
