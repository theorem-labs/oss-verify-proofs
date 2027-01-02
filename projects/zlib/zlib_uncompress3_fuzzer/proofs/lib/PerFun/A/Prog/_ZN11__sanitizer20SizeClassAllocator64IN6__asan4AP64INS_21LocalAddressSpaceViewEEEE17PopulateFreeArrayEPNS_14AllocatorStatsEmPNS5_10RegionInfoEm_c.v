(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 27, 31-32, 36-38, 78, 85-86, 98-100: amem, ATP, AIMG_LO, AIMG_HI, KLS and 8 more); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (lines 18, 20, 48, 50-51, 63-66, 228-229: ARI_STRIDE, aregion, afreearr, aregion_info, junk_at and 2 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apopulate.v (lines 131-132, 134, 136, 178-179, 547-583, 970-1008: populate_entry, POPULATE_STACK, fvals, populate_ret, populate_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 19-28: poison_cells with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (lines 25-32: rmap_cells with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aensure.v (lines 70-79: m3_cells with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AProto.v (lines 19, 24-26, 44, 46-57, 83: fp_bw, MAP_NORESERVE, fstepS, implS with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_c.v,
   SHA-256 9f552edfc352104b0de5095dfed4a87dab354b0124edd4672cab7a01f9f49a1d; the end of the image is a variable or a
   field, not a number; a contract that is stated only; names of files that are joined now; comments added or reworded.
   *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_c.v,
   SHA-256 87f015d2dec76ef33ceea73c669a54d908529cfac5f0679509f1b57c8a1b982f; with the module paths of this target. *)
(** * Contracts of
    _ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm,
    ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs],
    the family's symbol record [SY] and, where the builds differ, parameters ([fr] a frame size, [k<n>]
    a numeral that lies in a section but is no symbol's address); the sentences about the image that the contract uses
    are stated over the same.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More.
Import RegsEquivAnd2More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C78_general3And7More KitCore_general KitCore_general2.
Import ListNotations.
Import Exc.
Local Coercion zw : Z >-> bv.

Module populate.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Import BothRuntimeState_general2And3More.ABase_general.ABase C78_general3And7More.C78_general3.PopPShared
  KitCore_general.ABase KitCore_general.AProto KitCore_general2.ARep.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition ATP : Z := (AsanS.s____environ SY + 208)%Z.
  Definition AINSTANCE : Z := (AsanS.s__ZN6__asanL8instanceE SY).
  Definition ATP88 : Z := (AsanS.s____environ SY + 120)%Z.
  Definition ATSD : Z := (AsanS.s___pthread_tsd_main SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition AIMG_LO : Z := 0x10000.
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition azero (m : amem) (A n : Z) : Prop :=
    (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) /\ wr_at segs m A n.
  Definition fill_at (m : amem) (A len v : Z) : Prop :=
    rw_cells segs m A [CB (Z.to_nat len) (repeat (Z_to_bv 8 v) (Z.to_nat len))].
  Definition junk_at (m : amem) (A len : Z) : Prop :=
    exists bs, rw_cells segs m A [CB (Z.to_nat len) bs].
End B2.
Local Open Scope Z_scope.
Notation POPULATE_STACK := 512 (only parsing).
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition poison_cells (m : amem) : Prop :=
       rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                                 C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]
    /\ rw_cells segs m (AsanS.g__ZN14__interception11real_memsetE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN14__interception11real_memsetE SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]
    /\ rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]
    /\ rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL17can_poison_memoryE SY) [C1 (Z_to_bv 8 1)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 120)%Z [C8 (Z_to_bv 64 18446744073709551615)].
End B3.
Section B4.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition rmap_cells (m : amem) : Prop :=
       rw_cells segs m (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY))]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY) [C8 (Z_to_bv 64 4096)]
    /\ rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                                 C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 260)%Z [C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 144)%Z [C8 (Z_to_bv 64 0)].
End B4.
Section B5.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition m3_cells (L : alayout) (m : amem) : Prop :=
       poison_cells m /\ rmap_cells m
    /\ rw_cells segs m (AsanS.s__ZN6__asanL14tsd_key_initedE SY) [C1 (Z_to_bv 8 1)] /\ rw_cells segs m (AsanS.s__ZN6__asanL7tsd_keyE SY) [C4 (Z_to_bv 64 0)]
    /\ rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells segs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]
    /\ rw_cells segs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 32)%Z [C8 (Z_to_bv 64 (al_space_beg L))]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 40)%Z [C4 (Z_to_bv 64 4294967295)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 48)%Z [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 56)%Z [C1 (Z_to_bv 8 0)].
End B5.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B6.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition fstepS (n : node) (rsp : resp) (R R' : footprint) : Prop :=
    fstepA n rsp R R' /\
    match n with
    | NMmap addr len prot flags =>
        (Z.land flags MAP_NORESERVE = 0 ->
         prot = PROT_READ + PROT_WRITE ->
         bv_unsigned (eff_ret rsp) mod page_size = 0 ->
         rng R' (shad (bv_unsigned (eff_ret rsp))) (shlen (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))))
        /\ fp_bw R'
    | NMunmap _ _ => fp_le R R'
    | _ => True
    end.
End B6.
Local Open Scope Z_scope.
Notation implS segs RNG t Q ms := (@implF node segs (at_nodeA segs) fstepS _ RNG t Q ms).
Section B7.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition populate_entry := (AsanS.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm SY).
End B7.
Section B8.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition populate_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c req lo : Z) (sj : list word) (m : amem)
      (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
    let r := get_cls st c in let S := size_of_class c in
    let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
    let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
    fp_le RNG RNG' /\
    exists mu' mfa' ncnt sj' (stm' : word),
       ( (au + req * S <= mu /\ mu' = mu)
        \/ ((mu < au + req * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + req * S - mu) K_USER_MAP
            /\ rw_cells segs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
            /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
            /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
    /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
    /\ ncnt = (mu' - au) / S /\ 0 <= ncnt
    /\ ( (4 * (nf + ncnt) <= mfa /\ mfa' = mfa)
        \/ (mfa < 4 * (nf + ncnt) /\ mfa' = rup (4 * (nf + ncnt)) K_FREEARR_MAP
            /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
            /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
    /\ 4 * (nf + ncnt) <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
    /\ u32arr segs m' (FA + 4 * nf) (fvals au S (Z.to_nat ncnt))
    /\ junk_at m' (FA + 4 * (nf + ncnt)) (mfa' - 4 * (nf + ncnt))
    /\ st2 = put_cls c (mkAClass mu' (au + ncnt * S) (nf + ncnt) mfa' (c_count r)) st
    /\ munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
              (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
              (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
              (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
              (RI + 16, RI + 56); (RI + 68, RI + 69)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (RI + 16)
         [C8 (Z_to_bv 64 (nf + ncnt)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 (au + ncnt * S)); C8 (Z_to_bv 64 0);
          C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m' (RI + 68) [C1 (Z_to_bv 8 0)]
    /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
    /\ rw_cells segs m' (al_t L + 2792) [C8 stm']
    /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
    /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
    /\ m3_cells L m'.
  (* Stated, not proved: no proof of this library uses it; the function's contract, written out for the programs, is
     proved as populate_spec in ck/C78.v, ck/C7_10.v and ck/C8_11.v. *)
  Definition populate_c : Prop :=
    forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
    let r := get_cls st c in let S := size_of_class c in
    let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
    let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
    mem_inv segs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 RI -> a4 = Z_to_bv 64 req ->
    m3_cells L m ->
    rw_cells segs m (RI + 16)
       [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
    rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
    u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
    rw_cells segs m (al_t L + 2792) [C8 stm] ->
    rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
    azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
    azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
    a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
    0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
    0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
    0 <= req < 2^31 ->
    0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
    BothRuntimeState_general2And3More.ABase_general.ABase.sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP ->
      BothRuntimeState_general2And3More.ABase_general.ABase.sclr (al_t L) 4096 ->
      al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
    (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
    (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
    (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
    rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
    AIMG_HI <= al_ctx L ->
    iclr (al_t L) 4096 ->
    (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        populate_ret L RNG sp st c req lo sj m st2 RNG' m' ->
        implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom segs))) ->
    implS segs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 populate_entry) fc None m (seg_rom segs)).
End B8.
End Img.
End populate.
