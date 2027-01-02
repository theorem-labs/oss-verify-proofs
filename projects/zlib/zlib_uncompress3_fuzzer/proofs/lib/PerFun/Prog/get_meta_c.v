(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 23-25, 27, 32-33, 37, 47, 59-60, 62-68, 73-79, 81-86, 88-95, 97-102, 104-110, 112-113, 119-131, 133-134: RCTX, RMLOCK, RNEED_LOCKS, RGOT_SSP, RSSP_GUARD and 15 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (line 106: RPAGE_SIZE); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 23, 38-42, 143-168: rget_meta_post, rget_meta_spec with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; its Require of SFModel dropped. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/get_meta_c.v, SHA-256
   2cfeb27edd4fa861d8859700af35a42c515332811ebfb9ae971aa97575fd861b; offsets and lengths of one binary became fields of
   the record, or went to the build's own file; a contract that is stated only; names of files that are joined now;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/get_meta_c.v,
   SHA-256 0e207bb68e1a625ea3d4cc4676ddfa5d61bcb22645774f62e5d5cd50f8712724; with the module paths of this target. *)
(** * Contracts of get_meta, musl heap family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and four numbers of the image: [k1], [k2] and [k3] are the starts of the second,
    third and fourth range of [ref_reserved], and [k4] is the length of the fourth; the sentences about the image
    that the contract uses are stated over the same.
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
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
Import MallocAnd3More.Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import
  RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P12tM_generalAnd8More.
Import ListNotations.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

Module rget_meta.
Section Img.
Context (segs : list Segment) (SY : HeapS.t) (k1 k2 k3 k4 : Z).
Section B1.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ref_reserved : list (Z * Z) := [(0x10000, HeapS.x_seg1_len SY); (k1, HeapS.x_seg2_len SY); (k2, 0x1000);
    (k3, k4)].
  Definition RCTX : Z := (HeapS.s___malloc_context SY).
  Definition RMLOCK : Z := (HeapS.s___malloc_lock SY).
  Definition RNEED_LOCKS : Z := (HeapS.s___libc SY + 3)%Z.
  Definition RGOT_SSP : Z := (HeapS.g___stack_chk_guard SY).
  Definition RSSP_GUARD : Z := (HeapS.s___stack_chk_guard SY).
  Definition rget_meta_entry : Z := (HeapS.s_get_meta SY).
End B1.
Section B2.
  Local Open Scope Z_scope.
  Definition RPAGE_SIZE : Z := (HeapS.s___libc SY + 48)%Z.
End B2.
Section B3.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Variable st : mstate.
  Variable m : word -> option byte.
  Definition rstatics : Prop :=
    s_reserved st = ref_reserved /\ s_atop st = ATOP /\ s_secret st = 0.
  Definition rregions_wf : Prop :=
    rstatics
    /\ (forall rid r, (s_regions st) !! rid = Some r ->
          0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r
          /\ r_base r + round_up_pg (r_len r) <= ATOP
          /\ ranges_free ref_reserved (r_base r) (round_up_pg (r_len r)) = true)
    /\ (forall rid1 r1 rid2 r2, (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
          r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1)
    /\ (forall a ar, (s_areas st) !! a = Some ar ->
          exists r, (s_regions st) !! (fst a) = Some r /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0
                    /\ r_kind r <> RKGroup /\ lr_lo r <= r_base r + snd a)
    /\ (forall b gh, (s_groups st) !! b = Some gh ->
          exists r, (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0).
  Local Abbreviation rctx_head_cells := (P12tM_generalAnd8More.RMallocRep_general.RMallocRep.rctx_head_cells (rc:=rc)
    st).
  Definition rmrep_ctx : Prop :=
    rw_cells segs m RCTX rctx_head_cells
    /\ u64arr segs m (RCTX + 80) (actives st)
    /\ u64arr segs m (RCTX + 464) (usages st)
    /\ u8arr segs m (RCTX + 848) (unmap_seqs st)
    /\ u8arr segs m (RCTX + 880) (bouncess st)
    /\ rw_cells segs m (RCTX + 912) (ctx_tail_cells st).
  Definition rmrep_globals : Prop :=
    rw_cells segs m RMLOCK [C4 (wz 0)]
    /\ rw_cells segs m RNEED_LOCKS [C1 (b8 0)]
    /\ rw_cells segs m RPAGE_SIZE [C8 (wz 4096)]
    /\ rw_cells segs m RGOT_SSP [C8 (wz RSSP_GUARD)]
    /\ rw_cells segs m RSSP_GUARD [C8 CAN].
  Definition rarea_rep (a : aptr) (ar : area) : Prop :=
    rw_cells segs m (conc st a) [C8 (wz SECRET); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)]
    /\ (forall k, 0 <= k < NSLOTS ->
          rw_cells segs m (conc st a + AREA_HDR + META_SIZE * k)
                   (meta_cells st (get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k)))))
    /\ rw_cells segs m (conc st a + 4064) [CB 32 (zeros 32)].
  Definition rmrep_areas : Prop :=
    forall a ar, (s_areas st) !! a = Some ar -> rarea_rep a ar.
  Definition rgroup_rep (b : aptr) (gh : ghdr) : Prop :=
    exists w8 : byte,
      rw_cells segs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
      /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
  Definition rmrep_groups : Prop :=
    forall b gh, (s_groups st) !! b = Some gh -> rgroup_rep b gh.
  Definition rshadow_rep (rid : N) (r : region) : Prop :=
    wr_at segs m (r_base r) (round_up_pg (r_len r))
    /\ forall o v, 0 <= o < round_up_pg (r_len r) ->
         cell_read (get_shadow st rid) o = Known v ->
         bytes_at segs m (r_base r + o) [b8 v] /\ 0 <= v < 256.
  Definition rmrep_shadow : Prop :=
    forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> rshadow_rep rid r.
  Definition rmrep : Prop :=
    rregions_wf /\ rmrep_ctx /\ rmrep_globals /\ rmrep_areas /\ rmrep_groups /\ rmrep_shadow.
End B3.
Section B4.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition rget_meta_post (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7 gw : word) (off16 : Z)
     (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists a2 a3 a4 a5,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 gw (wz off16) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m (seg_rom segs).
  (* Stated, not proved: no proof of this library uses it; get_meta's contract, written out for each program, is proved
     as rget_meta_spec in Link/W_Plain_0a.v, Link/W_OrigPlain_0a.v, Link/W_Ubsan_0a.v and Link/W_OrigUbsan_0a.v. *)
  Definition rget_meta_c : Prop :=
    forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      st (p : aptr) r g gh ar (b3 lo hi : Z),
    let sh := get_shadow st (fst p) in
    let po := snd p in
    let off16 := lo + 256 * hi in
    let idx := Z.land b3 31 in
    let base := aadd p (- (UNIT * off16) - UNIT) in
    let mr := get_meta_rec st g in
    rmrep st m -> mem_inv segs m ->
    (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
    bv_unsigned a0 = r_base r + po -> po mod 16 = 0 ->
    16 <= po -> 16 * off16 + 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
    cell_read sh (po - 4) = Known 0 -> cell_read sh (po - 3) = Known b3 ->
    cell_read sh (po - 2) = Known lo -> cell_read sh (po - 1) = Known hi ->
    (s_groups st) !! base = Some gh -> g_meta gh = Some g -> meta_slot st g -> 0 <= snd g ->
    m_mem mr = Some base ->
    (s_areas st) !! (area_of g) = Some ar -> a_check ar = c_secret (ctx st) ->
    c_init_done (ctx st) = 1 ->
    0 <= m_avail mr < 2^32 -> 0 <= m_freed mr < 2^32 -> 0 <= c_secret (ctx st) < 2^64 ->
    0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
    idx <= m_last_idx mr -> Z.testbit (m_avail mr) idx = false -> Z.testbit (m_freed mr) idx = false ->
    (m_sizeclass mr < 48 -> size_class (m_sizeclass mr) * idx <= off16 < size_class (m_sizeclass mr) * (idx + 1)) ->
    (48 <= m_sizeclass mr -> m_sizeclass mr = 63) ->
    (m_maplen mr <> 0 -> off16 <= m_maplen mr * 256 - 1) ->
    evt segs (rget_meta_post ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7 (wz (conc st g)) off16 F fc m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 rget_meta_entry) fc None m (seg_rom segs)).
End B4.
End Img.
End rget_meta.
