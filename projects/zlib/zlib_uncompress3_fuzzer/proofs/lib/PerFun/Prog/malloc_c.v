(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 23-27, 32-35, 47, 59-60, 62-68, 73-79, 81-86, 88-95, 97-102, 104-110, 112-113, 119-131, 133-134: RCTX, RMLOCK, RLIBC, RNEED_LOCKS, RGOT_SSP and 17 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (lines 106, 108: RPAGE_SIZE, RAUXV_CELL); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_iface.v (lines 24-25, 27, 30-32, 35-37, 49-50, 52-54, 132-133, 146-147, 155-173, 175-189: RMALLOC_SYM, RMALLOC_STACK, ralloc_static, RHEAP, rclient_addr and 5 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 143, 300-307, 309-315: rauxv_list, rauxv_ok with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; its Require of SFModel dropped. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/malloc_c.v, SHA-256
   a55864f0beffe22f980345ec3b9b9e075b99022e899bf86759cd9150e52f9c00; offsets and lengths of one binary became fields of
   the record, or went to the build's own file; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/malloc_c.v,
   SHA-256 24a505b361a67d3cfb1b0eb447e2d8319b1c430d89498d4e7963c6c455d59c0a; with the module paths of this target. *)
(** * Contracts of malloc, musl heap family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and five numbers of the image: [k1], [k2] and [k3] are the starts of the second,
    third and fourth range of [ref_reserved], [k4] is the length of the fourth, and [k5] is the end of the image;
    the sentences about the image that the contract uses are stated over the same.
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
  RegsEquivAnd2More.
Import RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  SysStepAndMonadX.
Import SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
Import MallocAnd3More.Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import
  RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  Malloc_ifaceAnd2More.
Import Malloc_ifaceAnd2More.MallocHINV.
Import Malloc_ifaceAnd2More.Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
Import StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require malloc_c_data.
Import ListNotations.
Import ITree.Exc.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

Module rmalloc.
(* The contract of the builds Plain and Ubsan. *)
Section Img.
Context (segs : list Segment) (SY : HeapS.t) (k1 k2 k3 k4 k5 : Z).
Section B1.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition RCTX : Z := (HeapS.s___malloc_context SY).
  Definition RMLOCK : Z := (HeapS.s___malloc_lock SY).
  Definition RNEED_LOCKS : Z := (HeapS.s___libc SY + 3)%Z.
  Definition RGOT_SSP : Z := (HeapS.g___stack_chk_guard SY).
  Definition RSSP_GUARD : Z := (HeapS.s___stack_chk_guard SY).
  Definition RLIBC : Z := (HeapS.s___libc SY).
End B1.
Local Abbreviation ref_reserved := (malloc_c_data.rmalloc.ref_reserved SY k1 k2 k3 k4).
Local Abbreviation RERRNO := (malloc_c_data.rmalloc.RERRNO SY).
Local Abbreviation RATP := (malloc_c_data.rmalloc.RATP SY).
Section B2.
  Local Open Scope Z_scope.
  Definition RPAGE_SIZE : Z := (HeapS.s___libc SY + 48)%Z.
  Definition RAUXV_CELL : Z := (HeapS.s___libc SY + 8)%Z.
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
  Definition rsecw : word := wz (SECRET * c_init_done (ctx st)).
  Definition rctx_head_cells : list cell :=
    let c := ctx st in
    [C8 rsecw; C4 (wz (c_init_done c)); C4 (wz (c_mmap_counter c));
     C8 (pw st (c_free_meta_head c)); C8 (pw st (c_avail_meta c));
     C8 (wz (c_avail_meta_count c)); C8 (wz (c_avail_meta_area_count c)); C8 (wz (c_meta_alloc_shift c));
     C8 (pw st (c_meta_area_head c)); C8 (pw st (c_meta_area_tail c)); C8 (pw st (c_avail_meta_areas c))].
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
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition rauxv_list (vs : list Z) (r : bool) (rnd : Z) : list word :=
    map wz ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0; 43; nth 4 vs 0;
             44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
             16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
             5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
             12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
             31; nth 24 vs 0]
            ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0]).
  Definition rauxv_ok (m : mem) (B : Z) : Prop :=
    exists av (vs : list Z) (r : bool) rnd,
      rw_cells segs m RAUXV_CELL [C8 (wz av)]
      /\ bytes_at segs m av (u64s (rauxv_list vs r rnd))
      /\ bytes_at segs m (rnd + 8) (le8 (wz SECRET))
      /\ ATOP <= B /\ B <= av /\ av + 8 * Z.of_nat (length (rauxv_list vs r rnd)) <= 2^64 /\ B <= rnd + 8 /\ rnd + 16 <= 2^64
      /\ 0 <= rnd < 2^64.
End B4.
Section B5.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition RHEAP (s : PState) (LB : list block) (m : mem) : Prop :=
    exists st LB0, Permutation.Permutation LB0 LB /\ strip st = ps_m s /\ rmrep st m
                   /\ HINV_from ref_reserved st (ps_brk s) LB0.
  Definition RMALLOC_STACK : Z := 8192.
  Definition ralloc_static (a : Z) : Prop :=
    (RLIBC <= a < RCTX + 928) \/ (RERRNO <= a < RERRNO + 4)
    \/ (RSSP_GUARD <= a < RSSP_GUARD + 8) \/ (RGOT_SSP <= a < RGOT_SSP + 8).
  Definition rclient_addr (LB : list block) (SP : Z) (a : Z) : Prop :=
    SP <= a \/ (k2 <= a < k5 /\ ~ ralloc_static a) \/ in_block LB a.
  Definition rheap_pres (LB : list block) (SP : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> rclient_addr LB SP a ->
      m' (wa a) = m (wa a) /\ (wview segs m (wa a) <> None -> wview segs m' (wa a) <> None).
  Local Abbreviation rblock_range := (malloc_c_data.rmalloc_2.rblock_range k5 (rc:=rc)).
  Definition raddr_exposed (s : PState) (n : Z) : Prop :=
    MMAP_THRESHOLD <= n \/ ps_m s = ps_m (ps_init (reservedZ segs) ATOP).
  Definition rmalloc_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (s : PState) (LB : list block) (n lo B : Z) (m : mem)
      (r : option bptr) (s' : PState) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (errv' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (errno_addr tp) [C4 errv']
      /\ rauxv_ok m' B
      /\ rheap_pres LB (bv_unsigned sp) m m'
      /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
      /\ match r with
         | None => a0 = Z_to_bv 64 0 /\ RHEAP s' LB m'
         | Some p => exists A junk,
             a0 = Z_to_bv 64 A /\ rblock_range A n
             /\ RHEAP s' ((p, A, n) :: LB) m'
             /\ rw_cells segs m' A [CB (Z.to_nat n) junk]
             /\ (raddr_exposed s n -> A = ptr_addr s' p)
         end.
  Definition RMALLOC_SYM : Z := (HeapS.s_malloc SY).
  Definition rmalloc_c : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : PState) (LB : list block) (n lo B : Z) (errv : word),
    RHEAP s LB m ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
    rw_cells segs m (errno_addr tp) [C4 errv] ->
    mem_inv segs m ->
    tp = Z_to_bv 64 RATP ->
    a0 = Z_to_bv 64 n -> 0 <= n < 2^32 ->
    implM segs (raw_malloc n) s
          (rmalloc_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB n lo B m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 RMALLOC_SYM) fc None m (seg_rom segs)).
End B5.
End Img.
End rmalloc.
