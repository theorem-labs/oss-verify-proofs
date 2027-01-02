(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3DefsB — NEW, STATEMENT ONLY, d1 (          ,           ; the RT-both FUZZJ K route): the ASan + UBSan
      (both image, RtImageB) M3 statements after the mode dispatch, the B forms of RtM3DefsA's m3_postA / mm_postA /
      ri_preA / m2_file_stmtA / m2_whole_stmtA / m2_mem_stmtA / m3A_stmt.

    Not a rename of RtM3DefsA: image B's harness carves its frame differently (UB_rt_entry_plan / UB_rt_entry_mem).
    The plan part (plan_postB, plan_chain_stmtB) is        's RtM3DefsPB; this file states the rest over it.
    B layout (RtM3DefsPB's header has the derivation):
    - save area at SP0 - 256 (callee-saved registers at SP0 - 104, [lfb_saved]); S1 = (SP0 - 256) & -32 >= SP0 - 287;
    - the 1408-byte frame FB = FK (fake arm) or S1 - 1408 (real arm: S1 is 32-aligned), so a callee runs at or above
      SP0 - 1695 (A: S1 - 1408 >= SP0 - 1631): the callee stack bounds are [sp - 1696] (A: [sp - 1632]); fsstk too
      from d1d (the release runs at the frame), while plan_chain_stmtB keeps [sp - 1632] (__asan_stack_malloc runs
      from the save area, before the frame);
    - the stack premise is [lo + 4384 <= sp] (plan_chain_stmtB's: the       at S1 - 4096);
    - inside the frame the A layout holds: header (m3b_hdr) ++ 872 bytes at FB, the run at FB + 32, the plan at
      FB + 896, FB + 1328 .. FB + 1408; the frame's shadow at run_init's call is [lfb_sh_dwb] (Dwb leaves it; the
      one-shot path's W8 writes the same bytes);
    - at run_init's call (both whole-file paths: Dwb and the one-shot path's W8 share the call site, return address
      lmb_ret_ri =        ): a0 = s2 = FB + 32, a1 = FB + 896, s1 = S1, s3 = shad FB, s7 = N, s8 = P, s10 = FB,
      s11 = SHB; the spill slots at S1 + 24 .. S1 + 152 are RtM3DefsPB's m3b_loc with S1 + 24 = FK (Dw / Dwb) and
      S1 + 56 = FB (Dwb / W8).
    d1: type-checked statements; the Whole / Mem / File B proofs fit them (          's re-chains).
    d1c (                  11-10): m2_whole_stmtB's and m3B_stmt's callee budget is [lo + 16 + cstk k <= sp - 1696]
    (d1b: [lo + cstk k <= sp - 1696]): the one-shot path calls rt_xmalloc, whose 16-byte frame puts malloc 16 bytes
    below the callees' sp (as RtM3U's [lo + 16 + cstk k <= fp] at the UBSan image).  m2_file_stmtB / m2_mem_stmtB are
    unchanged (no harness-level rt_xmalloc; run_init's is inside hstk HRunInit).
    d1d (                  11-10;              ,           /       ): fsstk's bound is [sp - 1696] (d1c: [sp - 1632])
    in m2_file_stmtB, m3B_stmt and m2_mem_stmtB: the real arm's release (__asan shadow clear) runs with the frame as
    its sp, which can be SP0 - 1695.  plan_chain_stmtB (RtM3DefsPB) keeps [sp - 1632]: __asan_stack_malloc runs from
    the save area.
    d1e (                  11-10): ri_preB's frame tail is [CB 72 jt] at FB + 1328 (d1d: [CB 80 jt], plan_postB's), as
    ri_preA's: on the fake arm the frame's last 8 bytes are not client memory (law_ff_client stops at FB + 1400), so
    no callee contract keeps them through the one-shot pass.  RtM2MemB reads none of them.
    d2 (         ,         G10,           ; the v6 harness, UB_rt_entry_plan          / UB_rt_entry_mem         ):
    what the v6 code forces, and nothing else.  The frame is 1568 bytes (196 shadow bytes; was 1408 / 176): the
    footprint [sha_of F0 1568; (F0, F0 + 1568)] and the real arm's [F0 + 1568 <= sp] in m3_postB / mm_postB.  The
    real arm's frame S1 - 1568 can be SP0 - 1855, so every callee stack bound (cstk, hstk, fcstk, fsstk) is
    [sp - 1856] (was [sp - 1696]) in m2_file_stmtB, m3B_stmt, m2_whole_stmtB and m2_mem_stmtB; [lo + 4384 <= sp] is
    unchanged.  ri_preB / m3b_loc_ri are rewritten at the v6 run_init call (see ri_preB). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.UB_rt_entry_plan
  AsanUbsan.ZL2W.UB_rt_entry_mem AsanUbsan.ZL2W.RtM3DefsPB.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the spill slots the in-memory stream reads, at S1 + 48 .. S1 + 96, at run_init's call (d2, v6 UB_rt_entry_plan
    lfb_loc as both whole-file paths leave it): slot 48 free ([x48]; W9l stores the frame there), 56 the fake-stack
    frame FK (W13 reads it back), the deflate steps' ~d / d words at 64 / 72 (d = FB + 1120), the run (80), the plan
    (88, FB + 1072) *)
Definition m3b_loc_ri (FB FK : Z) (x48 : word) : list cell :=
  [C8 x48; C8 (wz FK); C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120)); C8 (wz (FB + 32)); C8 (wz (FB + 1072))].

(** the frame's shadow at run_init's call, as cells *)
Definition m3b_sh_run : list cell := map C1 lfb_sh_dwb.

Section M3B.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.

(*         (G8 of                , N-11-25): m3_postB, mm_postB and m2_file_stmtB below are on the v6 frame
   (1568 bytes, 196 shadow bytes; the stack bounds with it: the frame + 288 = 1856), as the v6 walks force; the
   rest of this file (ri_preB, m2_whole_stmtB, m2_mem_stmtB, m3B_stmt, m3b_loc_ri) is G10b's: d2 above (         's delta over this edition         ). *)
(** the harness's return: m3_postA at the both image *)
Definition m3_postB (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : Z -> St -> machine_state -> Prop :=
  fun r s' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                         (F0 : Z) (FC : list (Z * Z)),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ env c s' m' [] sp tp lo /\ frame c s s' m m' sp ([sha_of F0 1568; (F0, F0 + 1568)] ++ FC)
    /\ zfree m' lo (bv_unsigned sp)
    /\ ffrel s' m'
    /\ ((ffr c s' F0 /\ FC = ffcells c F0) \/ (lo <= F0 /\ F0 + 1568 <= bv_unsigned sp /\ FC = [])) /\ 0 <= F0.

(** the harness's return after the frame release, as the M2 cuts give it: mm_postA at the both image *)
Definition mm_postB (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z)
         (FC : list (Z * Z)),
    ms = MS (mkR rax sp0 gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
                 t3 t4 t5 t6) F (ret_pc rax) fc None m (seg_rom psegs)
    /\ frm0 fc /\ env c s m [] sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of F0 1568; (F0, F0 + 1568)] ++ FC)
    /\ zfree m lo (bv_unsigned sp0)
    /\ ffrel s m
    /\ ((ffr c s F0 /\ FC = ffcells c F0) \/ (lo <= F0 /\ F0 + 1568 <= bv_unsigned sp0 /\ FC = [])) /\ 0 <= F0.

(** the cut for the both image's M2-file: from the dispatch in streaming-file mode to the return *)
Definition m2_file_stmtB : Prop :=
  forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1856) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1856 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856 ->
  plan_postB env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo bs
    (lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) pl rest s ms ->
  plan_ok pl -> iflush_ok pl -> p_file pl = true ->
  Z.of_nat (length rest) <= 2 ^ 29 ->
  implM psegs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (mm_postB c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    ms.

(** M3 on the both image (the B top): LLVMFuzzerTestOneInput at rtb_entry_entry refines [rt_fuzz_one] *)
Definition m3B_stmt : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1856) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1856) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1856 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1856 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  SZ <= 2 ^ 29 ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_postB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rtb_entry_entry) fc None m (seg_rom psegs)).

(** At run_init's call (pc rtb_run_init_entry, ra lmb_ret_ri), as both whole-file paths leave it.  d2 (         , v6
    harness,         G10): the registers of UB_rt_entry_plan's Dwb / UB_rt_entry_mem's W8 posts (a0 = s2 = FB + 32,
    a1 = FB + 1072, s3 = shad FB, s7 = SHB, s8 = N, s9 = P, s11 = FB); the spill slots the mem walk reads at S1 + 48 ..
    S1 + 96 ([m3b_loc_ri]: slot 48 free, W9l writes it); the frame as junk below the plan (W13 writes its first word,
    run_init takes the run at FB + 32); the plan at FB + 1072; the frame's 196 shadow bytes (the last one, the frame's
    last 8 bytes, on the real arm only); the frame 1568 bytes. *)
Definition ri_preB (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 x48 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (m : mem)
         (S1 FB FK : Z) (jf : list byte),
    ms = MS (mkR (wz lmb_ret_ri) (wz (lfb_sp FK S1)) gp tp t0 t1 t2 sp0 (wz S1) (wz (FB + 32)) (wz (FB + 1072))
                 a2 a3 a4 a5 a6 a7 (wz (FB + 32)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FB) t3 t4 t5 t6)
            Fr (wz rtb_run_init_entry) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ lfb_ctx m lo (bv_unsigned sp0) S1 FB FK (lfb_sp FK S1)
    /\ lo + 4384 <= bv_unsigned sp0 /\ bv_unsigned sp0 < 2 ^ 62
    /\ ((FK = 0 /\ (forall s1 m1, ffrel s1 m1))
        \/ (FK <> 0 /\ ffr c s FB
            /\ (P + N <= FB \/ FB + 1568 <= P) /\ (P + N <= shad FB \/ shad FB + 196 <= P)
            /\ (FB + 1568 <= shad 0 \/ shad UTOP <= FB)))
    /\ rw_cells psegs m (S1 + 48) (m3b_loc_ri FB FK x48)
    /\ rw_cells psegs m (bv_unsigned sp0 - 104) sv
    /\ rw_cells psegs m FB [CB 1072 jf]
    /\ plan_cellsA m (FB + 1072) pl
    /\ rw_cells psegs m (shad FB) (firstn 195 m3b_sh_run)
    /\ (FK = 0 -> rw_cells psegs m (shad FB + 195) (skipn 195 m3b_sh_run))
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo
    /\ acc psegs m P N /\ client c s sp0 P N
    /\ env c s m [] sp0 tp lo
    /\ frame c s00 s m00 m sp0 ([sha_of FB 1568; (FB, FB + 1568)] ++ fcellsB ffcells c FK FB)
    /\ zfree m lo (lfb_sp FK S1)
    /\ (FK = 0 \/ ffheld c s m FB).

(** the whole-file mode's one-shot round trip, in continuation form: from the dispatch, the model's moneshot then any
    K that holds from run_init's call *)
Definition m2_whole_stmtB : Prop :=
  forall {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan) (rest : list byte)
    (sv : list cell) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp0 - 1856) ->
  plan_postB env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo bs sv pl rest s ms ->
  plan_ok pl -> p_file pl = false ->
  (forall s' ms' P N, ri_preB c s00 m00 sp0 gp tp lo pl P N rest sv s' ms' -> implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s Q ms.

(** the in-memory stream, from run_init's call to the harness's return *)
Definition m2_mem_stmtB : Prop :=
  forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp0 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856) ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856 ->
  ri_preB c s00 m00 sp0 gp tp lo pl P N rest (lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) s ms ->
  plan_ok pl -> iflush_ok pl ->
  implM psegs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (mm_postB c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    ms.

End M3B.
