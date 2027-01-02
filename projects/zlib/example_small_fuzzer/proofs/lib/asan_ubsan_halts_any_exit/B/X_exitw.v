                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small D_defs D_kit X_atexit X_atx X_atexit2 X_xdefs X_unreg X_fini.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Ltac showpc := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.

Definition exit_prefix_post (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo code : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 0xad674) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 code) s1
                  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0xb30f8) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 320, bv_unsigned sp); (0x619f88, 0x619f8c); (0x619d68, 0x619d80); (0xc36d0, 0xc36d1);
              (0xc3680, 0xc3688); (0xc45f0, 0xc45f8); (XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI);
              (0x5f9400, 0x5f9401); (0x5f9401, 0x5f9403)] m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp + -16).

Lemma exit_prefix_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (lo code tid : Z) (fin : byte) (p1 p2 : list byte) (cdt thr sec : byte) (tm1 : word)
    (o1 o2 o3 : byte) (flag dso : word),
  a0 = Z_to_bv 64 code -> tp = Z_to_bv 64 0x5f9d18 -> 0 <= code < 2^64 ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 320 -> 0x800c0000 <= lo ->
  rw_cells bsegs m 0x5f9c70 [C4 (Z_to_bv 64 tid)] -> 1 <= tid < 2^31 ->
  atx_ph m fin p1 p2 ->
  rw_cells bsegs m IN_CB [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m 0x619e88 [C8 (Z_to_bv 64 0x742a4)] ->
  rw_cells bsegs m 0x619f88 [C4 (Z_to_bv 64 0)] ->
  rw_cells bsegs m 0x619fa8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  ro_cells bsegs m 0x158be0 [C1 (Z_to_bv 8 0)] ->
  ro_cells bsegs m 0xbd578 [C8 (Z_to_bv 64 0x85680); C8 (Z_to_bv 64 0x34a18)] ->
  ro_cells bsegs m 0xbe9d0 [C8 (Z_to_bv 64 0xbd588); C8 (Z_to_bv 64 0xbd578)] ->
  ro_cells bsegs m 0xbdce0 [C8 (Z_to_bv 64 0xad4ec); C8 (Z_to_bv 64 0)] ->
  ro_cells bsegs m 0xbfa10 [C8 dso] ->
  ro_cells bsegs m 0xbe990 [C8 (Z_to_bv 64 0xc25d0); C8 (Z_to_bv 64 0xc3650)] ->
  rw_cells bsegs m 0xc36d0 [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m 0xc3680 [C8 flag] -> bv_unsigned flag <> 0 ->
  unreg_got m ->
  ro_cells bsegs m 0xc4550 [C4 (Z_to_bv 64 1)] ->
  rw_cells bsegs m 0xc45f0 [C8 (Z_to_bv 64 0)] ->
  ro_cells bsegs m 0xc6d38 [C8 (Z_to_bv 64 0x7fff8000)] ->
  rw_cells bsegs m 0xc7a18 [C1 (Z_to_bv 8 1)] ->
  ro_cells bsegs m 0xc659c [C1 (Z_to_bv 8 1)] ->
  ro_cells bsegs m 0x1588e0 [C8 (Z_to_bv 64 0xffffffffffffffff)] ->
  ro_cells bsegs m 0xbfb80 [C8 (Z_to_bv 64 0xb7224)] ->
  stk bsegs m XS1_LO XS1_HI -> stk bsegs m XS2_LO XS2_HI -> stk bsegs m XS3_LO XS3_HI ->
  gds_at m 0xc25d0 asan_gds ->
  rw_cells bsegs m 0x5f9400 [C1 o1] -> rw_cells bsegs m 0x5f9401 [C1 o2] -> rw_cells bsegs m 0x5f9402 [C1 o3] ->
  mem_inv bsegs m ->
  evt bsegs (exit_prefix_post sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xad608) fc None m (seg_rom bsegs)).
Proof.
  intros until dso. intros -> -> HC ST LO LOLO TID HT ATX INCB ATA EXL LIBC COV FA GF GCX DSO GX CPL FLG FLGNZ (UG1 & UG2) RG MUX SHC AI CP
    THR RMS SC1 SC2 SC3 GDS O1 O2 O3 MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 320, bv_unsigned sp); (0x619f88, 0x619f8c); (0x619d68, 0x619d80); (0xc36d0, 0xc36d1);
              (0xc3680, 0xc3688); (0xc45f0, 0xc45f8); (XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI);
              (0x5f9400, 0x5f9401); (0x5f9401, 0x5f9403)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU16 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  assert (EUT : bv_unsigned (Z_to_bv 64 tid) = tid) by (apply unsigned_lit; lia).
  destruct ATX as (kx & HLx & HTx & (f1x & g1x & HFx & HAx & HKx) & HFINx).
  unfold atexit_cells, ATX, BUILTIN, E_CALL in HTx. unfold ATX_F1 in HFx. unfold ATX_A1 in HAx. unfold TR_LATCH in HLx. unfold IN_CB in INCB.
  carve_frame 16%nat ST.
  do 6 lstep.
  rewrite (sx32_small_A tid ltac:(lia)).
  lstep. lstep.

  amo_step. showpc. replace (sx32 (Z_to_bv 64 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  astep. showpc. amo_step. showpc. astep. showpc.
  astep. showpc. fold_sx32. fold_closed_in_goal.
  astep. showpc. astep. showpc.
  astep. showpc.

  astep.
  call funcs_on_exit_spec2; [rewrite EU16; exact ST| exact HTx| exact HFx| exact HAx| exact HKx| exact INCB| exact ATA| exact LIBC| exact COV| assumption| lia| lia|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU16 in H; rename H into ST end.

  astep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (GDS1 : gds_at mm 0xc25d0 asan_gds)
      by (apply (gds_at_agree _ m _ _ GDS); apply (agree_of_munch _ _ _ _ MU); intros xa Hxa;
          rewrite asan_gds_length in Hxa; cbn [outside]; lia) end.
  clear GDS.
  call fini_spec; [rewrite EU16; exact ST| lia| lia| exact FA| exact GF| exact GCX| exact DSO| exact GX| exact CPL| exact FLG| exact FLGNZ
        | exact (conj UG1 UG2)| exact RG| exact MUX| exact SHC| exact AI| exact CP| exact THR| exact RMS| exact SC1| exact SC2| exact SC3
        | exact GDS1| exact O1| exact O2| exact O3| assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU16 in H; rename H into ST end.

  astep.
  unfold exit_prefix_post. sys_finish.
Qed.

Lemma exit_tail_spec : forall (sp code : Z) (gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : mem),
  0 <= code < 2^64 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (ra' : word),
      ms' = MSsvc (mkR ra' (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 code) s1 (Z_to_bv 64 code) (Z_to_bv 64 code) a2 a3 a4 a5 a6
                       (Z_to_bv 64 94) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0xad3e0) (Z_to_bv 64 94) fc None m (seg_rom bsegs))
    (MS (mkR (Z_to_bv 64 0xad674) (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xad674) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HC MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 4 lstep. step_ecall.
  eexists. reflexivity.
Qed.
