(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/X_exitw.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta fb12558f75e27fd6eefa157589a80c7c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_unreg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_fini.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Ltac showpc := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.

Definition exit_prefix_post (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (lo code : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_exit + 0x6c)%Z)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 code) s1
                  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0xb3920) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 320, bv_unsigned sp); (0x5fa808, 0x5fa80c); (0x5fa5e8, 0x5fa600); (0xc3f10, 0xc3f11);
              (0xc3ec0, 0xc3ec8); (0xc4e30, 0xc4e38); (XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI);
              (0x5f9c00, 0x5f9c01); (0x5f9c01, 0x5f9c03)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp + -16).

Lemma exit_prefix_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (lo code tid : Z) (fin : byte) (p1 p2 : list byte) (cdt thr sec : byte) (tm1 : word)
    (o1 o2 o3 : byte) (flag dso : word),
  a0 = Z_to_bv 64 code -> tp = Z_to_bv 64 0x5fa550 -> 0 <= code < 2^64 ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 320 -> 0x800c0000 <= lo ->
  rw_cells asegs m (symaddr (Symbols.Asan.s_builtin_tls + 0x20)%Z) [C4 (Z_to_bv 64 tid)] -> 1 <= tid < 2^31 ->
  atx_ph m fin p1 p2 ->
  rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (symaddr (Symbols.Asan.s_builtin + 0x108)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___sanitizer_cov_dump))] ->
  rw_cells asegs m 0x5fa808 [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m 0x5fa828 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  ro_cells asegs m (symaddr Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE) [C1 (Z_to_bv 8 0)] ->
  ro_cells asegs m 0xbdea0 [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_asan_module_dtor)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___do_fini))] ->
  ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0xd20)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZL7preinit)); C8 (Z_to_bv 64 0xbdea0)] ->
  ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x30)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___cxa_finalize)); C8 (Z_to_bv 64 0)] ->
  ro_cells asegs m (symaddr Symbols.Asan.s___dso_handle) [C8 dso] ->
  ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0xce0)%Z) [C8 (Z_to_bv 64 (symaddr RtSymsA.sec_asan_globals)); C8 (Z_to_bv 64 (symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)))] ->
  rw_cells asegs m 0xc3f10 [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m 0xc3ec0 [C8 flag] -> bv_unsigned flag <> 0 ->
  unreg_got m ->
  ro_cells asegs m (symaddr (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE + 0x18)%Z) [C4 (Z_to_bv 64 1)] ->
  rw_cells asegs m 0xc4e30 [C8 (Z_to_bv 64 0)] ->
  ro_cells asegs m 0xc7578 [C8 (Z_to_bv 64 0x7fff8000)] ->
  rw_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL11asan_initedE) [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL17can_poison_memoryE) [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x78)%Z) [C8 (Z_to_bv 64 0xffffffffffffffff)] ->
  ro_cells asegs m (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_memset))] ->
  stk asegs m XS1_LO XS1_HI -> stk asegs m XS2_LO XS2_HI -> stk asegs m XS3_LO XS3_HI ->
  gds_at m (symaddr RtSymsA.sec_asan_globals) asan_gds ->
  rw_cells asegs m 0x5f9c00 [C1 o1] -> rw_cells asegs m 0x5f9c01 [C1 o2] -> rw_cells asegs m (symaddr Symbols.Asan.s___odr_asan_gen__length_code) [C1 o3] ->
  mem_inv asegs m ->
  evt asegs (exit_prefix_post sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr Symbols.Asan.s_exit)) fc None m (seg_rom asegs)).
Proof.
  intros until dso. intros -> -> HC ST LO LOLO TID HT ATX INCB ATA EXL LIBC COV FA GF GCX DSO GX CPL FLG FLGNZ (UG1 & UG2) RG MUX SHC AI CP
    THR RMS SC1 SC2 SC3 GDS O1 O2 O3 MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 320, bv_unsigned sp); (0x5fa808, 0x5fa80c); (0x5fa5e8, 0x5fa600); (0xc3f10, 0xc3f11);
              (0xc3ec0, 0xc3ec8); (0xc4e30, 0xc4e38); (XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI);
              (0x5f9c00, 0x5f9c01); (0x5f9c01, 0x5f9c03)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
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
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU16 in H; rename H into ST end.

  astep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (GDS1 : gds_at mm (symaddr RtSymsA.sec_asan_globals) asan_gds)
      by (apply (gds_at_agree _ m _ _ GDS); apply (agree_of_munch _ _ _ _ MU); intros xa Hxa;
          rewrite asan_gds_length in Hxa; cbn [outside]; lia) end.
  clear GDS.
  call fini_spec; [rewrite EU16; exact ST| lia| lia| exact FA| exact GF| exact GCX| exact DSO| exact GX| exact CPL| exact FLG| exact FLGNZ
        | exact (conj UG1 UG2)| exact RG| exact MUX| exact SHC| exact AI| exact CP| exact THR| exact RMS| exact SC1| exact SC2| exact SC3
        | exact GDS1| exact O1| exact O2| exact O3| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU16 in H; rename H into ST end.

  astep.
  unfold exit_prefix_post. sys_finish.
Qed.

Lemma exit_tail_spec : forall (sp code : Z) (gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  0 <= code < 2^64 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (ra' : word),
      ms' = MSsvc (mkR ra' (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 code) s1 (Z_to_bv 64 code) (Z_to_bv 64 code) a2 a3 a4 a5 a6
                       (Z_to_bv 64 94) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (symaddr (Symbols.Asan.s__Exit + 0x8)%Z)) (Z_to_bv 64 94) fc None m (seg_rom asegs))
    (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_exit + 0x6c)%Z)) (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s_exit + 0x6c)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HC MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 4 lstep. step_ecall.
  eexists. reflexivity.
Qed.
