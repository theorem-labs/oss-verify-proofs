(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/X_unreg.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta b9fb1215ef28b16b9a70a579357f9bed *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_unregi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_unregl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_psglob.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Ltac showpc := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.

Definition unreg_got (m : mem) : Prop :=
  ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x40)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE))]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x50)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE)); C8 (Z_to_bv 64 0xc7578);
                               C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemBegE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemEndE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE));
                               C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE))].

Definition unreg_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 240, bv_unsigned sp); (0xc4e30, 0xc4e38);
              (XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI); (0x5f9c00, 0x5f9c01); (0x5f9c01, 0x5f9c03)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp).

Lemma unreg_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (lo : Z) (o1 o2 o3 : byte),
  a0 = Z_to_bv 64 (symaddr RtSymsA.sec_asan_globals) -> a1 = Z_to_bv 64 63 ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 240 -> 0x800c0000 <= lo ->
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
  evt asegs (unreg_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr Symbols.Asan.s___asan_unregister_globals)) fc None m (seg_rom asegs)).
Proof.
  intros until o3. intros -> -> ST LO LOLO (G1 & G2) RG MUX SHC AI CP THR RMS SC1 SC2 SC3 GDS O1 O2 O3 MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 240, bv_unsigned sp); (0xc4e30, 0xc4e38);
              (XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI); (0x5f9c00, 0x5f9c01); (0x5f9c01, 0x5f9c03)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 176%nat ST.
  xsteps_to (symaddr (Symbols.Asan.s___asan_unregister_globals + 0xa8)%Z)%Z.
  amo_step. showpc. xstep. showpc. amo_step. showpc. xstep. showpc. xstep. showpc.
  xsteps_to (symaddr (Symbols.Asan.s___asan_unregister_globals + 0x1bc)%Z)%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (GDS1 : gds_at mm (symaddr RtSymsA.sec_asan_globals) asan_gds)
      by (apply (gds_at_agree _ m _ _ GDS); apply (agree_of_munch _ _ _ _ MU); intros xa Hxa;
          rewrite asan_gds_length in Hxa; cbn [outside]; lia) end.
  clear GDS.
  call (unreg_loop asan_gds 63); [exact asan_gds_ok| reflexivity| lia| exact GDS1| exact AI| exact CP| exact RG| exact SHC| exact THR
        | exact RMS| exact SC1| exact SC2| exact SC3| exact O1| exact O2| exact O3| assumption|].
  xsteps_to (symaddr Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh)%Z.
  assert (EU176 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -176)) = bv_unsigned sp + -176) by (apply unsigned_lit; lia).
  lazymatch goal with H : stk asegs ?mm 2147548244 2147551190 |- _ => rename H into SCX2 end.
  call psglob_spec; [reflexivity| reflexivity| reflexivity| rewrite EU176; exact ST| lia| lia| exact G2| exact RMS| exact SHC| exact THR
        | exact SCX2| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -176))) |- _ => rewrite EU176 in H; rename H into ST end.
  xsteps_to (symaddr (Symbols.Asan.s___asan_unregister_globals + 0x418)%Z)%Z.
  amo_step. xstep. amo_step. xstep. xstep. xstep.
  xsteps_to (symaddr (Symbols.Asan.s___asan_unregister_globals + 0x4cc)%Z)%Z.
  release_frame FR ST (bv_unsigned sp).
  xstep.
  unfold unreg_post. sys_finish.
Qed.

