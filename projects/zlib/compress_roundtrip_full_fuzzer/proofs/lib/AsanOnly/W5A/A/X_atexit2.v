(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/X_atexit2.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta e2e7b0008f1a3e24535ddd7c18c7d97a *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Lemma funcs_on_exit_spec2 : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (lo : Z) (k : atx_phase) (fin : byte) (p1 p2 : list byte) (f1 g1 : word)
    (cdt thr sec : byte) (tm1 : word),
  stk asegs m lo (bv_unsigned sp) ->
  rw_cells asegs m ATX (atexit_cells fin p1 p2 (atx_slot k) BUILTIN 0 E_CALL) ->
  rw_cells asegs m ATX_F1 [C8 f1] -> rw_cells asegs m ATX_A1 [C8 g1] -> (k = AXP2 -> f1 = Z_to_bv 64 E_CALL /\ g1 = Z_to_bv 64 E_GUARD) ->
  rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m ATX_A0 [C8 (Z_to_bv 64 HND)] ->
  rw_cells asegs m 0x5fa828 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  ro_cells asegs m (symaddr Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE) [C1 (Z_to_bv 8 0)] ->
  mem_inv asegs m ->
  lo <= bv_unsigned sp - 48 -> 0x5fc000 <= lo ->
  evt asegs (funcs_on_exit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo p1 p2 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr Symbols.Asan.s___funcs_on_exit)) fc None m (seg_rom asegs)).
Proof.
  intros until tm1. intros ST HT HF HA HK HI ATA LIBC COV MI LO LOLO.
  unfold atexit_cells, ATX, BUILTIN, E_CALL in HT. unfold ATX_F1 in HF. unfold ATX_A1 in HA. unfold ATX_A0, HND in ATA.
  unfold IN_CB in HI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (0x5fa5e8, 0x5fa600)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  destruct k; cbn [atx_slot] in HT.
  -
    clear HK.
    carve_frame 48%nat ST.
    xsteps_to (symaddr (Symbols.Asan.s___funcs_on_exit + 0x7c)%Z)%Z.

    xstep. xsteps_to (symaddr (Symbols.Asan.s___funcs_on_exit + 0xc4)%Z)%Z.
    release_frame FR ST (bv_unsigned sp).

    xstep. xsteps_to (symaddr (Symbols.Asan.s___unlock + 0x8)%Z)%Z. xstep.
    unfold funcs_on_exit_post, atexit_cells. sys_finish.
  -
    destruct (HK eq_refl) as [-> ->]. unfold E_CALL in HF. unfold E_GUARD in HA.
    carve_frame 48%nat ST.
    xsteps_to (symaddr (Symbols.Asan.s___funcs_on_exit + 0x7c)%Z)%Z.

    xstep. xsteps_to (symaddr (Symbols.Asan.s___funcs_on_exit + 0x80)%Z)%Z.

    xsteps_to (symaddr (Symbols.Asan.s___funcs_on_exit + 0x7c)%Z)%Z.

    xstep. xsteps_to (symaddr (Symbols.Asan.s___funcs_on_exit + 0xc4)%Z)%Z.
    release_frame FR ST (bv_unsigned sp).
    xstep. xsteps_to (symaddr (Symbols.Asan.s___unlock + 0x8)%Z)%Z. xstep.
    unfold funcs_on_exit_post, atexit_cells. sys_finish.
Qed.
