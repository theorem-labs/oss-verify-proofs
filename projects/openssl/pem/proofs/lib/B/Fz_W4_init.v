(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.openssl.pem.lib.Lib Require Import ImageA Tac.
From OSSVerify.Proofs.openssl.pem.lib.P Require Import Th_kit Fz_T_kit.
From OSSVerify.Proofs.openssl.pem.lib.A Require Import Shadow.
From OSSVerify.Proofs.openssl.pem.lib Require Import B.Layout B.RT_iface B.D_defs B.D_kit B.D_agree B.R_cache_defs B.Fz_kit B.I_ut B.Fz_chk B.Fz_fkit B.Fz_W4_kit B.Fz_W4_defs A.Fz_ukit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation z64 := (Z_to_bv 64 0) (only parsing).

(* [comment removed for export] *)
Definition W4_decode_init_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C lo : Z) (num ln fl : word) (ed : list byte),
    a0 = Z_to_bv 64 C -> 0 < C -> C mod 8 = 0 -> C + 92 <= lo ->
    (C + 92 <= 0x10000 \/ 0xbf8000 <= C) -> (C + 92 <= 0x7fff8000 \/ 0x10007fff8000 <= C) ->
    rw_cells bsegs m C (ectx_cells num ed ln fl) -> length ed = 80%nat -> acc bsegs m C 92 ->
    img_untouched m -> ro_cells bsegs m g_shadow_memory_dynamic_address [C8 (Z_to_bv 64 SHB)] ->
    stk bsegs m lo (bv_unsigned sp) -> 0x10007fff8000 <= lo -> lo <= bv_unsigned sp - 16 -> bv_unsigned sp <= 2 ^ 47 ->
    mem_inv bsegs m ->
    evt bsegs (fun ms' => exists (a0' a1' a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom bsegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 4); (C + 84, C + 92)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ stk bsegs m' lo (bv_unsigned sp)
                 /\ rw_cells bsegs m' C (ectx_cells z64 ed z64 z64))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 e_EVP_DecodeInit) fc None m (seg_rom bsegs)).

Theorem W4_decode_init_proof : W4_decode_init_stmt.
Proof.
  unfold W4_decode_init_stmt, ectx_cells, g_shadow_memory_dynamic_address, SHB, e_EVP_DecodeInit.
  intros until ed. intros -> C0 CAL CLO CIM CSH CTX LED ACC UT SHC ST LO0 LO HTOP MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 4); (C + 84, C + 92)]%Z m) as MU. pose proof (wmono_refl bsegs m) as WM.
  lazymatch type of MU with munch ?W _ _ => assert (HWU : ut_fp W) by ut_fp_lia; assert (HWS : sh_fp W) by sh_fp_lia end.
  th_frame 16%nat [8; 8]%nat ST.
  do 4 zstep.
  zstep. ubs_if. zstep. zstep. ubs_if.                                                   (* [comment removed for export] *)
  (* [comment removed for export] *)
  do 3 zstep. do 3 zstep. zstep. th_if_lit. zstep.
  (* [comment removed for export] *)
  do 4 zstep. zstep. th_if_lit. zstep.
  (* [comment removed for export] *)
  zstep. chk_pass ACC (C + 88) 4 0x332554 11 12. zstep.
  do 3 zstep. th_release FR (bv_unsigned sp). zstep. finish.
Qed.
