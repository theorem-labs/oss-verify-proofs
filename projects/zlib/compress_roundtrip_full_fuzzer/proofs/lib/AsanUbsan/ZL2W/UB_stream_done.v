(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_stream_done — G-W unit (both image): stream_done(r, total) at        , 71 instructions (          ,
                ).  As UA_stream_done (each field load checked against its shadow granule), plus UBSan's alignment
      check of [r] ([unimp]).  The premise [zshR psegs m R 40] says all 320 bytes of rt_run are unpoisoned.  No memory
      is touched outside the 16-byte frame. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_stream_done Core.ZL2W.UU_rt_cur
  AsanUbsan.ZL2W.UB_rt_cur.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (rewrite U_stream_done.unsigned_sx32_small in K by lia; exfalso; lia)
          | (rewrite UU_rt_cur.land7_mod8 in K by lia; exfalso; lia)
          | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

Definition rtb_stream_done_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R total inf_end dti dto iti ito iavail : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz R -> a1 = wz total -> 0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    UB_rt_cur.rtb_shadow_cells m -> zshR psegs m R 40 -> shad R + 40 <= lo ->
    ro_cells psegs m (R + 24) [C8 (wz dti)] -> ro_cells psegs m (R + 48) [C8 (wz dto)] ->
    ro_cells psegs m (R + 128) [C4 (wz iavail)] -> ro_cells psegs m (R + 136) [C8 (wz iti)] ->
    ro_cells psegs m (R + 160) [C8 (wz ito)] -> ro_cells psegs m (R + 256) [C4 (wz inf_end)] ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) ->
    0 <= total < 2 ^ 64 -> 0 <= dti < 2 ^ 64 -> 0 <= dto < 2 ^ 64 -> 0 <= iti < 2 ^ 64 -> 0 <= ito < 2 ^ 64 ->
    0 <= inf_end < 2 ^ 31 -> 0 <= iavail < 2 ^ 31 ->
    inf_end <> 0 -> dti = total -> ito = total -> iti = dto -> iavail = 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ stk psegs m' lo (bv_unsigned sp))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_stream_done_entry) fc None m (seg_rom psegs)).

Theorem rtb_stream_done_proof : rtb_stream_done_stmt.
Proof.
  unfold rtb_stream_done_stmt, rtb_stream_done_entry. intros until iavail.
  intros ST LO LOG E0 E1 RS RH RA [G1 G2] ZS SHL C24 C48 C128 C136 C160 C256 DS Rt R1 R2 R3 R4 R5 R6 K1 K2 K3 K4 K5 MI.
  subst a0 a1. unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold zshR, shad, SHB in ZS, SHL. cbn [repeat] in ZS.
  carve_frame 16%nat ST.
  zstep. zstep. zstep. bad_br.
  do 7 zstep. bad_br.
  zstep. bad_br.
  do 4 zstep. bad_br. zstep. bad_br.
  do 4 zstep. bad_br. zstep. bad_br.
  do 4 zstep. bad_br.
  do 4 zstep. bad_br.
  do 2 zstep. bad_br.
  do 4 zstep. bad_br.
  zstep. bad_br.
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
