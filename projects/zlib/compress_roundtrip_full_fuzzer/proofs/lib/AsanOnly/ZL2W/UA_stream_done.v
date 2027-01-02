(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_stream_done — G-W unit (ASan 1.3.1 image): stream_done(r, total) at        , 68 instructions
      (          ,           ).  As U_stream_done, with each of the six field loads checked against its shadow
      granule (the 4-byte ones through ASan's partial-granule test); a poisoned granule calls a report function.
      The premise [zshR psegs m R 40] says all 320 bytes of rt_run are unpoisoned.  No memory is touched outside
      the 16-byte frame. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_stream_done Asan.ZL2W.UA_run_end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzR psegs ].

(** step a branch whose taken arm is excluded (a poisoned granule, a failed check) *)
Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (rewrite U_stream_done.unsigned_sx32_small in K by lia; exfalso; lia)
          | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

Definition rta_stream_done_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R total inf_end dti dto iti ito iavail : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rta_shadow_dyn + 8 <= lo ->
    a0 = wz R -> a1 = wz total -> 0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    UA_run_end.rta_shadow_cells m -> zshR psegs m R 40 -> shad R + 40 <= lo ->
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
          F (wz rta_stream_done_entry) fc None m (seg_rom psegs)).

Theorem rta_stream_done_proof : rta_stream_done_stmt.
Proof.
  unfold rta_stream_done_stmt, rta_stream_done_entry. intros until iavail.
  intros ST LO LOG E0 E1 RS RH RA [G1 G2] ZS SHL C24 C48 C128 C136 C160 C256 DS Rt R1 R2 R3 R4 R5 R6 K1 K2 K3 K4 K5 MI.
  subst a0 a1. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold zshR, shad, SHB in ZS, SHL. cbn [repeat] in ZS.
  carve_frame 16%nat ST.
  zstep. zstep.
  match goal with H : bytes_at psegs ?mm (R / 8 + 2147450880) _ |- _ =>
    change (zshR psegs mm R 40) in H end.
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
