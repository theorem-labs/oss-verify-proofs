(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_stream_done — G-W unit (plain 1.3.1 image): stream_done returns when the run ended in Z_STREAM_END
      with every counter agreeing and no compressed byte left (          ,           ).  RtLoop's [stream_done]
      returning [ROk tt]; its failing arms call abort, which this statement excludes by its premises.

    rt_run (the harness's struct, 320 bytes): pl 0, ds 8 (z_stream, 112 bytes), is 120, cbuf 232, obuf 240, ik 248,
    inf_end 256 (int), exp 264, exp_n 272, exp_off 280, efd 288 (int), ebuf 296, e_have 304, e_off 312.
    z_stream: next_in 0, avail_in 8 (uInt), total_in 16, next_out 24, avail_out 32 (uInt), total_out 40, ...
    So stream_done reads inf_end @256, ds.total_in @24, is.total_out @160, is.total_in @136, ds.total_out @48 and
    is.avail_in @128. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma unsigned_sx32_small : forall x, 0 <= x < 2 ^ 31 -> bv_unsigned (sx32 (wz x)) = x.
Proof.
  intros x Hx. unfold sx32. rewrite (unsigned_lit x) by lia.
  assert (E : bv_swrap 32 x = x).
  { unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ (Z.of_N 32 - 1)) with (2 ^ 31). change (2 ^ Z.of_N 32) with (2 ^ 32).
    rewrite Z.mod_small by lia. lia. }
  rewrite E. apply unsigned_lit. lia.
Qed.

Definition rt_stream_done_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R total inf_end dti dto iti ito iavail : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    a0 = wz R -> a1 = wz total -> bv_unsigned sp <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 24) [C8 (wz dti)] -> ro_cells psegs m (R + 48) [C8 (wz dto)] ->
    ro_cells psegs m (R + 128) [C4 (wz iavail)] -> ro_cells psegs m (R + 136) [C8 (wz iti)] ->
    ro_cells psegs m (R + 160) [C8 (wz ito)] -> ro_cells psegs m (R + 256) [C4 (wz inf_end)] ->
    0 <= total < 2 ^ 64 -> 0 <= dti < 2 ^ 64 -> 0 <= dto < 2 ^ 64 -> 0 <= iti < 2 ^ 64 -> 0 <= ito < 2 ^ 64 ->
    0 <= inf_end < 2 ^ 31 -> 0 <= iavail < 2 ^ 31 ->
    (* stream_done's checks pass *)
    inf_end <> 0 -> dti = total -> ito = total -> iti = dto -> iavail = 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ stk psegs m' lo (bv_unsigned sp))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 stream_done_entry) fc None m (seg_rom psegs)).

Theorem rt_stream_done_proof : rt_stream_done_stmt.
Proof.
  unfold rt_stream_done_stmt, stream_done_entry. intros until iavail.
  intros ST LO E0 E1 RS RH C24 C48 C128 C136 C160 C256 Rt R1 R2 R3 R4 R5 R6 K1 K2 K3 K4 K5 MI.
  subst a0 a1.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  zstep. zstep. zstep.
  zstep. if_cases KA; zify_cond KA; [rewrite unsigned_sx32_small in KA by lia; exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. if_cases KE; zify_cond KE; [rewrite unsigned_sx32_small in KE by lia; exfalso; lia|].
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
