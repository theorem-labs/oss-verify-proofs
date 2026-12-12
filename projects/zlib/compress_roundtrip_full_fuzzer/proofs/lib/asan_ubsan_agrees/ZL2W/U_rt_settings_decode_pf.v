(** * ZL2W.U_rt_settings_decode_pf — the proof of U_rt_settings_decode's frozen statement (plain 1.3.1 image),
      by cases on how many of the six settings bytes are there (U_rt_sd_c0 .. c6). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.U_rt_settings_decode asan_ubsan_agrees.ZL2W.U_rt_sd_kit asan_ubsan_agrees.ZL2W.U_rt_sd_c0 asan_ubsan_agrees.ZL2W.U_rt_sd_c1 asan_ubsan_agrees.ZL2W.U_rt_sd_c2 asan_ubsan_agrees.ZL2W.U_rt_sd_c3
  asan_ubsan_agrees.ZL2W.U_rt_sd_c4 asan_ubsan_agrees.ZL2W.U_rt_sd_c5 asan_ubsan_agrees.ZL2W.U_rt_sd_c6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_run_init.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Theorem rt_settings_decode_proof_h : rt_settings_decode_stmt.
Proof.
  unfold rt_settings_decode_stmt. intros until junk. intros EA0 EA1 CUR DAT LEN.
  assert (Hle : (length bs <= 6)%nat) by (rewrite LEN; lia).
  destruct (ex_intro (fun k => length bs = k) (length bs) eq_refl) as [k Ek].
  destruct k as [|[|[|[|[|[|[|k]]]]]]].
  - exact (sd_c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exact (sd_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exact (sd_c2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exact (sd_c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exact (sd_c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exact (sd_c5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exact (sd_c6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek EA0 EA1 CUR DAT LEN).
  - exfalso. lia.
Qed.
