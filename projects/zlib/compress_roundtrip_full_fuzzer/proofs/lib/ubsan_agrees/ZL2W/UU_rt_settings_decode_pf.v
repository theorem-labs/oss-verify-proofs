(** * ZL2W.UU_rt_settings_decode_pf — the proof of UU_rt_settings_decode's frozen statement (UBSan 1.3.1 image,
      rt_settings_decode at        ). Proved by cases on the byte count. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU UU_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require U_rt_settings_decode UU_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Zl14B.compress_roundtrip_full_fuzzer_repro_ubsan.rt_settings_decode Require Import UU_rt_sd_kit
  UU_rt_sd_c0 UU_rt_sd_c1 UU_rt_sd_c2 UU_rt_sd_c3 UU_rt_sd_c4 UU_rt_sd_c5 UU_rt_sd_c6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem rtu_settings_decode_proof_h : rtu_settings_decode_stmt.
Proof.
  unfold rtu_settings_decode_stmt. intros until junk.
  intros ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI.
  assert (Hle : (length bs <= 6)%nat) by (rewrite LEN; lia).
  destruct (ex_intro (fun k => length bs = k) (length bs) eq_refl) as [k Ek].
  destruct k as [|[|[|[|[|[|[|k]]]]]]].
  - exact (sdu_c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exact (sdu_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exact (sdu_c2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exact (sdu_c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exact (sdu_c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exact (sdu_c5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exact (sdu_c6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO EA0 EA1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI).
  - exfalso. lia.
Qed.
