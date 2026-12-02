(* r2 (pc-inflate           ,           s3): the cases now take the plan's placement as a disjunction (the kit's widened rtb_sd_case), so this file proves UB_rt_settings_decodeF's variant first and the frozen statement from it, under its old name *)
(** * ZL2W.UB_rt_settings_decode_pf — the proof of UB_rt_settings_decode's frozen statement (ASan + UBSan 1.3.1 image),
      by cases on how many of the six settings bytes are there (UB_rt_sd_c0 .. c6). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode UB_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_settings_decodeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c0 UB_rt_sd_c1 UB_rt_sd_c2 UB_rt_sd_c3
  UB_rt_sd_c4 UB_rt_sd_c5 UB_rt_sd_c6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem rtb_settings_decode_proofF : rtb_settings_decode_stmtF.
Proof.
  unfold rtb_settings_decode_stmtF. intros until junk. intros ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN.
  assert (Hle : (length bs <= 6)%nat) by (rewrite LEN; lia).
  destruct (ex_intro (fun k => length bs = k) (length bs) eq_refl) as [k Ek].
  destruct k as [|[|[|[|[|[|[|k]]]]]]].
  - exact (sdb_c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exact (sdb_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exact (sdb_c2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exact (sdb_c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exact (sdb_c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exact (sdb_c5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exact (sdb_c6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN).
  - exfalso. lia.
Qed.

Theorem rtb_settings_decode_proof_h : rtb_settings_decode_stmt.
Proof. exact (rtb_settings_decode_frozen_of_F rtb_settings_decode_proofF). Qed.
