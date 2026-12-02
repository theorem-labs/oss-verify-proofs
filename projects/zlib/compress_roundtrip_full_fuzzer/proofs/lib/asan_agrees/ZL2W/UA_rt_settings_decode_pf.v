(** * ZL2W.UA_rt_settings_decode_pf — the proof of UA_rt_settings_decode's frozen statement (ASan 1.3.1 image),
      by cases on how many of the six settings bytes are there (UA_rt_sd_c0 .. c6).
    r2 (          ,           ; g-residue        s5): the cases now take the plan's placement as a disjunction (the
    kit's rta_sd_case r2), so this file proves UA_rt_settings_decodeF's variant first (rta_settings_decode_proofF,
    for the ASan fake arm) and the frozen statement from it (rta_settings_decode_proof_h, the same name as r1). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA2 UA_rt_settings_decode UA_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import UA_rt_settings_decodeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import UA_rt_sd_c0 UA_rt_sd_c1 UA_rt_sd_c2 UA_rt_sd_c3
  UA_rt_sd_c4 UA_rt_sd_c5 UA_rt_sd_c6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem rta_settings_decode_proofF : rta_settings_decode_stmtF.
Proof.
  unfold rta_settings_decode_stmtF. intros until junk. intros ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN.
  assert (Hle : (length bs <= 6)%nat) by (rewrite LEN; lia).
  destruct (ex_intro (fun k => length bs = k) (length bs) eq_refl) as [k Ek].
  destruct k as [|[|[|[|[|[|[|k]]]]]]].
  - exact (sda_c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exact (sda_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exact (sda_c2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exact (sda_c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exact (sda_c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exact (sda_c5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exact (sda_c6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek ST LO LOG EA0 EA1 C0 CA CH S0 SH CUR DAT LEN).
  - exfalso. lia.
Qed.

Theorem rta_settings_decode_proof_h : rta_settings_decode_stmt.
Proof. exact (rta_settings_decode_frozen_of_F rta_settings_decode_proofF). Qed.
