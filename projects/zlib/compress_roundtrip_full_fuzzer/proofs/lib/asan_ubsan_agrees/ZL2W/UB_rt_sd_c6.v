(** * ZL2W.UB_rt_sd_c6 — both-image rt_settings_decode, the case of six bytes (n >= 6) read *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode UB_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_settings_decode UB_rt_cur UU_rt_cur U_run_init UB_rt_piece
  UU_rt_piece UA_rt_piece.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6d.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6f0 UB_rt_sd_c6f1 UB_rt_sd_c6f2.

Lemma sdb_c6 : rtb_sd_case 6.
Proof.
  unfold rtb_sd_case. intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk.
  assert (HB : exists b2, nth_error bs 2 = Some b2)
    by (destruct bs as [|? [|? [|b2 ?]]]; cbn [length] in Hk; try lia; exists b2; reflexivity).
  destruct HB as [b2 HB].
  assert (C3 : bv_unsigned b2 mod 3 = 0 \/ bv_unsigned b2 mod 3 = 1 \/ bv_unsigned b2 mod 3 = 2)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b2) 3); lia).
  destruct C3 as [HC|[HC|HC]].
  - refine (sdb_c6f0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
  - refine (sdb_c6f1 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
  - refine (sdb_c6f2 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
Qed.
