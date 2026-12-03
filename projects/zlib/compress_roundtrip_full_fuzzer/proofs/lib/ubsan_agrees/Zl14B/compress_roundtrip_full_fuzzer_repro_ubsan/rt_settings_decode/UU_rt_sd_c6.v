(** * UU_rt_sd_c6 -- rt_settings_decode (UBSan plain image), the case of 0 bytes read *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU UU_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require U_rt_settings_decode UU_rt_cur U_run_init UU_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Zl14B.compress_roundtrip_full_fuzzer_repro_ubsan.rt_settings_decode Require Import UU_rt_sd_kit UU_rt_sd_c6d UU_rt_sd_c6f0 UU_rt_sd_c6f1 UU_rt_sd_c6f2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma sdu_c6 : rtu_sd_case 6.
Proof.
  unfold rtu_sd_case. intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk.
  assert (HB : exists b2, nth_error bs 2 = Some b2)
    by (destruct bs as [|? [|? [|b2 ?]]]; cbn [length] in Hk; try lia; exists b2; reflexivity).
  destruct HB as [b2 HB].
  assert (C3 : bv_unsigned b2 mod 3 = 0 \/ bv_unsigned b2 mod 3 = 1 \/ bv_unsigned b2 mod 3 = 2)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b2) 3); lia).
  destruct C3 as [HC|[HC|HC]].
  - refine (sdu_c6f0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
  - refine (sdu_c6f1 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
  - refine (sdu_c6f2 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
Qed.
