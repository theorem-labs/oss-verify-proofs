(* rb14-reloc c6r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_rt_sd_c6 — plain rt_settings_decode, the case of six bytes (n >= 6) read.  Cure (          ,
                ,           s3): the one-file proof took 1,125-1,150 s, over the 900 s lane cap, so it is split at
      its case split, the format byte b2 mod 3: U_rt_sd_c6f0 .. c6f2 each walk one format (U_rt_sd_c6d states the
      case with the format fixed), and this file dispatches on b2 mod 3.  Same lemma name and statement as before. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Arr asan_agrees.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.ZL2W.RtImage plain_halts.ZL2W.U_rt_settings_decode plain_halts.ZL2W.U_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W Require Import U_rt_sd_c6d U_rt_sd_c6f0 U_rt_sd_c6f1 U_rt_sd_c6f2.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma sd_c6 : rt_sd_case 6.
Proof.
  unfold rt_sd_case. intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C S p n bs junk Hk.
  assert (HB : exists b2, nth_error bs 2 = Some b2)
    by (destruct bs as [|? [|? [|b2 ?]]]; cbn [length] in Hk; try lia; exists b2; reflexivity).
  destruct HB as [b2 HB].
  assert (C3 : bv_unsigned b2 mod 3 = 0 \/ bv_unsigned b2 mod 3 = 1 \/ bv_unsigned b2 mod 3 = 2)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b2) 3); lia).
  destruct C3 as [HC|[HC|HC]].
  - refine (sd_c6f0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
  - refine (sd_c6f1 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
  - refine (sd_c6f2 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C S p n bs junk Hk _). intros b Hb. rewrite HB in Hb. injection Hb as <-. exact HC.
Qed.
