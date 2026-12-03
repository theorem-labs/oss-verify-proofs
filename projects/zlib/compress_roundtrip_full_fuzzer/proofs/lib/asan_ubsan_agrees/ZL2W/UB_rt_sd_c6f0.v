(** * ZL2W.UB_rt_sd_c6f0 — the c6 case of rt_settings_decode when b2 mod 3 = 0: the join of its 8 window residues (UB_rt_sd_c6z0 .. z7;            speed-up) *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6d UB_rt_sd_c6w.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6z0 UB_rt_sd_c6z1 UB_rt_sd_c6z2 UB_rt_sd_c6z3 UB_rt_sd_c6z4 UB_rt_sd_c6z5 UB_rt_sd_c6z6 UB_rt_sd_c6z7.
Lemma sdb_c6f0 : rtb_sd_case6f 0.
Proof.
  apply (c6f_of_w 0 8); [lia|]. intros wk Hw.
  assert (E : wk = 0 \/ wk = 1 \/ wk = 2 \/ wk = 3 \/ wk = 4 \/ wk = 5 \/ wk = 6 \/ wk = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst wk; [ exact sdb_c6z0 | exact sdb_c6z1 | exact sdb_c6z2 | exact sdb_c6z3 | exact sdb_c6z4 | exact sdb_c6z5 | exact sdb_c6z6 | exact sdb_c6z7 ].
Qed.
