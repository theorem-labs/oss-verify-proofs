(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bounds below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 33 of its 40 lines of code are new or changed and 272 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_iface Z_trees_iface Z_slowA_defs Z_slowA_kit2 Zg_defl_iface2A Zg_fastA_defs Zg_fastA_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Let FI := FINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me.

Definition ftcR (x4 : word) (r1 last : Z) (Y : deflate_state) (x5 x6 x7 x14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR (wz r1) (wz (sp_ + -320)) gp x4 x5 x6 x7 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172))
      (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz last) x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz SHB)
      x20 x21 (wz (dl_As L + 128)) x23 x24 (wz (dl_As L + 160)) (wz (dl_As L + 140)) x27 x28 x29 x30 x31.

Definition FKSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x5 x6 x7 x14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (ftcR (wz TP_A) FA_FBC_RA 1 Y x5 x6 x7 x14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31)
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition FKSD (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x5 x6 x7 x14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (ftcR (wz TP_A) FA_FBD_RA 0 Y x5 x6 x7 x14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31)
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.
End KIT2.
