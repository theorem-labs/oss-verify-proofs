(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZAp_env Zp_dimgA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zp_defl_iface Zp_trees_iface Zp_slowA_defs Zp_slowA_kit2 Zgp_defl_iface2A Zgp_defl_iface3A Zgp_huffA_defs Zgp_huffA_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let FI := HINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.

Definition htcR (x4 : word) (r1 last : Z) (Y : deflate_state) (x5 x6 x7 x14 x15 x16 x17 x19 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz r1) (wz (sp_ + -208)) gp x4 x5 x6 x7 (wz s) (wz (s + 172))
      (wz s) (wz (bufvA L Y)) (wz (fb_len Y)) (wz last) x14 x15 x16 x17 (wz SHB)
      x19 (wz (Z.shiftr (s + 5900) 3 + SHB)) (wz (s + 5900)) (wz (s + 180)) (wz (Z.shiftr (s + 180) 3 + SHB)) (wz (s + 5888)) (wz (s + 5904)) x26
      (wz (Z.shiftr (s + 172) 3 + SHB)) x28 x29 x30 x31.

Definition HKFB (T : TSet) (Σc : rts RT) (k : Z) (r1 last : Z) (x19 : word) (Y : deflate_state) : Prop :=
  forall (x5 x6 x7 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (htcR (wz TP_A) r1 last Y x5 x6 x7 x14 x15 x16 x17 x19 x26 x28 x29 x30 x31) F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition HKSAf (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (htcR (wz TP_A) HA_FBA_RA 0 Y x5 x6 x7 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 5888) 3 + SHB)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x28 x29 x30 x31)
                        F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.
Definition HKSB (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop := HKFB T Σc k HA_FBB_RA 1 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) Y.
Definition HKSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop := HKFB T Σc k HA_FBC_RA 0 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) Y.
End KIT2.
