(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZG_dview ZGp_drep ZA_kit ZAp_env Zp_dimgA ZGp_dkit Zp_defl_iface Zp_trees_iface Zp_slowA_defs Zp_slowA_kit2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zgp_defl_iface2A Zgp_fastA_defs Zgp_fastA_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_FBC_X : Z := 0x90e60.
Definition FA_FBD_X : Z := 0x9102c.

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (jf : list byte).
Let FI := FINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jf.

Definition ftcR (x4 : word) (r1 last : Z) (Y : deflate_state) (x5 x6 x7 x9 x14 x15 x16 x18 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR (wz r1) (wz (sp_ + -320)) gp x4 x5 x6 x7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152))
      (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz last) x14 x15 x16 (wz (dl_As L + 5888)) x18 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (SH160r L)
      x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB) x28 x29 x30 x31.

Definition FKSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x5 x6 x7 x9 x14 x15 x16 x18 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (ftcR (wz TP_A) (if 0 <=? ds_block_start Y then FA_FBC_RA1 else FA_FBC_RA2) 1 Y x5 x6 x7 x9 x14 x15 x16 x18 x28 x29 x30 x31)
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition FKSD (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x5 x6 x7 x9 x14 x15 x16 x18 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (ftcR (wz TP_A) (if 0 <=? ds_block_start Y then FA_FBD_RA1 else FA_FBD_RA2) 0 Y x5 x6 x7 x9 x14 x15 x16 x18 x28 x29 x30 x31)
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs))) c ->
    rz asegs c T.
End KIT2.
