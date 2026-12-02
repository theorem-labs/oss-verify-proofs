(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 52 of its 58 lines of code are new or changed and 273 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_slowA_kit2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Z_trees_iface Z_slowA_defs Z_slowA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition SL_FBB : Z := 0x978dc.
Definition SL_FBA : Z := 0x97d84.

Definition bufvA (L : dlay) (Y : deflate_state) : Z := match fb_buf Y with Some off => dl_Aw L + off | None => 0 end.

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let SI := SINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.

Definition KSB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x7 x14 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (dl_As L + 5888)) (wz (sp_ + -368)) gp (wz TP_A) (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
                                 (wz (ds_sym_next X)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (ds_sym_end X)) (wz (Z.shiftr (dl_As L) 3)) x14 (wz (dl_As L + 5904))
                                 (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
                                 (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                                 x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3)) x28
                                 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                            F (wz SL_FBB) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KSA (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x6 x7 x11 x13 x14 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j16 j24 j32 (wz (Z.shiftr (dl_As L + 96) 3)) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (dl_As L + 5888)) (wz (sp_ + -368)) gp (wz TP_A) (wz (dl_As L + 164)) x6 x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
                                 (wz 0) x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) x13 x14 (wz (ds_strstart X))
                                 (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
                                 (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                                 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3)) x28
                                 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                            F (wz SL_FBA) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x14 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k Y m j16 j24 j32 (wz (Z.shiftr (dl_As L + 96) 3)) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (if 0 <=? ds_block_start Y then SL_FBC_RA1 else SL_FBC_RA2)) (wz (sp_ + -368)) gp (wz TP_A)
                                 (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (dl_As L + 168)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172))
                                 (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) x14 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))
                                 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152))
                                 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB)
                                 (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 140) 3))
                                 x28 x29 x30 x31)
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs))) c ->
    rz asegs c T.
End KIT2.
