(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_slowA_kit2.v md5                                  *)
(* w5a-carry (            ): A/Z_slowA_kit2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta eba5bdfe76317ba6edc80931d7df805b *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition SL_FBB : Z := 0x9358c.
Definition SL_FBA : Z := 0x93a34.

Definition bufvA (L : dlay) (Y : deflate_state) : Z := match fb_buf Y with Some off => dl_Aw L + off | None => 0 end.

Section KIT2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let SI := SINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.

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
    realizes asegs c T.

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
    realizes asegs c T.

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
    realizes asegs c T.
End KIT2.
Arguments KSB : clear implicits. Arguments KSB {ALLOC}.
Arguments KSA : clear implicits. Arguments KSA {ALLOC}.
Arguments KSC : clear implicits. Arguments KSC {ALLOC}.
