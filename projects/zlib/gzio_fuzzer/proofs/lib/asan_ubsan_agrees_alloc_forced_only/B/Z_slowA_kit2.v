(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_slow_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 104 of its 132 lines of code are new or changed and 161 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_slowA_kit2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Z_trees_iface Z_slowA_defs Z_slowA_kit Z_slowA_fillw Z_slowA_hash Z_slowA_lm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition bufvA (L : dlay) (Y : deflate_state) : Z := match fb_buf Y with Some off => dl_Aw L + off | None => 0 end.

Lemma sub_guard : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.

Lemma sub_guard_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.

Lemma sub_guardB : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (Z.land bs 18446744073709551615) 9223372036854775808)
  = Z.b2z (Z.lxor (Z.land (ss + - Z.land bs 18446744073709551615) 18446744073709551615) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2^64) with 18446744073709551616.
  replace (ss + - (bs mod 18446744073709551616)) with (ss - bs mod 18446744073709551616) by lia. apply sub_guard; lia.
Qed.
Lemma sub_guardB_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss + - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. replace (ss + - bs) with (ss - bs) by lia. apply sub_guard_pos; lia.
Qed.

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let SI := SINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.
Local Notation s := (dl_As L).
Local Notation shr n := (wz (Z.shiftr (dl_As L + n) 3)).
Local Notation shad n := (wz (Z.shiftr (dl_As L + n) 3 + SHB)).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Definition KHQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (shr 144) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (shr 172) x27)
                            F (wz SL_HASHQ) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KD2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DEC2) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KLQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_LITQ) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KDI (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DIST) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KTL (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (fillRA L sp_ gp (wz TP_A) x5 x6 x7 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 (wz (s + 168)))
                            F (wz SL_TAIL) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KLT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) x21 x22 x23 x24 (wz (s + 128)) x26 x27
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_LTAIL) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 (shad 96) x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) (shad 164) (shr 112) (shr 88) (shad 184)
                                 (wz (s + 128)) (shr 96) (shad 176) (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_FBB) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSA (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17 (shr 144) (shr 120) SH96 (shr 112) (shr 88)
                                    (shad 184) (shr 128) (shad 172))
                            F (wz SL_FBA) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x14 x15 x16 x17 x27 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k Y m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz SL_FBC_RA) (wz (sp_ + -368)) gp (wz TP_A)
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz SHB) (wz (s + 172))
                                 (wz s) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) x14 x15 x16 x17
                                 (shad 172) (shad 152) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (wz (s + 128)) (shr 172) x27
                                 (wz (s + 5888)) x29 x30 (wz (s + 168)))
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.
End KIT2.
