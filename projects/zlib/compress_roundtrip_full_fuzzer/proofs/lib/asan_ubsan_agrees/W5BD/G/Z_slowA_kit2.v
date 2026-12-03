(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_kit2.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_kit2.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_kit2.v from live:BOBB/Z_slowA_kit2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateOverlay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fillw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_lm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let SI := SINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.
Local Notation s := (dl_As L).
Local Notation shr n := (wz (Z.shiftr (dl_As L + n) 3)).
Local Notation shad n := (wz (Z.shiftr (dl_As L + n) 3 + SHB)).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

(* B 1.4 (                        DEV d1): KHQ / KD2 / KLQ / KDI / KTL / KLT / KSB are the 1.4 states of the green 1.4 walks
   (fillw head_hi / f2hash / f2tail, hash, lm EDL, misc dec2 / litq / ltail, lit); the frame is SINVA with 5 junk words.
   KSA and KSC keep their 1.3.1 register shape with the 1.4 frame arity ONLY:           restates them from its dist / fbC walks.
   d2: KSA is          's        proposal 2, dist_postA's FBA branch from its green dist walk (a0 / a1 / a3 / a4 free,
   a2 = strstart, s2..s11 = shr 144 / shr 120 / SH96 / shr 112 / shr 88 / shad 184 / shr 128 / shad 172).
             DEV (          , over d11         ): KSC is the state of its tail1 walk at the             (symx from SL_TAIL):
   t0 / t1 / t2 / t3 = s / s + 96 / s + 5900 / s + 5888, s0 = SHB, s1 = s + 172, s2 / s3 = shad 172 / shad 152,
   s4 .. s10 fillRA's (shr 120 / shr 96 / shr 112 / shr 88 / shr 128 / s + 128 / shr 172), t6 = s + 168; s11 / t4 / t5 free. *)
Definition KHQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (shr 144) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (shr 172) x27)
                            F (wz SL_HASHQ) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KD2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DEC2) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KLQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_LITQ) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KDI (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DIST) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KTL (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (fillRA L sp_ gp (wz TP_A) x5 x6 x7 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 (wz (s + 168)))
                            F (wz SL_TAIL) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KLT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) x21 x22 x23 x24 (wz (s + 128)) x26 x27
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_LTAIL) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KSB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 (shad 96) x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) (shad 164) (shr 112) (shr 88) (shad 184)
                                 (wz (s + 128)) (shr 96) (shad 176) (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_FBB) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KSA (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17 (shr 144) (shr 120) SH96 (shr 112) (shr 88)
                                    (shad 184) (shr 128) (shad 172))
                            F (wz SL_FBA) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition KSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x14 x15 x16 x17 x27 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k Y m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz SL_FBC_RA) (wz (sp_ + -368)) gp (wz TP_A)
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz SHB) (wz (s + 172))
                                 (wz s) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) x14 x15 x16 x17
                                 (shad 172) (shad 152) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (wz (s + 128)) (shr 172) x27
                                 (wz (s + 5888)) x29 x30 (wz (s + 168)))
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.
End KIT2.
Arguments KHQ : clear implicits.
Arguments KD2 : clear implicits.
Arguments KLQ : clear implicits.
Arguments KDI : clear implicits.
Arguments KTL : clear implicits.
Arguments KLT : clear implicits.
Arguments KSB : clear implicits.
Arguments KSA : clear implicits.
Arguments KSC : clear implicits.
