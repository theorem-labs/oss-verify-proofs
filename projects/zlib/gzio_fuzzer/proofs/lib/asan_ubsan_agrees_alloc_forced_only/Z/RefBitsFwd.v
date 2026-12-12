(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBitsFwd.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefBitsFwd () := KReplay.lz_vm "##02I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C!t9p6ZIface3arrI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!t_s!ur0<set_bi_valid!t6q9SendModel4upd4!t'q5ZProg3blk!vU29Datatypes6option00!yQ~5cstrm00K!x&;1K!zv~!zv11".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma upd4_set_pending : forall s A P B V v, set_pending (upd4 s A P B V) v = upd4 s A v B V.
Proof. intros. reflexivity. Qed.
Lemma upd4_set_bi_buf : forall s A P B V v, set_bi_buf (upd4 s A P B V) v = upd4 s A P v V.
Proof. intros. reflexivity. Qed.
Lemma upd4_set_bi_valid : forall s A P B V v, set_bi_valid (upd4 s A P B V) v = upd4 s A P B v.
Proof. ltac2:(KReplay.run1z (kr_t_RefBitsFwd ()) [] "##Aop%1p'2g0000S10g001[S11g0034S12Q!s%,0g003R!s-&lg005TS13f0f5f4f3f2O5f1O2Q!s9-1O5O3f5!sd$1Q!ss0!s%81!s+'!sSG!s%;1!s%4!sA2!s2+!sn?g0071S14g008IS15Q14O1Q!s-:g008kg00:NQ10Q13g00:hfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6!wU'f1f0Orp+029p+028p+027p+025O5O2i207ds_strmpB0120i21Bds_pending_buf_blk!sB$1i22;ds_head!s;+2i23;ds_prev!s;+3i24=ds_window!s=+4i25;ds_sel!s|,5i26=ds_high_water!s=$6i27;ds_bi_valid!s;$7i289!s;%buf!s9$8i299ds_insert!s9$9i2::ds_matches!s:$:i2;=!u_$atic_len!s=$;i2<:ds_opt!s:+<i2=:ds_sym_en!tG%=i2>;!s:&nex!t6%>i2?>ds_lit_bufsize!s>$?i2@8ds_depth!s8$@i2A!vX&p_max!s;$Ai2B!s;+!tK'Bi2C7!s;&!s7$Ci2D!u~$l_coun!tH%Di2E>!s;%max_cod!tH%Ei2F=ds_d!s=1Fi2G=ds_!sT2Gi2H=!sl%tree_dl!s=$Hi2I!s=/fc!s=$Ii2J?ds_dyn_d!sV/Ji2K!s?1!sX&Ki2L!s?'l!sX/Li2M!s?1!sX&Mi2N=ds_nice!x,%!s=$Ni2O=ds_good!s=-Oi2P!w[$trategy!s;$Pi2Q8ds_leve!t<%Qi2RA!x}$x_lazy!sh-Ri2SC!sA&chain_leng!w{&Si2T>!{@'!s>-Ti2U<ds_lookahea!y8%Ui2V>!z3'_sta!zK&Vi2W!ts&!s;,Wi2XB!sS+availabl!w\%Xi2Y=!tE'!ty,Yi2Z?!sY+!t]-Zi2[!xz%ock!tG-[i2\!|f$ash_shif!s=%\i2]<!s='mas!};%]i2^!s<+bit!|C%^i2_!s<+!{E+_i2`8!}$%_!tQ%`i2a!zs&!v'%ai2b7!u:&!s7$bi2c>!~o,!sr+ci2d9!s>+!s9$di2e!s9$!tl,ei2f!s9%!ti+fi2g!s9%!sr+gi2h!{L$ast_flus!tk%hi2i9ds_metho!tm%ii2j:ds_gzinde!}D%ji2k9!s:$!u<+ki2l7ds_wr!}B&li2m:!#5s+!s:$mi2n>!#6/,ou!w-%ni2oC!#6G1!ty+oi2p>!sC1!s>$pi2q9!#4T%u!u_%q!#96~!#96Li2r1dn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120i2s1!z`%si2t1V!s1$ti2u1B!s1$ui2v1P!s1$vi2w1A!s1$wi2x1!we%xo").
Qed.
Lemma upd4_set_pending_buf : forall s A P B V v, set_pending_buf (upd4 s A P B V) v = upd4 s v P B V.
Proof. intros. reflexivity. Qed.

Lemma set_bi_buf_upd4_self : forall s j,
  set_bi_buf s j = upd4 s (ds_pending_buf s) (ds_pending s) j (ds_bi_valid s).
Proof. intros. destruct s; reflexivity. Qed.

Lemma upd4_eq_self : forall s A P B V,
  A = ds_pending_buf s -> P = ds_pending s -> B = ds_bi_buf s -> V = ds_bi_valid s -> upd4 s A P B V = s.
Proof. intros; subst. apply upd4_self. Qed.

Lemma upd4_eq_set_bi_buf : forall s A P B V j,
  A = ds_pending_buf s -> P = ds_pending s -> B = j -> V = ds_bi_valid s -> upd4 s A P B V = set_bi_buf s j.
Proof. intros; subst. symmetry. apply set_bi_buf_upd4_self. Qed.

Section Rel4.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Local Notation PB := (p_pending_buf p).
End Rel4.

Lemma wrap16_id' : forall v x, v = x -> 0 <= x < 2 ^ 16 -> v = wrap16 x.
Proof. intros v x -> Hx. rewrite wrap16_mod'. symmetry. apply Z.mod_small. exact Hx. Qed.

Lemma mod16_congr : forall a b, a = b -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof. intros a b ->. reflexivity. Qed.

Ltac rhs_upd4 :=
  repeat first [ rewrite upd4_set_bi_buf | rewrite upd4_set_bi_valid
               | rewrite upd4_set_pending | rewrite upd4_set_pending_buf | rewrite upd4_upd4 ].

Ltac st_eq4 :=
  rhs_upd4;
  lazymatch goal with
  | |- upd4 ?s _ _ _ _ = upd4 ?s _ _ _ _ => apply upd4_congr
  | |- upd4 ?s _ _ _ _ = set_bi_buf ?s _ => apply upd4_eq_set_bi_buf
  | |- upd4 ?s _ _ _ _ = ?s => apply upd4_eq_self
  end.
