(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serkit H_serstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkitSU.
Import ListNotations.
Open Scope Z_scope.

Lemma long_words v : -2^63<=v<2^63 ->
 ser_u32 (bv_swrap 32 (v mod 2^64+0)) ++ ser_u32(Z.shiftr (bv_signed(Z_to_bv 64 v)) 32) = ser_i64 v.
Proof.
 intros H. assert(E: Z_to_bv 64 v=Z_to_bv 64 (v mod 2^64)) by (apply Z_to_bv_eqm;rewrite Z.mod_mod by lia;reflexivity).
 rewrite E. pose proof (U_serkitSU.u64_wordsSU (v mod 2^64) ltac:(apply Z.mod_pos_bound;lia)) as U.
 replace (v mod 2^64 mod 18446744073709551616) with (v mod 2^64) in U by (change 18446744073709551616 with (2^64);rewrite Z.mod_mod by lia;reflexivity).
 rewrite U. unfold ser_i64,ser_u64,m64,ones64. change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones by lia;reflexivity.
Qed.
Lemma int_words v : -2^31<=v<2^31 -> ser_u32 v ++ ser_u32(Z.shiftr(bv_signed(Z_to_bv 64 v)) 31)=ser_i64 v.
Proof.
 intro R. rewrite (U_serkitSU.ser_i64_splitSU v R). f_equal. pose proof(U_serkitSU.lw_hiSU v R) as H.
 rewrite USpTac.sx32_small in H by exact R. exact H.
Qed.
