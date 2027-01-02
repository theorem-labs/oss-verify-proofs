(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_st4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 6 of its 14 lines of code are new or changed and 9 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_tr_emit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_st4_r2 () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface6wrap16C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface:wrap16_modC47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3lorK47Corelib4Init5Logic2eq01c99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U8Z_tr_st4<wrap16_eqm16C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U9Z_tr_emit3nbv".

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma wrap16_eqm16 : forall V V', V' mod 2^16 = V mod 2^16 -> wrap16 V' = wrap16 V.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_tr_st4_r2 ()) [] "h01zh11Hh21Vh32V'p;1p;2p;3p;6g0000j10Tg000Uj16Tg0013j27Tg001Pj21Tg0020j33Tg002Jj12Tg003aj15Tg005<j64Tg005ZR0f0R1g0068#0R2#6%02#0#0#6'7R2'1f1R3/12R4530P0P4f3#29301X00P0f2R4/12R2A3021X00P1%24%54E4%23%53E4W1X30W2o"). Qed.

Lemma nbv_eqm : forall BB k V V', V' mod 2^16 = V mod 2^16 -> nbv BB k V' = nbv BB k V.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_tr_st4_r2 ()) [] "h02BBh11Hh21Vh32V'h41kh51zp;1p;2p;3p;6g0000j11Tg000Uj17Tg0013j2;Tg001Pj25Tg0020j34Tg002Jj10Tg006]j22Tg007=j23Tg007Zj2:Tg0084j39Tg005<j68Tg009Sj36Tg005ZR0f0R1g0068#1R2#7%12#1#1#7';R2'5f1R3/52540P0f2R2#0R4f5R5f4R6,21'3#0f3R7#0/26,35#0540X501247,36#0,:0%03A9231E8A6673A6672540eW1X30X20X40W0o"). Qed.

