(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition HS_both2_1 : acs := {| a_ss := SS
  Symbols.AsanUbsan.s__ZN7__ubsan18RegisterUbsanFlagsEPN11__sanitizer10FlagParserEPNS_5FlagsE_p118 [ELit 0;
    ELit Symbols.AsanUbsan.s___libc_start_main_p5c;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit (-48));
    ELit Symbols.AsanUbsan.Sec.s_rodata_p520;
    ELit 6113992;
    EVar 696;
    EVar 697;
    EVar 698;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit 8);
    EVar 1;
    EVar 1;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit 8);
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
      10))))) (ELit 16);
    ELit 6917529027641081856;
    EVar 699;
    EVar 700;
    EVar 701;
    EVar 702;
    ELit Symbols.AsanUbsan.s__ZN7__ubsan18RegisterUbsanFlagsEPN11__sanitizer10FlagParserEPNS_5FlagsE_p118;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
      10))))) (ELit 16);
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    EVar 703;
    EVar 704;
    EVar 705;
    EVar 706] [] [KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf70 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s_allow_after_dynamic_init |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___do_init___initialized |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss |} 8 (ELit 1);
      KFill {| a_base := ELit 0; a_off := 2147531818 |} (ELit 88) 249;
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf40 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20064));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf38 |} 8 (ELit 11);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20072 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20048));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20064 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p250);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL5AllocE_p8 |} 8 (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 4096) (EVar 78)) (ELit 20080));
      KFill {| a_base := ELit 0; a_off := 2147468588 |} (ELit 4) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20056 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20032));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20048 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p210);
      KFill {| a_base := ELit 0; a_off := 2147468444 |} (ELit 128) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20040 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20016));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20032 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p1d0);
      KFill {| a_base := ELit 0; a_off := 2147467900 |} (ELit 32) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20024 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20000));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20016 |} 8 (ELit 647952);
      KWord {| a_base := ELit 0; a_off := 2147467766 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467767 |} (ELit 5) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20008 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19984));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20000 |} 8 (ELit 647888);
      KWord {| a_base := ELit 0; a_off := 2147467750 |} 1 (ELit 1);
      KFill {| a_base := ELit 0; a_off := 2147467751 |} (ELit 5) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19992 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19968));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19984 |} 8 (ELit 647824);
      KWord {| a_base := ELit 0; a_off := 2147467740 |} 1 (ELit 7);
      KFill {| a_base := ELit 0; a_off := 2147467741 |} (ELit 7) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19976 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19952));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19968 |} 8 (ELit 647760);
      KWord {| a_base := ELit 0; a_off := 2147467724 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467725 |} (ELit 7) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19960 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19936));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19952 |} 8 (ELit 647696);
      KWord {| a_base := ELit 0; a_off := 2147467709 |} 1 (ELit 1);
      KFill {| a_base := ELit 0; a_off := 2147467710 |} (ELit 6) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19944 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19920));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19936 |} 8 (ELit 647632);
      KWord {| a_base := ELit 0; a_off := 2147467697 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467698 |} (ELit 2) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19928 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19904));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19920 |} 8 (ELit 647568);
      KWord {| a_base := ELit 0; a_off := 2147467690 |} 1 (ELit 7);
      KFill {| a_base := ELit 0; a_off := 2147467691 |} (ELit 5) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19912 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf48 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19904));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19904 |} 8 (ELit
        Symbols.AsanUbsan.s___stdin_used);
      KWord {| a_base := ELit 0; a_off := 2147467685 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467686 |} (ELit 2) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} 8 (ELit 12297829379609722881);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 8 |} 8 (ELit
        Symbols.AsanUbsan.s___stdin_used);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 16 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p250);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19896 |} 8 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19888 |} 8 (ELit 4096);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19880 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        471));
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 471); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 24 |} (ELit 4072);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 471) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf50 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19880));
      KWord {| a_base := ELit 0; a_off := 3199784 |} 4 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 24 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 28 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 1522144 |} 4 (ELit 3);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 8 |} 8 (ELit
        Symbols.AsanUbsan.s___asan_register_globals_p88);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 16 |} 8 (ELit
        Symbols.AsanUbsan.s___asan_unregister_globals_p5bc);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 1522148 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 1522136 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 454));
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 454); a_off := 2147450880 |} (ELit 1048576);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 454); a_off := 2147450880 |} (ELit 1048576);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 24 |} (ELit 8388584);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 454) 1495 34359734272;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := 1522128 |} 8 (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := 1522149 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE |} 8 (ELit 3);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 16 |} 8 (ELit 10081486681788524116);
      KWord {| a_base := ELit 0; a_off := 5781984 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 5781992 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 453));
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 453); a_off := 2147450880 |} (ELit 131072);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 453); a_off := 2147450880 |} (ELit 131072);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 16);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 32 |} (ELit 1048544);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 453) 1495 34359736064;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KWord {| a_base := ELit 0; a_off := 5781985 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 5781976 |} 4 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 3168 |} 1 (ELit 0);
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        (-4096)) (EVar 344))) (ELit 3935)) 0 4030;
      KRange (EVar 344) 0 1;
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        (-4096)) (EVar 344))) (ELit 3935)) 0 4095;
      KRange (EVar 452) 6123520 2153615360;
      KRange (EVar 397) 1 34359736319;
      KRange (EVar 396) 1 34359736319;
      KRange (EVar 395) 1 34359736319;
      KRange (EVar 394) 1495 524277;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 397); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 396); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 395); a_off := 0 |} (ELit 8192) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 394); a_off := 0 |} (ELit 8192) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 394); a_off := 2147450880 |} (ELit 1024) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 394); a_off := 2147450880 |} (ELit 1024) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 397); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 397); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 395); a_off := 2147450880 |} (ELit 1024) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 395); a_off := 2147450880 |} (ELit 1024) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 396); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 396); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p439a |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL15suppression_ctxE |} 8 (ELit 666496);
      KZero {| a_base := ELit 0; a_off := 666536 |} (ELit 5);
      KWord {| a_base := ELit 0; a_off := 666528 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666600 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666520 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666512 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666504 |} 4 (ELit 5);
      KWord {| a_base := ELit 0; a_off := 666496 |} 8 (ELit Symbols.AsanUbsan.Sec.s_data_p138);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL13ubsan_init_mu |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525cf1 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL15suppression_ctx |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_bss_p525c80);
      KZero {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525ca8 |} (ELit 38);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525ca0 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525ce8 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c98 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c90 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c88 |} 4 (ELit 38);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c80 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_data_p2708);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525cf2 |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6115328 |} 8 (ELit 10);
      KWord {| a_base := ELit 0; a_off := 6115432 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6115464 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6115496 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6114860 |} 4 (ELit 1);
      KRange (EVar 396) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 396); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KWord {| a_base := ELit 0; a_off := 6115760 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114880 |} 8 (ELit 97);
      KWord {| a_base := ELit 0; a_off := 6114888 |} 8 (ELit 0);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 395); a_off := 0 |} (ELit 8192) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KWord {| a_base := ELit 0; a_off := 6114856 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114848 |} 8 (EBlob false 25 8 8);
      KRange (EVar 394) 1495 524277;
      KRange (EVar 344) 0 1;
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        (-4096)) (EVar 344))) (ELit 3935)) 0 4095;
      KWord {| a_base := ELit 0; a_off := 666736 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 120 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 112 |} 4 (ELit 2);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 32 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666776 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6113992 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 377));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 72 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        377));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 88 |} 8 (ELit 20);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400) {| a_base := ELit
        0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 88);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 96 |} (ELit 11571104);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 377) 1495 34359733495;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 64 |} 8 (ELit 6114000);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 16 |} 8 (EAlu Instr.ALU_ADD (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar
        10)) (EMd Instr.M_MUL (ELit 4096) (EVar 344)))) (ELit (-8388608)));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 8 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 10)) (EMd Instr.M_MUL (ELit 4096)
        (EVar 344))));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 56 |} 8 (ELit 6116060);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 48 |} 8 (ELit 6115840);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 512) (EVar 208)) (EMd Instr.M_MUL (ELit (-512)) (EVar
        209));
        a_off := 19327328256 |} (ELit 512) {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 311); a_off := 2147450880 |}
          (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 311); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 311); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 311) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL14main_tls_modidE |} 1 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 32 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 24 |} 8 (ELit 6113992);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a8 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a9 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL19number_of_live_dtlsE |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114000 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 310));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 24);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 40 |} (ELit 4056);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 310) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 40 |} 1 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 32 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 24 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113842 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6119096 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 228));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        228));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 152 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        227));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 116 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666752 |} 8 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 40 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 16 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666768 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666760 |} 8 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        228));
      KWord {| a_base := ELit 0; a_off := 666800 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666792 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 666784 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 245));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 8 |} (ELit 4088);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 245) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 666632 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} 8 (ELit
        Symbols.AsanUbsan.s__ZTVN11__sanitizer11FlagHandlerIPKcEE_p10);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 148 |} 2 (ELit 1024);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 144 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 24 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 8 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 48 |} 1 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 136 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 128 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 124 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666656 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 228)) (ELit
        160));
      KFill {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) 254;
      KWord {| a_base := ELit 0; a_off := 666648 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 228)) (ELit
        65536));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147459072 |} (ELit 0);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 12 |} (ELit 4);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 28 |} (ELit 4);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 49 |} (ELit 63);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 117 |} (ELit 3);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 132 |} (ELit 4);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 150 |} (ELit 2);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 160 |} (ELit 65376);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 228) 1495 34359736304;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KWord {| a_base := ELit 0; a_off := 666704 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666696 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666688 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666680 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p47c0 |} 8 (ELit 666664);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZZN6__asanL11InitThreadsEvE11initialized |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666676 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666672 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666664 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666708 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666700 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666616 |} 8 (ELit 666712);
      KWord {| a_base := ELit 0; a_off := 666840 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666832 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666824 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666816 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666808 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666872 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666864 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666856 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666848 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666748 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666744 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666728 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666720 |} 8 (ELit 18446744073709551615);
      KWord {| a_base := ELit 0; a_off := 666712 |} 8 (ELit Symbols.AsanUbsan.s__ZN6__lsan12PrintThreadsEv_pe8);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 41 |} (ELit 7);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 80 |} (ELit 3088);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 3169 |} (ELit 927);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 227) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 1259616 |} 8 (ELit
        Symbols.AsanUbsan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e8);
      KWord {| a_base := ELit 0; a_off := 6114152 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114432 |} 8 (ELit
        Symbols.AsanUbsan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e8);
      KWord {| a_base := ELit 0; a_off := 6114176 |} 8 (ELit Symbols.AsanUbsan.s_atexit_p88);
      KWord {| a_base := ELit 0; a_off := 6114160 |} 8 (ELit 6114168);
      KWord {| a_base := ELit 0;
        a_off := Symbols.AsanUbsan.s__ZZN11__sanitizer18InitializeCoverageEbPKcE16coverage_enabled |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20 |} 8 (ELit 1099511627776);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2a |} 2 (ELit 2048);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe28 |} 2 (ELit 16);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2c |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p371 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p370 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p328 |} 8 (ELit 1048576);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p320 |} 8 (ELit 241591905);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p318 |} 8 (ELit 268435456);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p48 |} 8 (EMd Instr.M_MUL (ELit
        4096) (EVar 226));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p60 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p8edf);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p58 |} 8 (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p50 |} 8 (EMd Instr.M_MUL (ELit
        4096) (EVar 226));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 226); a_off := 2147450880 |} (ELit 1048576) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 226); a_off := 2147450880 |} (ELit 1048576) {| a_base := ELit
        0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 226) 1495 34359734272;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 226);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 226);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 226);
        a_off := 0 |} (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p40 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p28 |} 4 (ELit
        18446744073709551615);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p50 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p48 |} 8 (ELit 1);
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 512) (EVar 208)) (EMd Instr.M_MUL (ELit (-512)) (EVar
        209));
        a_off := 19327328256 |} (ELit 512);
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096)) (EVar
        209));
        a_off := 137439019008 |} (ELit 4096);
      KZero {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096))
        (EVar 209));
        a_off := 137439019008 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p30 |} 8 (EAlu Instr.ALU_ADD (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 209))) (ELit
        137439019008));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20 |} 8 (EAlu Instr.ALU_ADD (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 209))) (ELit
        65536));
      KRange (EVar 209) 0 15;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 209)) (EAlu Instr.ALU_AND (EMd Instr.M_MUL (ELit
        4096) (EVar 208)) (ELit 65535))) 0 0;
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p10 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p67cb);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p8 |} 8 (ELit 137439023104);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE |} 8 (EMd Instr.M_MUL (ELit 4096)
        (EVar 208));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 208); a_off := 2147450880 |} (ELit 17179877888) {| a_base :=
        EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 208); a_off := 2147450880 |} (ELit 17179877888) {| a_base :=
        ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 208) 4295491576 34326181871;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 208);
        a_off := 0 |} (ELit 137439023104);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 208);
        a_off := 0 |} (ELit 137439023104);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p38 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL25allocator_may_return_nullE |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := 6119040 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6118008 |} 8 (ELit Symbols.AsanUbsan.s__ZN6__asan10AsanTSDGetEv_p38);
      KWord {| a_base := ELit 0; a_off := 6119032 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113904 |} 8 (ELit 6119096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address |} 8 (ELit
        2147450880);
      KWord {| a_base := ELit 0; a_off := 660282 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL17ioctl_initialized |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 660284 |} 4 (ELit 299);
      KWord {| a_base := ELit 0; a_off := 660296 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 207));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL24interceptor_metadata_map |} 8 (ELit 660296);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920) {| a_base := ELit
        0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 207) 1495 34359735410;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 207);
        a_off := 0 |} (ELit 3727360);
      KWord {| a_base := ELit 0; a_off := 660281 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL24low_level_alloc_callbackE |} 8 (ELit
        Symbols.AsanUbsan.s__ZN6__asanL11CheckUnwindEv_p44);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE |} 8 (ELit 8);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___asan_option_detect_stack_use_after_return |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p951e0 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p18 |} 4 (ELit 2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p951e1 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL23PrintfAndReportCallbackE |} 8 (ELit
        Symbols.AsanUbsan.s__ZZN6__asan20InstallAtForkHandlerEvEN3__18__invokeEv_p18);
      KWord {| a_base := ELit 0; a_off := 1259600 |} 8 (ELit Symbols.AsanUbsan.s__ZN6__asanL7AsanDieEv_pa0);
      KWord {| a_base := ELit 0; a_off := 1259608 |} 8 (ELit
        Symbols.AsanUbsan.s__ZN6__asanL23CheckSealedAddressSpaceEv_p1c);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE |} 8 (ELit 140737488355327);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE |} 4 (ELit 30);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___asan_rt_version |} 4 (ELit 2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4e |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p8 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p10 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p18 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20 |} 8 (ELit
        128849084416);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p28 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p30 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p38 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p40 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p48 |} 8 (ELit
        1103823372545);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50 |} 8 (ELit
        4294967296);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p58 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p60 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p68 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p70 |} 8 (ELit
        65537);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78 |} 8 (ELit
        18446744073709551615);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p80 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p1527);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p88 |} 8 (ELit
        256);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p98 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pa0 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pa8 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pb0 |} 8 (ELit
        18446744069414584320);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pb8 |} 8 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pc0 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3ee2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pc8 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd0 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8 |} 8 (ELit
        1103823372544);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pe0 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pe8 |} 8 (ELit
        121192);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0 |} 8 (ELit
        72339073309605888);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 |} 8 (ELit
        72340172838076673);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100 |} 8 (ELit
        16843009);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p108 |} 8 (ELit
        1103806595073);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p110 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p8858);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p118 |} 8 (ELit
        281474976710912);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p8 |} 4 (ELit
        1024);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4 |} 4 (ELit
        256);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p10 |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p8 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p28 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p10 |} 4 (ELit 257);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p8 |} 8 (ELit 72340172821233664);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p4 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p20 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p18 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p16 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p14 |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5a |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p14 |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p68 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p64 |} 4 (ELit
        2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60 |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5c |} 4 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p58 |} 2 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p50 |} 8 (ELit
        72340172838010881);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p48 |} 6 (ELit
        4294967296);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4f |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c |} 4 (ELit
        4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p28 |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p20 |} 8 (ELit
        85899345936);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 |} 8 (ELit
        72340168526266369);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p10 |} 4 (ELit
        2048);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p40 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p3c |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p38 |} 4 (ELit
        85);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p30 |} 8 (ELit
        816043786240);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_pc |} 4 (ELit
        16);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE |} 4 (ELit
        4294967295);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p70 |} 4 (ELit
        65793);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL5AllocE |} 8 (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 4096) (EVar 78)) (ELit 65536));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 78) 1495 34359736304;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL22sealed_shadow_reservedE |} 1 (ELit 1);
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KZero {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar
        10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KWr {| a_base := ELit 0; a_off := 2147459072 |} (ELit 757248);
      KZero {| a_base := ELit 0; a_off := 2147459072 |} (ELit 8613);
      KZero {| a_base := ELit 0; a_off := 2147467688 |} (ELit 2);
      KZero {| a_base := ELit 0; a_off := 2147467696 |} (ELit 1);
      KZero {| a_base := ELit 0; a_off := 2147467700 |} (ELit 9);
      KZero {| a_base := ELit 0; a_off := 2147467716 |} (ELit 8);
      KZero {| a_base := ELit 0; a_off := 2147467732 |} (ELit 8);
      KZero {| a_base := ELit 0; a_off := 2147467748 |} (ELit 2);
      KZero {| a_base := ELit 0; a_off := 2147467756 |} (ELit 10);
      KZero {| a_base := ELit 0; a_off := 2147467772 |} (ELit 128);
      KZero {| a_base := ELit 0; a_off := 2147467932 |} (ELit 512);
      KZero {| a_base := ELit 0; a_off := 2147468572 |} (ELit 16);
      KZero {| a_base := ELit 0; a_off := 2147468592 |} (ELit 63226);
      KZero {| a_base := ELit 0; a_off := 2147531906 |} (ELit 684414);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer17sealed_init_frameE |} 8 (EAlu
        Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit (-160)));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p8 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_pff13);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p439b |} 1 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -40 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -32 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -24 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -16 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113976 |} 8 (EVar 45);
      KWord {| a_base := ELit 0; a_off := 6114128 |} 8 (EVar 45);
      KWord {| a_base := ELit 0; a_off := 6113816 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113808 |} 8 (ELit 6113792);
      KWord {| a_base := ELit 0; a_off := 6113800 |} 8 (ELit 6113792);
      KWord {| a_base := ELit 0; a_off := 6113912 |} 8 (ELit 6113912);
      KWord {| a_base := ELit 0; a_off := 6113944 |} 8 (ELit 6114776);
      KWord {| a_base := ELit 0; a_off := 6113824 |} 4 (EVar 44);
      KRange (EVar 44) 1 4194303;
      KWord {| a_base := ELit 0; a_off := 6113832 |} 4 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6114720 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6113792 |} 8 (ELit 6113792);
      KWord {| a_base := ELit 0; a_off := 6113984 |} 8 (ELit 6114024);
      KWord {| a_base := ELit 0; a_off := 6114024 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114032 |} 8 (ELit 6116040);
      KWord {| a_base := ELit 0; a_off := 6114752 |} 8 (ELit 8);
      KWord {| a_base := ELit 0; a_off := 6114744 |} 8 (ELit 248);
      KWord {| a_base := ELit 0; a_off := 6113784 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113768 |} 8 (ELit 24);
      KWord {| a_base := ELit 0; a_off := 6114760 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114736 |} 8 (ELit 6113744);
      KWord {| a_base := ELit 0; a_off := 6113776 |} 8 (ELit 8);
      KWord {| a_base := ELit 0; a_off := 6113760 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113752 |} 8 (ELit Symbols.AsanUbsan.s_pipe_p24);
      KWord {| a_base := ELit 0; a_off := 6114712 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit
        32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
        10)))))) (ELit 184));
      KWord {| a_base := ELit 0; a_off := 6114768 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 6114824 |} 8 (EVar 9);
      KWord {| a_base := ELit 0; a_off := 6114728 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit
        32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
        10)))))) (ELit 24));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s____environ |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD
        (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10))))) (ELit 16));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -48 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit 8));
      KRange (EVar 0) 4294901760 4294967295;
      KRange (EVar 6) 0 255;
      KRange (EVar 10) 0 7;
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 8) (EVar 4)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        4096) (EVar 10))))))) (ELit 200)) 140735340871872 140737488355328;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EAlu Instr.ALU_ADD (EVar 1) (EAlu Instr.ALU_ADD
        (EVar 2) (EAlu Instr.ALU_ADD (EVar 4) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 2) (EVar 6)) (EMd Instr.M_MUL
        (ELit 512) (EVar 10))))))) 17591917608961 17592186044391;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16)
        (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) 140735340871680 140737488355136;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))
        140735340871680 140737488351232;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 2)
        (EVar 6)) (EMd Instr.M_MUL (ELit 512) (EVar 10)))) 17591917608960 17592186044392;
      KRange (EVar 1) 1 1024;
      KRange (EVar 2) 0 256;
      KRange (EVar 3) 0 131071;
      KRange (EVar 7) 0 131071;
      KRange (EVar 8) 0 4294967294;
      KRange (EVar 9) 0 4194303;
      KRange (EVar 4) 0 280000;
      KRange (EVar 5) 1495 525783;
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 8388608);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := 0 |} 8 (EVar 1);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := 8 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2))
          (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))))) (ELit
          184));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := 16 |} 8 (EMd Instr.M_MUL (EAlu Instr.ALU_SLTU (ELit 1) (EVar 1)) (EAlu Instr.ALU_ADD (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1))
          (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EVar 3) (EAlu Instr.ALU_ADD (EMd
          Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10))))))) (ELit 185)));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 24 |} 8 (ELit 3);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 32 |} 8 (ELit 65600);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 40 |} 8 (ELit 4);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 48 |} 8 (ELit 56);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 56 |} 8 (ELit 5);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 64 |} 8 (ELit 11);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 72 |} 8 (ELit 16);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 80 |} 8 (EVar 9);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 88 |} 8 (ELit 6);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 96 |} 8 (ELit 4096);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 104 |} 8 (ELit 11);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 112 |} 8 (EVar 8);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 120 |} 8 (ELit 12);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 128 |} 8 (EVar 8);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 136 |} 8 (ELit 23);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 144 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 152 |} 8 (ELit 25);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 160 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2))
          (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 4)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar
          6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10))))))) (ELit 184));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 168 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 176 |} 8 (ELit 0);
      KBlob {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 4)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
        10))))));
        a_off := 184 |} (ELit 16) 25;
      KImg 65536 Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE;
      KImg Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p10
        Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p18;
      KImg Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p1c Symbols.AsanUbsan.Sec.s_bss;
      KImg Symbols.AsanUbsan.Sec.s_bss_p9 Symbols.AsanUbsan.s__ZN6__asanL8instanceE;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p18 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2c Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p30;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p39 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p40;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p68 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a8;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2ac Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p318;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p330 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p370;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p372 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2d Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p15
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p29
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p3d
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p40;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5b
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5c;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p61
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p64;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p74
        Symbols.AsanUbsan.s_allow_after_dynamic_init;
      KImg Symbols.AsanUbsan.Sec.s_bss_pf31 Symbols.AsanUbsan.Sec.s_bss_pf38;
      KImg Symbols.AsanUbsan.Sec.s_bss_pf58 Symbols.AsanUbsan.Sec.s_bss_pf70;
      KImg Symbols.AsanUbsan.Sec.s_bss_pf78 Symbols.AsanUbsan.s__ZL11ioctl_table;
      KImg Symbols.AsanUbsan.s__ZL11ioctl_table_p12b0 Symbols.AsanUbsan.s__ZL17ioctl_initialized;
      KImg 660283 660284;
      KImg 660304 Symbols.AsanUbsan.s___asan_rt_version;
      KImg 660317 Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE;
      KImg 660321 Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE;
      KImg Symbols.AsanUbsan.s__ZN6__asanL20error_message_bufferE
        Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address;
      KImg Symbols.AsanUbsan.Sec.s_bss_p36c4 Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p439c Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE;
      KImg Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE Symbols.AsanUbsan.s__ZN6__asanL22sealed_shadow_reservedE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p43b9 Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p43c0 Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p48;
      KImg Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p58 Symbols.AsanUbsan.s__ZN6__asanL15suppression_ctxE;
      KImg 666440 666496;
      KImg 666508 666512;
      KImg 666541 666600;
      KImg 666601 Symbols.AsanUbsan.s__ZZN6__asanL11InitThreadsEvE11initialized;
      KImg 666609 666616;
      KImg 666640 666648;
      KImg 666732 666736;
      KImg 666876 Symbols.AsanUbsan.s__ZN11__sanitizerL5AllocE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL23allocator_out_of_memoryE
        Symbols.AsanUbsan.s__ZN11__sanitizerL25allocator_may_return_nullE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL18rss_limit_exceededE
        Symbols.AsanUbsan.s__ZN11__sanitizer17sealed_init_frameE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p9315c Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizer23stoptheworld_tracer_pidE
        Symbols.AsanUbsan.s__ZN11__sanitizerL22process_name_cache_strE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL22process_name_cache_strE_pfff
        Symbols.AsanUbsan.s__ZN11__sanitizerL21binary_name_cache_strE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL21binary_name_cache_strE_pfff Symbols.AsanUbsan.Sec.s_bss_p951e0;
      KImg Symbols.AsanUbsan.Sec.s_bss_p951e4 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizer13unknown_flagsE
        Symbols.AsanUbsan.s__ZN11__sanitizerL23PrintfAndReportCallbackE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL10cache_lockE
        Symbols.AsanUbsan.s__ZN11__sanitizerL19number_of_live_dtlsE;
      KImg Symbols.AsanUbsan.s__ZZN11__sanitizer11CheckFailedEPKciS1_yyE9first_tid 1259600;
      KImg 1259624 Symbols.AsanUbsan.s__ZN11__sanitizerL14main_tls_modidE;
      KImg 1259657 Symbols.AsanUbsan.s__ZZN11__sanitizer18InitializeCoverageEbPKcE16coverage_enabled;
      KImg 1259929 Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE;
      KImg 1522152 3199784;
      KImg 3199788 5781976;
      KImg 5781980 5781984;
      KImg 5781988 5781992;
      KImg 5782000 Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p1 Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p4;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p17 Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p18;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p1c Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p20;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p2c Symbols.AsanUbsan.s__ZL15suppression_ctx;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525c48 Symbols.AsanUbsan.Sec.s_bss_p525c80;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525c8c Symbols.AsanUbsan.Sec.s_bss_p525c90;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525cce Symbols.AsanUbsan.Sec.s_bss_p525ce8;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525ce9 Symbols.AsanUbsan.s__ZL13ubsan_init_mu;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525cf4 Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE;
      KImg Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p2 Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p8;
      KImg Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p12 Symbols.AsanUbsan.s____environ;
      KImg 6113736 6113752;
      KImg 6113828 6113832;
      KImg 6113836 6113842;
      KImg 6113843 6113904;
      KImg 6113920 6113944;
      KImg 6113952 6113976;
      KImg 6114008 6114024;
      KImg 6114040 6114128;
      KImg 6114136 6114152;
      KImg 6114156 6114160;
      KImg 6114168 6114176;
      KImg 6114184 6114432;
      KImg 6114440 6114704;
      KImg 6114721 6114728;
      KImg 6114776 6114824;
      KImg 6114832 6114848;
      KImg 6114864 6114872;
      KImg 6114928 6114944;
      KImg 6114952 6115048;
      KImg 6115056 6115080;
      KImg 6115088 6115112;
      KImg 6115120 6115328;
      KImg 6115336 6115432;
      KImg 6115440 6115464;
      KImg 6115472 6115496;
      KImg 6115504 6115760;
      KImg 6115761 6115768;
      KImg 6115776 6117992;
      KImg 6118000 6118008;
      KImg 6118016 6119032;
      KImg 6119036 6119040;
      KImg 6119044 6119096;
      KImg 6119104 6123520;
      KWr {| a_base := ELit 0; a_off := 626688 |} (ELit 5487440);
      KWr {| a_base := ELit 0; a_off := 6114136 |} (ELit 9384)] 707;
  a_maps := [{| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); am_len := ELit 8388608; am_kind := KRWLAZY |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); am_len := ELit 1048576; am_kind := KRW |};
    {| am_base := ELit 0; am_len := ELit 8192; am_kind := KFOG |};
    {| am_base := ELit 0; am_len := ELit 8192; am_kind := KFOG |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); am_len := ELit 11571200; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); am_len := ELit 65536; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); am_len := ELit 8388608; am_kind := KNONELAZY |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); am_len := ELit 137439023104; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); am_len := ELit 3727360; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); am_len := ELit 65536; am_kind := KRW |};
    {| am_base := ELit 2201439137792; am_len := ELit 15392894357504; am_kind := KRWLAZY |};
    {| am_base := ELit 2415882240; am_len := ELit 2199023255552; am_kind := KNONELAZY |};
    {| am_base := ELit 2147446784; am_len := ELit 268435456; am_kind := KRWLAZY |}];
  a_totsz := 17729664417792;
  a_ylo := 23387528589312;
  a_eager := 16515072;
  a_vis := [(EMd Instr.M_MUL (ELit 4096) (EVar 471), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 454), ELit 8388608);
    (EMd Instr.M_MUL (ELit 4096) (EVar 453), ELit 1048576);
    (EMd Instr.M_MUL (ELit 4096) (EVar 377), ELit 11571200);
    (EMd Instr.M_MUL (ELit 4096) (EVar 310), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 245), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 228), ELit 65536);
    (EMd Instr.M_MUL (ELit 4096) (EVar 227), ELit 4096);
    (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096))
      (EVar 209))) (ELit 137439019008), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 207), ELit 3727360);
    (EMd Instr.M_MUL (ELit 4096) (EVar 78), ELit 65536);
    (ELit 65536, ELit 6057984);
    (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar
      10))) (ELit (-8388608)), EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd
      Instr.M_MUL (ELit (-4096)) (EVar 10))) (ELit 140737496743936))];
  a_ghost := [(EMd Instr.M_MUL (ELit 4096) (EVar 311), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 394), ELit 8192);
    (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 395)) (ELit 4096), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 396), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 397), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 394), ELit 8192);
    (EMd Instr.M_MUL (ELit 4096) (EVar 397), ELit 4096);
    (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 395)) (ELit 4096), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 396), ELit 4096)];
  a_abytes := 2460580864;
  a_brk := EVar 452;
  a_fd := FdStd;
  a_tidset := true |}.

Definition HS_both2_2 : acs := {| a_ss := SS
  Symbols.AsanUbsan.s__ZN7__ubsan18RegisterUbsanFlagsEPN11__sanitizer10FlagParserEPNS_5FlagsE_p118 [ELit 0;
    ELit Symbols.AsanUbsan.s___libc_start_main_p5c;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit (-48));
    ELit Symbols.AsanUbsan.Sec.s_rodata_p520;
    ELit 6113992;
    EVar 696;
    EVar 697;
    EVar 698;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit 8);
    EVar 1;
    EVar 1;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit 8);
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
      10))))) (ELit 16);
    ELit 6917529027641081856;
    EVar 699;
    EVar 700;
    EVar 701;
    EVar 702;
    ELit Symbols.AsanUbsan.s__ZN7__ubsan18RegisterUbsanFlagsEPN11__sanitizer10FlagParserEPNS_5FlagsE_p118;
    EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
      (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
      10))))) (ELit 16);
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    ELit 0;
    EVar 703;
    EVar 704;
    EVar 705;
    EVar 706] [] [KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf70 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s_allow_after_dynamic_init |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___do_init___initialized |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss |} 8 (ELit 1);
      KFill {| a_base := ELit 0; a_off := 2147531818 |} (ELit 88) 249;
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf40 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20064));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf38 |} 8 (ELit 11);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20072 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20048));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20064 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p250);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL5AllocE_p8 |} 8 (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 4096) (EVar 78)) (ELit 20080));
      KFill {| a_base := ELit 0; a_off := 2147468588 |} (ELit 4) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20056 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20032));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20048 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p210);
      KFill {| a_base := ELit 0; a_off := 2147468444 |} (ELit 128) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20040 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20016));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20032 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p1d0);
      KFill {| a_base := ELit 0; a_off := 2147467900 |} (ELit 32) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20024 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 20000));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20016 |} 8 (ELit 647952);
      KWord {| a_base := ELit 0; a_off := 2147467766 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467767 |} (ELit 5) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20008 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19984));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 20000 |} 8 (ELit 647888);
      KWord {| a_base := ELit 0; a_off := 2147467750 |} 1 (ELit 1);
      KFill {| a_base := ELit 0; a_off := 2147467751 |} (ELit 5) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19992 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19968));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19984 |} 8 (ELit 647824);
      KWord {| a_base := ELit 0; a_off := 2147467740 |} 1 (ELit 7);
      KFill {| a_base := ELit 0; a_off := 2147467741 |} (ELit 7) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19976 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19952));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19968 |} 8 (ELit 647760);
      KWord {| a_base := ELit 0; a_off := 2147467724 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467725 |} (ELit 7) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19960 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19936));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19952 |} 8 (ELit 647696);
      KWord {| a_base := ELit 0; a_off := 2147467709 |} 1 (ELit 1);
      KFill {| a_base := ELit 0; a_off := 2147467710 |} (ELit 6) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19944 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19920));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19936 |} 8 (ELit 647632);
      KWord {| a_base := ELit 0; a_off := 2147467697 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467698 |} (ELit 2) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19928 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19904));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19920 |} 8 (ELit 647568);
      KWord {| a_base := ELit 0; a_off := 2147467690 |} 1 (ELit 7);
      KFill {| a_base := ELit 0; a_off := 2147467691 |} (ELit 5) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19912 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf48 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19904));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19904 |} 8 (ELit
        Symbols.AsanUbsan.s___stdin_used);
      KWord {| a_base := ELit 0; a_off := 2147467685 |} 1 (ELit 5);
      KFill {| a_base := ELit 0; a_off := 2147467686 |} (ELit 2) 249;
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} 8 (ELit 12297829379609722881);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 8 |} 8 (ELit
        Symbols.AsanUbsan.s___stdin_used);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 16 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_asan_globals_p250);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19896 |} 8 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19888 |} 8 (ELit 4096);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 19880 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        471));
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 471); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 24 |} (ELit 4072);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 471) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 471);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_pf50 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 4096) (EVar 78)) (ELit 19880));
      KWord {| a_base := ELit 0; a_off := 1815272 |} 4 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 24 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 28 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 1522144 |} 4 (ELit 2);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 8 |} 8 (ELit
        Symbols.AsanUbsan.s___asan_register_globals_p88);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 1522148 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 1522136 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 454));
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 454); a_off := 2147450880 |} (ELit 1048576);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 454); a_off := 2147450880 |} (ELit 1048576);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 16 |} (ELit 8388592);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 454) 1495 34359734272;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); a_off := 0 |} (ELit 8388608) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 454);
        a_off := 0 |} (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := 1522128 |} 8 (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := 1522149 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE |} 8 (ELit 2);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 16 |} 8 (ELit 4041888335072910916);
      KWord {| a_base := ELit 0; a_off := 5781984 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 5781992 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 453));
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 453); a_off := 2147450880 |} (ELit 131072);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 453); a_off := 2147450880 |} (ELit 131072);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 16);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 32 |} (ELit 1048544);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 453) 1495 34359736064;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); a_off := 0 |} (ELit 1048576) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 453);
        a_off := 0 |} (ELit 1048576);
      KWord {| a_base := ELit 0; a_off := 5781985 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 5781976 |} 4 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 3168 |} 1 (ELit 0);
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        (-4096)) (EVar 344))) (ELit 3935)) 4031 4095;
      KRange (EVar 344) 0 1;
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        (-4096)) (EVar 344))) (ELit 3935)) 0 4095;
      KRange (EVar 452) 6123520 2153615360;
      KRange (EVar 397) 1 34359736319;
      KRange (EVar 396) 1 34359736319;
      KRange (EVar 395) 1 34359736319;
      KRange (EVar 394) 1495 524277;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 397); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 396); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 395); a_off := 0 |} (ELit 8192) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 394); a_off := 0 |} (ELit 8192) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 394); a_off := 2147450880 |} (ELit 1024) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 394); a_off := 2147450880 |} (ELit 1024) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 397); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 397); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 395); a_off := 2147450880 |} (ELit 1024) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 395); a_off := 2147450880 |} (ELit 1024) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 396); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 396); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p439a |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL15suppression_ctxE |} 8 (ELit 666496);
      KZero {| a_base := ELit 0; a_off := 666536 |} (ELit 5);
      KWord {| a_base := ELit 0; a_off := 666528 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666600 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666520 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666512 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666504 |} 4 (ELit 5);
      KWord {| a_base := ELit 0; a_off := 666496 |} 8 (ELit Symbols.AsanUbsan.Sec.s_data_p138);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL13ubsan_init_mu |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525cf1 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL15suppression_ctx |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_bss_p525c80);
      KZero {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525ca8 |} (ELit 38);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525ca0 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525ce8 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c98 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c90 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c88 |} 4 (ELit 38);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525c80 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_data_p2708);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p525cf2 |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6115328 |} 8 (ELit 10);
      KWord {| a_base := ELit 0; a_off := 6115432 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6115464 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6115496 |} 8 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6114860 |} 4 (ELit 1);
      KRange (EVar 396) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 396); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KWord {| a_base := ELit 0; a_off := 6115760 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114880 |} 8 (ELit 97);
      KWord {| a_base := ELit 0; a_off := 6114888 |} 8 (ELit 0);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 395); a_off := 0 |} (ELit 8192) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KWord {| a_base := ELit 0; a_off := 6114856 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114848 |} 8 (EBlob false 25 8 8);
      KRange (EVar 394) 1495 524277;
      KRange (EVar 344) 0 1;
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        (-4096)) (EVar 344))) (ELit 3935)) 0 4095;
      KWord {| a_base := ELit 0; a_off := 666736 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 120 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 112 |} 4 (ELit 2);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 32 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666776 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6113992 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 377));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 72 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        377));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 88 |} 8 (ELit 20);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400) {| a_base := ELit
        0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 377); a_off := 2147450880 |} (ELit 1446400);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 88);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 96 |} (ELit 11571104);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 377) 1495 34359733495;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); a_off := 0 |} (ELit 11571200) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 377);
        a_off := 0 |} (ELit 11571200);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 64 |} 8 (ELit 6114000);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 16 |} 8 (EAlu Instr.ALU_ADD (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar
        10)) (EMd Instr.M_MUL (ELit 4096) (EVar 344)))) (ELit (-8388608)));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 8 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 10)) (EMd Instr.M_MUL (ELit 4096)
        (EVar 344))));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 56 |} 8 (ELit 6116060);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 48 |} 8 (ELit 6115840);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 512) (EVar 208)) (EMd Instr.M_MUL (ELit (-512)) (EVar
        209));
        a_off := 19327328256 |} (ELit 512) {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 311); a_off := 2147450880 |}
          (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512) {| a_base := EMd
        Instr.M_MUL (ELit 512) (EVar 311);
        a_off := 2147450880 |} (ELit 512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 311); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 311); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 311) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 311); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 311);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL14main_tls_modidE |} 1 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 32 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 24 |} 8 (ELit 6113992);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a8 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a9 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL19number_of_live_dtlsE |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114000 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 310));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 310); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 24);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 40 |} (ELit 4056);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 310) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 310);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 40 |} 1 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 32 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 24 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113842 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6119096 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 228));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        228));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 152 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        227));
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 116 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666752 |} 8 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 40 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 16 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666768 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666760 |} 8 (ELit 1);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar
        228));
      KWord {| a_base := ELit 0; a_off := 666800 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666792 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 666784 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 245));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 245); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 8 |} (ELit 4088);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 245) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 245);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 666632 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} 8 (ELit
        Symbols.AsanUbsan.s__ZTVN11__sanitizer11FlagHandlerIPKcEE_p10);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 148 |} 2 (ELit 1024);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 144 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 24 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 8 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 48 |} 1 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 136 |} 8 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 128 |} 4 (ELit 0);
      KWord {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 124 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666656 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 228)) (ELit
        160));
      KFill {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) 254;
      KWord {| a_base := ELit 0; a_off := 666648 |} 8 (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 228)) (ELit
        65536));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147450880 |} (ELit 8192);
      KZero {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 228); a_off := 2147459072 |} (ELit 0);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 12 |} (ELit 4);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 28 |} (ELit 4);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 49 |} (ELit 63);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 117 |} (ELit 3);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 132 |} (ELit 4);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 150 |} (ELit 2);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 160 |} (ELit 65376);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 228) 1495 34359736304;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); a_off := 0 |} (ELit 65536) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 228);
        a_off := 0 |} (ELit 65536);
      KWord {| a_base := ELit 0; a_off := 666704 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666696 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666688 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666680 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p47c0 |} 8 (ELit 666664);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZZN6__asanL11InitThreadsEvE11initialized |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 666676 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666672 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666664 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666708 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666700 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666616 |} 8 (ELit 666712);
      KWord {| a_base := ELit 0; a_off := 666840 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666832 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666824 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666816 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666808 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666872 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666864 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666856 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666848 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666748 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666744 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666728 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 666720 |} 8 (ELit 18446744073709551615);
      KWord {| a_base := ELit 0; a_off := 666712 |} 8 (ELit Symbols.AsanUbsan.s__ZN6__lsan12PrintThreadsEv_pe8);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 227); a_off := 2147450880 |} (ELit 512);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 41 |} (ELit 7);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 80 |} (ELit 3088);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 3169 |} (ELit 927);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 227) 1 34359736319;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := ELit 65536;
        a_off := 0 |} (ELit 6057984);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); a_off := 0 |} (ELit 4096) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 227);
        a_off := 0 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 1259616 |} 8 (ELit
        Symbols.AsanUbsan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e8);
      KWord {| a_base := ELit 0; a_off := 6114152 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114432 |} 8 (ELit
        Symbols.AsanUbsan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e8);
      KWord {| a_base := ELit 0; a_off := 6114176 |} 8 (ELit Symbols.AsanUbsan.s_atexit_p88);
      KWord {| a_base := ELit 0; a_off := 6114160 |} 8 (ELit 6114168);
      KWord {| a_base := ELit 0;
        a_off := Symbols.AsanUbsan.s__ZZN11__sanitizer18InitializeCoverageEbPKcE16coverage_enabled |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20 |} 8 (ELit 1099511627776);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2a |} 2 (ELit 2048);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe28 |} 2 (ELit 16);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2c |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p371 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p370 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p328 |} 8 (ELit 1048576);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p320 |} 8 (ELit 241591905);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p318 |} 8 (ELit 268435456);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p48 |} 8 (EMd Instr.M_MUL (ELit
        4096) (EVar 226));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p60 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p8edf);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p58 |} 8 (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p50 |} 8 (EMd Instr.M_MUL (ELit
        4096) (EVar 226));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 226); a_off := 2147450880 |} (ELit 1048576) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 226); a_off := 2147450880 |} (ELit 1048576) {| a_base := ELit
        0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 226) 1495 34359734272;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); a_off := 0 |} (ELit 8388608) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 226);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 226);
        a_off := 0 |} (ELit 8388608);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 226);
        a_off := 0 |} (ELit 8388608);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p40 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p28 |} 4 (ELit
        18446744073709551615);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p50 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p48 |} 8 (ELit 1);
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 512) (EVar 208)) (EMd Instr.M_MUL (ELit (-512)) (EVar
        209));
        a_off := 19327328256 |} (ELit 512);
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096)) (EVar
        209));
        a_off := 137439019008 |} (ELit 4096);
      KZero {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096))
        (EVar 209));
        a_off := 137439019008 |} (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p30 |} 8 (EAlu Instr.ALU_ADD (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 209))) (ELit
        137439019008));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20 |} 8 (EAlu Instr.ALU_ADD (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 209))) (ELit
        65536));
      KRange (EVar 209) 0 15;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 209)) (EAlu Instr.ALU_AND (EMd Instr.M_MUL (ELit
        4096) (EVar 208)) (ELit 65535))) 0 0;
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p10 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p67cb);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p8 |} 8 (ELit 137439023104);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE |} 8 (EMd Instr.M_MUL (ELit 4096)
        (EVar 208));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 208); a_off := 2147450880 |} (ELit 17179877888) {| a_base :=
        EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 208); a_off := 2147450880 |} (ELit 17179877888) {| a_base :=
        ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 208) 4295491576 34326181871;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); a_off := 0 |} (ELit 137439023104) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EMd
        Instr.M_MUL (ELit 4096) (EVar 208);
        a_off := 0 |} (ELit 137439023104);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 208);
        a_off := 0 |} (ELit 137439023104);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p38 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL25allocator_may_return_nullE |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := 6119040 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6118008 |} 8 (ELit Symbols.AsanUbsan.s__ZN6__asan10AsanTSDGetEv_p38);
      KWord {| a_base := ELit 0; a_off := 6119032 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113904 |} 8 (ELit 6119096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address |} 8 (ELit
        2147450880);
      KWord {| a_base := ELit 0; a_off := 660282 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL17ioctl_initialized |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 660284 |} 4 (ELit 299);
      KWord {| a_base := ELit 0; a_off := 660296 |} 8 (EMd Instr.M_MUL (ELit 4096) (EVar 207));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZL24interceptor_metadata_map |} 8 (ELit 660296);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920) {| a_base := ELit
        0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 207); a_off := 2147450880 |} (ELit 465920);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360);
      KZero {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 207) 1495 34359735410;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); a_off := 0 |} (ELit 3727360) {| a_base := ELit
        2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EMd Instr.M_MUL
        (ELit 4096) (EVar 207);
        a_off := 0 |} (ELit 3727360);
      KWord {| a_base := ELit 0; a_off := 660281 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL24low_level_alloc_callbackE |} 8 (ELit
        Symbols.AsanUbsan.s__ZN6__asanL11CheckUnwindEv_p44);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE |} 8 (ELit 8);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___asan_option_detect_stack_use_after_return |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p951e0 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p18 |} 4 (ELit 2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p951e1 |} 3 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL23PrintfAndReportCallbackE |} 8 (ELit
        Symbols.AsanUbsan.s__ZZN6__asan20InstallAtForkHandlerEvEN3__18__invokeEv_p18);
      KWord {| a_base := ELit 0; a_off := 1259600 |} 8 (ELit Symbols.AsanUbsan.s__ZN6__asanL7AsanDieEv_pa0);
      KWord {| a_base := ELit 0; a_off := 1259608 |} 8 (ELit
        Symbols.AsanUbsan.s__ZN6__asanL23CheckSealedAddressSpaceEv_p1c);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE |} 8 (ELit 140737488355327);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE |} 4 (ELit 30);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s___asan_rt_version |} 4 (ELit 2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4e |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p8 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p10 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p18 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20 |} 8 (ELit
        128849084416);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p28 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p30 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p38 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p40 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p48 |} 8 (ELit
        1103823372545);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50 |} 8 (ELit
        4294967296);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p58 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p60 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p68 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p70 |} 8 (ELit
        65537);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78 |} 8 (ELit
        18446744073709551615);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p80 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p1527);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p88 |} 8 (ELit
        256);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p98 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pa0 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pa8 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pb0 |} 8 (ELit
        18446744069414584320);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pb8 |} 8 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pc0 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3ee2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pc8 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd0 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8 |} 8 (ELit
        1103823372544);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pe0 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pe8 |} 8 (ELit
        121192);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0 |} 8 (ELit
        72339073309605888);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 |} 8 (ELit
        72340172838076673);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100 |} 8 (ELit
        16843009);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p108 |} 8 (ELit
        1103806595073);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p110 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p8858);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p118 |} 8 (ELit
        281474976710912);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p8 |} 4 (ELit
        1024);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4 |} 4 (ELit
        256);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p10 |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p8 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p28 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p10 |} 4 (ELit 257);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p8 |} 8 (ELit 72340172821233664);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p4 |} 4 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p20 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p18 |} 4 (ELit 1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p16 |} 1 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p14 |} 2 (ELit 0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5a |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p14 |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p68 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_p3b86);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p64 |} 4 (ELit
        2);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60 |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5c |} 4 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p58 |} 2 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p50 |} 8 (ELit
        72340172838010881);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p48 |} 6 (ELit
        4294967296);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4f |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c |} 4 (ELit
        4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p28 |} 1 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p20 |} 8 (ELit
        85899345936);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 |} 8 (ELit
        72340168526266369);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p10 |} 4 (ELit
        2048);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p40 |} 8 (ELit
        0);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p3c |} 1 (ELit
        1);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p38 |} 4 (ELit
        85);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p30 |} 8 (ELit
        816043786240);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_pc |} 4 (ELit
        16);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE |} 4 (ELit
        4294967295);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p70 |} 4 (ELit
        65793);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizerL5AllocE |} 8 (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 4096) (EVar 78)) (ELit 65536));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KDisj {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192) {| a_base := ELit 0;
        a_off := 2147459072 |} (ELit 757248);
      KWr {| a_base := EMd Instr.M_MUL (ELit 512) (EVar 78); a_off := 2147450880 |} (ELit 8192);
      KWr {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6))
        (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 12582912);
      KRange (EVar 78) 1495 34359736304;
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10));
        a_off := -8388608 |} (ELit 140737496743936);
      KDisj {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); a_off := 0 |} (ELit 65536) {| a_base := ELit 2147446784;
        a_off := 0 |} (ELit 17592186048512);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL22sealed_shadow_reservedE |} 1 (ELit 1);
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KZero {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar
        10));
        a_off := 2146402304 |} (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-4096)) (EVar 0)) (EMd
          Instr.M_MUL (ELit (-512)) (EVar 10))) (ELit 17592187092992));
      KWr {| a_base := ELit 0; a_off := 2147459072 |} (ELit 757248);
      KZero {| a_base := ELit 0; a_off := 2147459072 |} (ELit 8613);
      KZero {| a_base := ELit 0; a_off := 2147467688 |} (ELit 2);
      KZero {| a_base := ELit 0; a_off := 2147467696 |} (ELit 1);
      KZero {| a_base := ELit 0; a_off := 2147467700 |} (ELit 9);
      KZero {| a_base := ELit 0; a_off := 2147467716 |} (ELit 8);
      KZero {| a_base := ELit 0; a_off := 2147467732 |} (ELit 8);
      KZero {| a_base := ELit 0; a_off := 2147467748 |} (ELit 2);
      KZero {| a_base := ELit 0; a_off := 2147467756 |} (ELit 10);
      KZero {| a_base := ELit 0; a_off := 2147467772 |} (ELit 128);
      KZero {| a_base := ELit 0; a_off := 2147467932 |} (ELit 512);
      KZero {| a_base := ELit 0; a_off := 2147468572 |} (ELit 16);
      KZero {| a_base := ELit 0; a_off := 2147468592 |} (ELit 63226);
      KZero {| a_base := ELit 0; a_off := 2147531906 |} (ELit 684414);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN11__sanitizer17sealed_init_frameE |} 8 (EAlu
        Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit (-160)));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p8 |} 8 (ELit
        Symbols.AsanUbsan.Sec.s_rodata_pff13);
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.Sec.s_bss_p439b |} 1 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -40 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -32 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -24 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -16 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113976 |} 8 (EVar 45);
      KWord {| a_base := ELit 0; a_off := 6114128 |} 8 (EVar 45);
      KWord {| a_base := ELit 0; a_off := 6113816 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113808 |} 8 (ELit 6113792);
      KWord {| a_base := ELit 0; a_off := 6113800 |} 8 (ELit 6113792);
      KWord {| a_base := ELit 0; a_off := 6113912 |} 8 (ELit 6113912);
      KWord {| a_base := ELit 0; a_off := 6113944 |} 8 (ELit 6114776);
      KWord {| a_base := ELit 0; a_off := 6113824 |} 4 (EVar 44);
      KRange (EVar 44) 1 4194303;
      KWord {| a_base := ELit 0; a_off := 6113832 |} 4 (ELit 2);
      KWord {| a_base := ELit 0; a_off := 6114720 |} 1 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6113792 |} 8 (ELit 6113792);
      KWord {| a_base := ELit 0; a_off := 6113984 |} 8 (ELit 6114024);
      KWord {| a_base := ELit 0; a_off := 6114024 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114032 |} 8 (ELit 6116040);
      KWord {| a_base := ELit 0; a_off := 6114752 |} 8 (ELit 8);
      KWord {| a_base := ELit 0; a_off := 6114744 |} 8 (ELit 248);
      KWord {| a_base := ELit 0; a_off := 6113784 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113768 |} 8 (ELit 24);
      KWord {| a_base := ELit 0; a_off := 6114760 |} 8 (ELit 1);
      KWord {| a_base := ELit 0; a_off := 6114736 |} 8 (ELit 6113744);
      KWord {| a_base := ELit 0; a_off := 6113776 |} 8 (ELit 8);
      KWord {| a_base := ELit 0; a_off := 6113760 |} 8 (ELit 0);
      KWord {| a_base := ELit 0; a_off := 6113752 |} 8 (ELit Symbols.AsanUbsan.s_pipe_p24);
      KWord {| a_base := ELit 0; a_off := 6114712 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit
        32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
        10)))))) (ELit 184));
      KWord {| a_base := ELit 0; a_off := 6114768 |} 8 (ELit 4096);
      KWord {| a_base := ELit 0; a_off := 6114824 |} 8 (EVar 9);
      KWord {| a_base := ELit 0; a_off := 6114728 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit
        32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
        10)))))) (ELit 24));
      KWord {| a_base := ELit 0; a_off := Symbols.AsanUbsan.s____environ |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD
        (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu
        Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10))))) (ELit 16));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -48 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) (ELit 8));
      KRange (EVar 0) 4294901760 4294967295;
      KRange (EVar 6) 0 255;
      KRange (EVar 10) 0 7;
      KRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd
        Instr.M_MUL (ELit 8) (EVar 4)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit
        4096) (EVar 10))))))) (ELit 200)) 140735340871872 140737488355328;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EAlu Instr.ALU_ADD (EVar 1) (EAlu Instr.ALU_ADD
        (EVar 2) (EAlu Instr.ALU_ADD (EVar 4) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 2) (EVar 6)) (EMd Instr.M_MUL
        (ELit 512) (EVar 10))))))) 17591917608961 17592186044391;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16)
        (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))) 140735340871680 140737488355136;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))
        140735340871680 140737488351232;
      KRange (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 2)
        (EVar 6)) (EMd Instr.M_MUL (ELit 512) (EVar 10)))) 17591917608960 17592186044392;
      KRange (EVar 1) 1 1024;
      KRange (EVar 2) 0 256;
      KRange (EVar 3) 0 131071;
      KRange (EVar 7) 0 131071;
      KRange (EVar 8) 0 4294967294;
      KRange (EVar 9) 0 4194303;
      KRange (EVar 4) 0 280000;
      KRange (EVar 5) 1495 525783;
      KWr {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := -8388608 |} (ELit 8388608);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := 0 |} 8 (EVar 1);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := 8 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2))
          (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))))) (ELit
          184));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)));
        a_off := 16 |} 8 (EMd Instr.M_MUL (EAlu Instr.ALU_SLTU (ELit 1) (EVar 1)) (EAlu Instr.ALU_ADD (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1))
          (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EVar 3) (EAlu Instr.ALU_ADD (EMd
          Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10))))))) (ELit 185)));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 24 |} 8 (ELit 3);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 32 |} 8 (ELit 65600);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 40 |} 8 (ELit 4);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 48 |} 8 (ELit 56);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 56 |} 8 (ELit 5);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 64 |} 8 (ELit 11);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 72 |} 8 (ELit 16);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 80 |} 8 (EVar 9);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 88 |} 8 (ELit 6);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 96 |} 8 (ELit 4096);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 104 |} 8 (ELit 11);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 112 |} 8 (EVar 8);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 120 |} 8 (ELit 12);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 128 |} 8 (EVar 8);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 136 |} 8 (ELit 23);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 144 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 152 |} 8 (ELit 25);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 160 |} 8 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu
          Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2))
          (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 4)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar
          6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10))))))) (ELit 184));
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 168 |} 8 (ELit 0);
      KWord {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar 10)))));
        a_off := 176 |} 8 (ELit 0);
      KBlob {| a_base := EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 1)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 8) (EVar 2)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL
        (ELit 8) (EVar 4)) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit 4096) (EVar
        10))))));
        a_off := 184 |} (ELit 16) 25;
      KImg 65536 Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE;
      KImg Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p10
        Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p18;
      KImg Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE_p1c Symbols.AsanUbsan.Sec.s_bss;
      KImg Symbols.AsanUbsan.Sec.s_bss_p9 Symbols.AsanUbsan.s__ZN6__asanL8instanceE;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p18 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2c Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p30;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p39 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p40;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p68 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a8;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2ac Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p318;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p330 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p370;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p372 Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20;
      KImg Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2d Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p15
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p29
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p3d
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p40;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5b
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5c;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p61
        Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p64;
      KImg Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p74
        Symbols.AsanUbsan.s_allow_after_dynamic_init;
      KImg Symbols.AsanUbsan.Sec.s_bss_pf31 Symbols.AsanUbsan.Sec.s_bss_pf38;
      KImg Symbols.AsanUbsan.Sec.s_bss_pf58 Symbols.AsanUbsan.Sec.s_bss_pf70;
      KImg Symbols.AsanUbsan.Sec.s_bss_pf78 Symbols.AsanUbsan.s__ZL11ioctl_table;
      KImg Symbols.AsanUbsan.s__ZL11ioctl_table_p12b0 Symbols.AsanUbsan.s__ZL17ioctl_initialized;
      KImg 660283 660284;
      KImg 660304 Symbols.AsanUbsan.s___asan_rt_version;
      KImg 660317 Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE;
      KImg 660321 Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE;
      KImg Symbols.AsanUbsan.s__ZN6__asanL20error_message_bufferE
        Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address;
      KImg Symbols.AsanUbsan.Sec.s_bss_p36c4 Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p439c Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE;
      KImg Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE Symbols.AsanUbsan.s__ZN6__asanL22sealed_shadow_reservedE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p43b9 Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p43c0 Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p48;
      KImg Symbols.AsanUbsan.s__ZN6__asanL20unknown_thread_statsE_p58 Symbols.AsanUbsan.s__ZN6__asanL15suppression_ctxE;
      KImg 666440 666496;
      KImg 666508 666512;
      KImg 666541 666600;
      KImg 666601 Symbols.AsanUbsan.s__ZZN6__asanL11InitThreadsEvE11initialized;
      KImg 666609 666616;
      KImg 666640 666648;
      KImg 666732 666736;
      KImg 666876 Symbols.AsanUbsan.s__ZN11__sanitizerL5AllocE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL23allocator_out_of_memoryE
        Symbols.AsanUbsan.s__ZN11__sanitizerL25allocator_may_return_nullE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL18rss_limit_exceededE
        Symbols.AsanUbsan.s__ZN11__sanitizer17sealed_init_frameE;
      KImg Symbols.AsanUbsan.Sec.s_bss_p9315c Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizer23stoptheworld_tracer_pidE
        Symbols.AsanUbsan.s__ZN11__sanitizerL22process_name_cache_strE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL22process_name_cache_strE_pfff
        Symbols.AsanUbsan.s__ZN11__sanitizerL21binary_name_cache_strE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL21binary_name_cache_strE_pfff Symbols.AsanUbsan.Sec.s_bss_p951e0;
      KImg Symbols.AsanUbsan.Sec.s_bss_p951e4 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizer13unknown_flagsE
        Symbols.AsanUbsan.s__ZN11__sanitizerL23PrintfAndReportCallbackE;
      KImg Symbols.AsanUbsan.s__ZN11__sanitizerL10cache_lockE
        Symbols.AsanUbsan.s__ZN11__sanitizerL19number_of_live_dtlsE;
      KImg Symbols.AsanUbsan.s__ZZN11__sanitizer11CheckFailedEPKciS1_yyE9first_tid 1259600;
      KImg 1259624 Symbols.AsanUbsan.s__ZN11__sanitizerL14main_tls_modidE;
      KImg 1259657 Symbols.AsanUbsan.s__ZZN11__sanitizer18InitializeCoverageEbPKcE16coverage_enabled;
      KImg 1259929 Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE;
      KImg 1522152 1815272;
      KImg 1815276 5781976;
      KImg 5781980 5781984;
      KImg 5781988 5781992;
      KImg 5782000 Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p1 Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p4;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p17 Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p18;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p1c Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p20;
      KImg Symbols.AsanUbsan.s__ZN6__lsan10lsan_flagsE_p2c Symbols.AsanUbsan.s__ZL15suppression_ctx;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525c48 Symbols.AsanUbsan.Sec.s_bss_p525c80;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525c8c Symbols.AsanUbsan.Sec.s_bss_p525c90;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525cce Symbols.AsanUbsan.Sec.s_bss_p525ce8;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525ce9 Symbols.AsanUbsan.s__ZL13ubsan_init_mu;
      KImg Symbols.AsanUbsan.Sec.s_bss_p525cf4 Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE;
      KImg Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p2 Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p8;
      KImg Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p12 Symbols.AsanUbsan.s____environ;
      KImg 6113736 6113752;
      KImg 6113828 6113832;
      KImg 6113836 6113842;
      KImg 6113843 6113904;
      KImg 6113920 6113944;
      KImg 6113952 6113976;
      KImg 6114008 6114024;
      KImg 6114040 6114128;
      KImg 6114136 6114152;
      KImg 6114156 6114160;
      KImg 6114168 6114176;
      KImg 6114184 6114432;
      KImg 6114440 6114704;
      KImg 6114721 6114728;
      KImg 6114776 6114824;
      KImg 6114832 6114848;
      KImg 6114864 6114872;
      KImg 6114928 6114944;
      KImg 6114952 6115048;
      KImg 6115056 6115080;
      KImg 6115088 6115112;
      KImg 6115120 6115328;
      KImg 6115336 6115432;
      KImg 6115440 6115464;
      KImg 6115472 6115496;
      KImg 6115504 6115760;
      KImg 6115761 6115768;
      KImg 6115776 6117992;
      KImg 6118000 6118008;
      KImg 6118016 6119032;
      KImg 6119036 6119040;
      KImg 6119044 6119096;
      KImg 6119104 6123520;
      KWr {| a_base := ELit 0; a_off := 626688 |} (ELit 5487440);
      KWr {| a_base := ELit 0; a_off := 6114136 |} (ELit 9384)] 707;
  a_maps := [{| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 471); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 454); am_len := ELit 8388608; am_kind := KRWLAZY |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 453); am_len := ELit 1048576; am_kind := KRW |};
    {| am_base := ELit 0; am_len := ELit 8192; am_kind := KFOG |};
    {| am_base := ELit 0; am_len := ELit 8192; am_kind := KFOG |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 377); am_len := ELit 11571200; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 310); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 245); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 228); am_len := ELit 65536; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 227); am_len := ELit 4096; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 226); am_len := ELit 8388608; am_kind := KNONELAZY |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 208); am_len := ELit 137439023104; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 207); am_len := ELit 3727360; am_kind := KRW |};
    {| am_base := EMd Instr.M_MUL (ELit 4096) (EVar 78); am_len := ELit 65536; am_kind := KRW |};
    {| am_base := ELit 2201439137792; am_len := ELit 15392894357504; am_kind := KRWLAZY |};
    {| am_base := ELit 2415882240; am_len := ELit 2199023255552; am_kind := KNONELAZY |};
    {| am_base := ELit 2147446784; am_len := ELit 268435456; am_kind := KRWLAZY |}];
  a_totsz := 17729664417792;
  a_ylo := 23387528589312;
  a_eager := 16515072;
  a_vis := [(EMd Instr.M_MUL (ELit 4096) (EVar 471), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 454), ELit 8388608);
    (EMd Instr.M_MUL (ELit 4096) (EVar 453), ELit 1048576);
    (EMd Instr.M_MUL (ELit 4096) (EVar 377), ELit 11571200);
    (EMd Instr.M_MUL (ELit 4096) (EVar 310), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 245), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 228), ELit 65536);
    (EMd Instr.M_MUL (ELit 4096) (EVar 227), ELit 4096);
    (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 208)) (EMd Instr.M_MUL (ELit (-4096))
      (EVar 209))) (ELit 137439019008), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 207), ELit 3727360);
    (EMd Instr.M_MUL (ELit 4096) (EVar 78), ELit 65536);
    (ELit 65536, ELit 6057984);
    (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar
      10))) (ELit (-8388608)), EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd
      Instr.M_MUL (ELit (-4096)) (EVar 10))) (ELit 140737496743936))];
  a_ghost := [(EMd Instr.M_MUL (ELit 4096) (EVar 311), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 394), ELit 8192);
    (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 395)) (ELit 4096), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 396), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 397), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 394), ELit 8192);
    (EMd Instr.M_MUL (ELit 4096) (EVar 397), ELit 4096);
    (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 395)) (ELit 4096), ELit 4096);
    (EMd Instr.M_MUL (ELit 4096) (EVar 396), ELit 4096)];
  a_abytes := 2460580864;
  a_brk := EVar 452;
  a_fd := FdStd;
  a_tidset := true |}.

Definition HS_both2 (h : nat) : option acs :=
  match h with | 1%nat => Some HS_both2_1 | 2%nat => Some HS_both2_2 | _ => None end.
