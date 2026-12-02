(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-11: program addresses written as a symbol or section of Symbols.v plus an offset (symaddr), the same numbers on the current plain pin. *)
(* Each converted constant of ZDeflateWalk equals the numeral it replaced, on the current plain pin. *)
From Stdlib Require Import ZArith List. Import ListNotations. Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflateWalk.P Require F_memcpy F_memset Z_drep Z_tr_rod.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Symbols.
Example e1 : F_memcpy.memcpy_entry = 0x28c70 := eq_refl.
Example e2 : F_memset.memset_entry = 0x29074 := eq_refl.
Example e3 : [Z_drep.Z_ZCALLOC; Z_drep.Z_ZCFREE; Z_drep.Z_SL_DESC; Z_drep.Z_SD_DESC; Z_drep.Z_SBL_DESC; Z_drep.RELRO_LO; Z_drep.RELRO_HI] = [0x1afb4; 0x1afc4; 0x2a868; 0x2a888; 0x2a8a8; 0x2a778; 0x2a960] := eq_refl.
Example e4 : Z_drep.Z_ERRMSG_PTRS = [0x103c5; 0x1058f; 0x10347; 0x10431; 0x103b0; 0x102da; 0x10474; 0x10467; 0x10526; 0x10347] := eq_refl.
Example e5 : [Z_tr_rod.Z_DIST_CODE; Z_tr_rod.Z_LENGTH_CODE; Z_tr_rod.Z_STATIC_LTREE; Z_tr_rod.Z_STATIC_DTREE; Z_tr_rod.Z_EXTRA_LBITS; Z_tr_rod.Z_EXTRA_DBITS; Z_tr_rod.Z_BL_ORDER; Z_tr_rod.Z_BASE_LENGTH; Z_tr_rod.Z_BASE_DIST] = [0x11a88; 0x11c88; 0x11d88; 0x12208; 0x12280; 0x122f4; 0x123b8; 0x123cc; 0x12440] := eq_refl.
Example e6 : (Symbols.Plain.Sec.s_note_gnu_build_id / 4096 * 4096 = 0x10000) /\ ((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss + 4095) / 4096 * 4096 = 0x3d000) := conj eq_refl eq_refl.
Example o75_0x29030 : (Symbols.Plain.s_memcpy + 0x3c0)%Z = 0x29030 := eq_refl.
Example o101_0x29004 : (Symbols.Plain.s_memcpy + 0x394)%Z = 0x29004 := eq_refl.
Example o114_0x28ffc : (Symbols.Plain.s_memcpy + 0x38c)%Z = 0x28ffc := eq_refl.
Example o127_0x28fb0 : (Symbols.Plain.s_memcpy + 0x340)%Z = 0x28fb0 := eq_refl.
Example o142_0x28cd8 : (Symbols.Plain.s_memcpy + 0x68)%Z = 0x28cd8 := eq_refl.
Example o155_0x28fa8 : (Symbols.Plain.s_memcpy + 0x338)%Z = 0x28fa8 := eq_refl.
Example o168_0x28cd0 : (Symbols.Plain.s_memcpy + 0x60)%Z = 0x28cd0 := eq_refl.
Example o181_0x28f1c : (Symbols.Plain.s_memcpy + 0x2ac)%Z = 0x28f1c := eq_refl.
Example o202_0x28dec : (Symbols.Plain.s_memcpy + 0x17c)%Z = 0x28dec := eq_refl.
Example o216_0x28dcc : (Symbols.Plain.s_memcpy + 0x15c)%Z = 0x28dcc := eq_refl.
Example o228_0x28d9c : (Symbols.Plain.s_memcpy + 0x12c)%Z = 0x28d9c := eq_refl.
Example o244_0x28d90 : (Symbols.Plain.s_memcpy + 0x120)%Z = 0x28d90 := eq_refl.
Example o258_0x28d14 : (Symbols.Plain.s_memcpy + 0xa4)%Z = 0x28d14 := eq_refl.
Example o282_0x28cf8 : (Symbols.Plain.s_memcpy + 0x88)%Z = 0x28cf8 := eq_refl.
Example o299_0x28e1c : (Symbols.Plain.s_memcpy + 0x1ac)%Z = 0x28e1c := eq_refl.
Example o323_0x28e08 : (Symbols.Plain.s_memcpy + 0x198)%Z = 0x28e08 := eq_refl.
Example o339_0x28eb0 : (Symbols.Plain.s_memcpy + 0x240)%Z = 0x28eb0 := eq_refl.
Example o363_0x28e8c : (Symbols.Plain.s_memcpy + 0x21c)%Z = 0x28e8c := eq_refl.
Example o379_0x28ce4 : (Symbols.Plain.s_memcpy + 0x74)%Z = 0x28ce4 := eq_refl.
Example o393_0x28cc0 : (Symbols.Plain.s_memcpy + 0x50)%Z = 0x28cc0 := eq_refl.
Example o406_0x28cb8 : (Symbols.Plain.s_memcpy + 0x48)%Z = 0x28cb8 := eq_refl.
Example o418_0x28c88 : (Symbols.Plain.s_memcpy + 0x18)%Z = 0x28c88 := eq_refl.
Example o91_0x2914c : (Symbols.Plain.s_memset + 0xd8)%Z = 0x2914c := eq_refl.
