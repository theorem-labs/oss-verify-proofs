(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7_code_21000_21d00.v, SHA-256
   d69d0de36d64886082ccb6be4aae5bb9c6160900eb5562894dcb8f24e13cf792 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7Adler_code.v, SHA-256
   57300d2288e0d843f2405f07e429f73879163f0d25cb0777a7c4ae8433052804; 2 files joined in one, each a module with its old
   name; stated over the image's own segments in place of one run's; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7_code_21000_21d00AndU7Adler_code_2.v,
   SHA-256 d7f0c8b4d599e4c2d346503f7629f297945a54aac7f4c42a1eeee18db8c67630; 2 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7Adler_codeAndU7_code_21000_21d00.v,
   SHA-256 927f97ba89088f4e7a712338216a7d56a472716a04719adfe1452759d138b5d4; with the module paths, addresses and
   instruction words of this target. *)
(* 2 modules, each named after the file that it was; other files name them
   U7Adler_codeAndU7_code_21000_21d00.<module>: U7_code_21000_21d00, U7Adler_code. *)
From Stdlib Require ZArith.ZArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World Require
  TgtO_zlib_uncompress3_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanMemset_code_generalAndC8_2_general2.

Module U7_code_21000_21d00.
Import Stdlib.ZArith.ZArith.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.AsanMemset_code.
(* The numbers in the names are not addresses: in this module's statements F_<n> the address is n + 0x1e8. *)
Definition W_21324 : bv 32 := 0x0035f693.
Lemma F_21324 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2150c : word) = Some W_21324.
Proof. vm_refl. Qed.
Lemma D_21324 : decode_any W_21324 = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21328 : bv 32 := 0x10068863.
Lemma F_21328 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21510 : word) = Some W_21328.
Proof. vm_refl. Qed.
Lemma D_21328 : decode_any W_21328 = Some (Branch BC_EQ 13 0 272, 4%Z).
Proof. vm_refl. Qed.

Definition W_2132c : bv 32 := 0x02060e63.
Lemma F_2132c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21514 : word) = Some W_2132c.
Proof. vm_refl. Qed.
Lemma D_2132c : decode_any W_2132c = Some (Branch BC_EQ 12 0 60, 4%Z).
Proof. vm_refl. Qed.

Definition W_21330 : bv 32 := 0x00158713.
Lemma F_21330 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21518 : word) = Some W_21330.
Proof. vm_refl. Qed.
Lemma D_21330 : decode_any W_21330 = Some (OpImm ALU_ADD 14 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21334 : bv 32 := 0x00100793.
Lemma F_21334 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2151c : word) = Some W_21334.
Proof. vm_refl. Qed.
Lemma D_21334 : decode_any W_21334 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21338 : bv 32 := 0x00050693.
Lemma F_21338 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21520 : word) = Some W_21338.
Proof. vm_refl. Qed.
Lemma D_21338 : decode_any W_21338 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2133c : bv 32 := 0x0005c883.
Lemma F_2133c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21524 : word) = Some W_2133c.
Proof. vm_refl. Qed.
Lemma D_2133c : decode_any W_2133c = Some (Load SZ1 false 17 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21340 : bv 32 := 0x00060813.
Lemma F_21340 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21528 : word) = Some W_21340.
Proof. vm_refl. Qed.
Lemma D_21340 : decode_any W_21340 = Some (OpImm ALU_ADD 16 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21344 : bv 32 := 0x00158593.
Lemma F_21344 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2152c : word) = Some W_21344.
Proof. vm_refl. Qed.
Lemma D_21344 : decode_any W_21344 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21348 : bv 32 := 0x00377293.
Lemma F_21348 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21530 : word) = Some W_21348.
Proof. vm_refl. Qed.
Lemma D_21348 : decode_any W_21348 = Some (OpImm ALU_AND 5 14 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_2134c : bv 32 := 0x01168023.
Lemma F_2134c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21534 : word) = Some W_2134c.
Proof. vm_refl. Qed.
Lemma D_2134c : decode_any W_2134c = Some (Store SZ1 13 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21350 : bv 32 := 0x00168693.
Lemma F_21350 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21538 : word) = Some W_21350.
Proof. vm_refl. Qed.
Lemma D_21350 : decode_any W_21350 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21354 : bv 32 := 0xfff60613.
Lemma F_21354 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2153c : word) = Some W_21354.
Proof. vm_refl. Qed.
Lemma D_21354 : decode_any W_21354 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_21358 : bv 32 := 0x00028a63.
Lemma F_21358 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21540 : word) = Some W_21358.
Proof. vm_refl. Qed.
Lemma D_21358 : decode_any W_21358 = Some (Branch BC_EQ 5 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_2135c : bv 32 := 0x00170713.
Lemma F_2135c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21544 : word) = Some W_2135c.
Proof. vm_refl. Qed.
Lemma D_2135c : decode_any W_2135c = Some (OpImm ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21360 : bv 32 := 0xfcf81ee3.
Lemma F_21360 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21548 : word) = Some W_21360.
Proof. vm_refl. Qed.
Lemma D_21360 : decode_any W_21360 = Some (Branch BC_NE 16 15 8156, 4%Z).
Proof. vm_refl. Qed.

Definition W_21364 : bv 32 := 0x0080006f.
Lemma F_21364 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2154c : word) = Some W_21364.
Proof. vm_refl. Qed.
Lemma D_21364 : decode_any W_21364 = Some (Jal 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21368 : bv 32 := 0x00050693.
Lemma F_21368 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21550 : word) = Some W_21368.
Proof. vm_refl. Qed.
Lemma D_21368 : decode_any W_21368 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2136c : bv 32 := 0x0036f793.
Lemma F_2136c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21554 : word) = Some W_2136c.
Proof. vm_refl. Qed.
Lemma D_2136c : decode_any W_2136c = Some (OpImm ALU_AND 15 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21370 : bv 32 := 0x0c078a63.
Lemma F_21370 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21558 : word) = Some W_21370.
Proof. vm_refl. Qed.
Lemma D_21370 : decode_any W_21370 = Some (Branch BC_EQ 15 0 212, 4%Z).
Proof. vm_refl. Qed.

Definition W_21374 : bv 32 := 0x02000713.
Lemma F_21374 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2155c : word) = Some W_21374.
Proof. vm_refl. Qed.
Lemma D_21374 : decode_any W_21374 = Some (OpImm ALU_ADD 14 0 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_21378 : bv 32 := 0x02e67063.
Lemma F_21378 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21560 : word) = Some W_21378.
Proof. vm_refl. Qed.
Lemma D_21378 : decode_any W_21378 = Some (Branch BC_GEU 12 14 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_2137c : bv 32 := 0x01000713.
Lemma F_2137c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21564 : word) = Some W_2137c.
Proof. vm_refl. Qed.
Lemma D_2137c : decode_any W_2137c = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21380 : bv 32 := 0x24e67863.
Lemma F_21380 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21568 : word) = Some W_21380.
Proof. vm_refl. Qed.
Lemma D_21380 : decode_any W_21380 = Some (Branch BC_GEU 12 14 592, 4%Z).
Proof. vm_refl. Qed.

Definition W_21384 : bv 32 := 0x00867713.
Lemma F_21384 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2156c : word) = Some W_21384.
Proof. vm_refl. Qed.
Lemma D_21384 : decode_any W_21384 = Some (OpImm ALU_AND 14 12 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21388 : bv 32 := 0x2c071e63.
Lemma F_21388 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21570 : word) = Some W_21388.
Proof. vm_refl. Qed.
Lemma D_21388 : decode_any W_21388 = Some (Branch BC_NE 14 0 732, 4%Z).
Proof. vm_refl. Qed.

Definition W_2138c : bv 32 := 0x00467713.
Lemma F_2138c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21574 : word) = Some W_2138c.
Proof. vm_refl. Qed.
Lemma D_2138c : decode_any W_2138c = Some (OpImm ALU_AND 14 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21390 : bv 32 := 0x32071463.
Lemma F_21390 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21578 : word) = Some W_21390.
Proof. vm_refl. Qed.
Lemma D_21390 : decode_any W_21390 = Some (Branch BC_NE 14 0 808, 4%Z).
Proof. vm_refl. Qed.

Definition W_21394 : bv 32 := 0x3500006f.
Lemma F_21394 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2157c : word) = Some W_21394.
Proof. vm_refl. Qed.
Lemma D_21394 : decode_any W_21394 = Some (Jal 0 848, 4%Z).
Proof. vm_refl. Qed.

Definition W_21398 : bv 32 := 0x0005a703.
Lemma F_21398 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21580 : word) = Some W_21398.
Proof. vm_refl. Qed.
Lemma D_21398 : decode_any W_21398 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2139c : bv 32 := 0x00300813.
Lemma F_2139c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21584 : word) = Some W_2139c.
Proof. vm_refl. Qed.
Lemma D_2139c : decode_any W_2139c = Some (OpImm ALU_ADD 16 0 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_213a0 : bv 32 := 0x11078e63.
Lemma F_213a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21588 : word) = Some W_213a0.
Proof. vm_refl. Qed.
Lemma D_213a0 : decode_any W_213a0 = Some (Branch BC_EQ 15 16 284, 4%Z).
Proof. vm_refl. Qed.

Definition W_213a4 : bv 32 := 0x00200813.
Lemma F_213a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2158c : word) = Some W_213a4.
Proof. vm_refl. Qed.
Lemma D_213a4 : decode_any W_213a4 = Some (OpImm ALU_ADD 16 0 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_213a8 : bv 32 := 0x19079c63.
Lemma F_213a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21590 : word) = Some W_213a8.
Proof. vm_refl. Qed.
Lemma D_213a8 : decode_any W_213a8 = Some (Branch BC_NE 15 16 408, 4%Z).
Proof. vm_refl. Qed.

Definition W_213ac : bv 32 := 0x00875793.
Lemma F_213ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21594 : word) = Some W_213ac.
Proof. vm_refl. Qed.
Lemma D_213ac : decode_any W_213ac = Some (ShiftImm ALU_SRL 15 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_213b0 : bv 32 := 0xffe60613.
Lemma F_213b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21598 : word) = Some W_213b0.
Proof. vm_refl. Qed.
Lemma D_213b0 : decode_any W_213b0 = Some (OpImm ALU_ADD 12 12 4094, 4%Z).
Proof. vm_refl. Qed.

Definition W_213b4 : bv 32 := 0x00e68023.
Lemma F_213b4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2159c : word) = Some W_213b4.
Proof. vm_refl. Qed.
Lemma D_213b4 : decode_any W_213b4 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_213b8 : bv 32 := 0x00f680a3.
Lemma F_213b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215a0 : word) = Some W_213b8.
Proof. vm_refl. Qed.
Lemma D_213b8 : decode_any W_213b8 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_213bc : bv 32 := 0x00268693.
Lemma F_213bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215a4 : word) = Some W_213bc.
Proof. vm_refl. Qed.
Lemma D_213bc : decode_any W_213bc = Some (OpImm ALU_ADD 13 13 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_213c0 : bv 32 := 0x01058593.
Lemma F_213c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215a8 : word) = Some W_213c0.
Proof. vm_refl. Qed.
Lemma D_213c0 : decode_any W_213c0 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213c4 : bv 32 := 0x01100793.
Lemma F_213c4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215ac : word) = Some W_213c4.
Proof. vm_refl. Qed.
Lemma D_213c4 : decode_any W_213c4 = Some (OpImm ALU_ADD 15 0 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_213c8 : bv 32 := 0x0107581b.
Lemma F_213c8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215b0 : word) = Some W_213c8.
Proof. vm_refl. Qed.
Lemma D_213c8 : decode_any W_213c8 = Some (ShiftImm32 ALU_SRL 16 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213cc : bv 32 := 0xff45a883.
Lemma F_213cc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215b4 : word) = Some W_213cc.
Proof. vm_refl. Qed.
Lemma D_213cc : decode_any W_213cc = Some (Load SZ4 true 17 11 4084, 4%Z).
Proof. vm_refl. Qed.

Definition W_213d0 : bv 32 := 0xff85a283.
Lemma F_213d0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215b8 : word) = Some W_213d0.
Proof. vm_refl. Qed.
Lemma D_213d0 : decode_any W_213d0 = Some (Load SZ4 true 5 11 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_213d4 : bv 32 := 0xffc5a303.
Lemma F_213d4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215bc : word) = Some W_213d4.
Proof. vm_refl. Qed.
Lemma D_213d4 : decode_any W_213d4 = Some (Load SZ4 true 6 11 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_213d8 : bv 32 := 0x0005a703.
Lemma F_213d8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215c0 : word) = Some W_213d8.
Proof. vm_refl. Qed.
Lemma D_213d8 : decode_any W_213d8 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_213dc : bv 32 := 0x01089393.
Lemma F_213dc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215c4 : word) = Some W_213dc.
Proof. vm_refl. Qed.
Lemma D_213dc : decode_any W_213dc = Some (ShiftImm ALU_SLL 7 17 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213e0 : bv 32 := 0x0108d89b.
Lemma F_213e0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215c8 : word) = Some W_213e0.
Proof. vm_refl. Qed.
Lemma D_213e0 : decode_any W_213e0 = Some (ShiftImm32 ALU_SRL 17 17 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213e4 : bv 32 := 0x0103e833.
Lemma F_213e4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215cc : word) = Some W_213e4.
Proof. vm_refl. Qed.
Lemma D_213e4 : decode_any W_213e4 = Some (Op ALU_OR 16 7 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213e8 : bv 32 := 0x01029393.
Lemma F_213e8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215d0 : word) = Some W_213e8.
Proof. vm_refl. Qed.
Lemma D_213e8 : decode_any W_213e8 = Some (ShiftImm ALU_SLL 7 5 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213ec : bv 32 := 0x0102d29b.
Lemma F_213ec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215d4 : word) = Some W_213ec.
Proof. vm_refl. Qed.
Lemma D_213ec : decode_any W_213ec = Some (ShiftImm32 ALU_SRL 5 5 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213f0 : bv 32 := 0x0113e8b3.
Lemma F_213f0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215d8 : word) = Some W_213f0.
Proof. vm_refl. Qed.
Lemma D_213f0 : decode_any W_213f0 = Some (Op ALU_OR 17 7 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_213f4 : bv 32 := 0x01031393.
Lemma F_213f4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215dc : word) = Some W_213f4.
Proof. vm_refl. Qed.
Lemma D_213f4 : decode_any W_213f4 = Some (ShiftImm ALU_SLL 7 6 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213f8 : bv 32 := 0x0103531b.
Lemma F_213f8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215e0 : word) = Some W_213f8.
Proof. vm_refl. Qed.
Lemma D_213f8 : decode_any W_213f8 = Some (ShiftImm32 ALU_SRL 6 6 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_213fc : bv 32 := 0x0053e2b3.
Lemma F_213fc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215e4 : word) = Some W_213fc.
Proof. vm_refl. Qed.
Lemma D_213fc : decode_any W_213fc = Some (Op ALU_OR 5 7 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_21400 : bv 32 := 0x01071393.
Lemma F_21400 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215e8 : word) = Some W_21400.
Proof. vm_refl. Qed.
Lemma D_21400 : decode_any W_21400 = Some (ShiftImm ALU_SLL 7 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21404 : bv 32 := 0x0063e333.
Lemma F_21404 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215ec : word) = Some W_21404.
Proof. vm_refl. Qed.
Lemma D_21404 : decode_any W_21404 = Some (Op ALU_OR 6 7 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_21408 : bv 32 := 0xff060613.
Lemma F_21408 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215f0 : word) = Some W_21408.
Proof. vm_refl. Qed.
Lemma D_21408 : decode_any W_21408 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_2140c : bv 32 := 0x0106a023.
Lemma F_2140c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215f4 : word) = Some W_2140c.
Proof. vm_refl. Qed.
Lemma D_2140c : decode_any W_2140c = Some (Store SZ4 13 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21410 : bv 32 := 0x0116a223.
Lemma F_21410 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215f8 : word) = Some W_21410.
Proof. vm_refl. Qed.
Lemma D_21410 : decode_any W_21410 = Some (Store SZ4 13 17 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21414 : bv 32 := 0x0056a423.
Lemma F_21414 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x215fc : word) = Some W_21414.
Proof. vm_refl. Qed.
Lemma D_21414 : decode_any W_21414 = Some (Store SZ4 13 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21418 : bv 32 := 0x0066a623.
Lemma F_21418 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21600 : word) = Some W_21418.
Proof. vm_refl. Qed.
Lemma D_21418 : decode_any W_21418 = Some (Store SZ4 13 6 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_2141c : bv 32 := 0x01068693.
Lemma F_2141c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21604 : word) = Some W_2141c.
Proof. vm_refl. Qed.
Lemma D_2141c : decode_any W_2141c = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21420 : bv 32 := 0x01058593.
Lemma F_21420 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21608 : word) = Some W_21420.
Proof. vm_refl. Qed.
Lemma D_21420 : decode_any W_21420 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21424 : bv 32 := 0xfac7e2e3.
Lemma F_21424 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2160c : word) = Some W_21424.
Proof. vm_refl. Qed.
Lemma D_21424 : decode_any W_21424 = Some (Branch BC_LTU 15 12 8100, 4%Z).
Proof. vm_refl. Qed.

Definition W_21428 : bv 32 := 0xff258593.
Lemma F_21428 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21610 : word) = Some W_21428.
Proof. vm_refl. Qed.
Lemma D_21428 : decode_any W_21428 = Some (OpImm ALU_ADD 11 11 4082, 4%Z).
Proof. vm_refl. Qed.

Definition W_2142c : bv 32 := 0x01000713.
Lemma F_2142c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21614 : word) = Some W_2142c.
Proof. vm_refl. Qed.
Lemma D_2142c : decode_any W_2142c = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21430 : bv 32 := 0xf4e66ae3.
Lemma F_21430 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21618 : word) = Some W_21430.
Proof. vm_refl. Qed.
Lemma D_21430 : decode_any W_21430 = Some (Branch BC_LTU 12 14 8020, 4%Z).
Proof. vm_refl. Qed.

Definition W_21434 : bv 32 := 0x19c0006f.
Lemma F_21434 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2161c : word) = Some W_21434.
Proof. vm_refl. Qed.
Lemma D_21434 : decode_any W_21434 = Some (Jal 0 412, 4%Z).
Proof. vm_refl. Qed.

Definition W_21438 : bv 32 := 0x00050693.
Lemma F_21438 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21620 : word) = Some W_21438.
Proof. vm_refl. Qed.
Lemma D_21438 : decode_any W_21438 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2143c : bv 32 := 0x00357793.
Lemma F_2143c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21624 : word) = Some W_2143c.
Proof. vm_refl. Qed.
Lemma D_2143c : decode_any W_2143c = Some (OpImm ALU_AND 15 10 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21440 : bv 32 := 0xf2079ae3.
Lemma F_21440 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21628 : word) = Some W_21440.
Proof. vm_refl. Qed.
Lemma D_21440 : decode_any W_21440 = Some (Branch BC_NE 15 0 7988, 4%Z).
Proof. vm_refl. Qed.

Definition W_21444 : bv 32 := 0x01000713.
Lemma F_21444 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2162c : word) = Some W_21444.
Proof. vm_refl. Qed.
Lemma D_21444 : decode_any W_21444 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21448 : bv 32 := 0x02e66c63.
Lemma F_21448 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21630 : word) = Some W_21448.
Proof. vm_refl. Qed.
Lemma D_21448 : decode_any W_21448 = Some (Branch BC_LTU 12 14 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_2144c : bv 32 := 0x00f00713.
Lemma F_2144c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21634 : word) = Some W_2144c.
Proof. vm_refl. Qed.
Lemma D_2144c : decode_any W_2144c = Some (OpImm ALU_ADD 14 0 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_21450 : bv 32 := 0x0005a783.
Lemma F_21450 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21638 : word) = Some W_21450.
Proof. vm_refl. Qed.
Lemma D_21450 : decode_any W_21450 = Some (Load SZ4 true 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21454 : bv 32 := 0x0045a803.
Lemma F_21454 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2163c : word) = Some W_21454.
Proof. vm_refl. Qed.
Lemma D_21454 : decode_any W_21454 = Some (Load SZ4 true 16 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21458 : bv 32 := 0x0085a883.
Lemma F_21458 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21640 : word) = Some W_21458.
Proof. vm_refl. Qed.
Lemma D_21458 : decode_any W_21458 = Some (Load SZ4 true 17 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_2145c : bv 32 := 0x00c5a283.
Lemma F_2145c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21644 : word) = Some W_2145c.
Proof. vm_refl. Qed.
Lemma D_2145c : decode_any W_2145c = Some (Load SZ4 true 5 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_21460 : bv 32 := 0x01058593.
Lemma F_21460 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21648 : word) = Some W_21460.
Proof. vm_refl. Qed.
Lemma D_21460 : decode_any W_21460 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21464 : bv 32 := 0xff060613.
Lemma F_21464 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2164c : word) = Some W_21464.
Proof. vm_refl. Qed.
Lemma D_21464 : decode_any W_21464 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_21468 : bv 32 := 0x00f6a023.
Lemma F_21468 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21650 : word) = Some W_21468.
Proof. vm_refl. Qed.
Lemma D_21468 : decode_any W_21468 = Some (Store SZ4 13 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2146c : bv 32 := 0x0106a223.
Lemma F_2146c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21654 : word) = Some W_2146c.
Proof. vm_refl. Qed.
Lemma D_2146c : decode_any W_2146c = Some (Store SZ4 13 16 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21470 : bv 32 := 0x0116a423.
Lemma F_21470 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21658 : word) = Some W_21470.
Proof. vm_refl. Qed.
Lemma D_21470 : decode_any W_21470 = Some (Store SZ4 13 17 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21474 : bv 32 := 0x0056a623.
Lemma F_21474 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2165c : word) = Some W_21474.
Proof. vm_refl. Qed.
Lemma D_21474 : decode_any W_21474 = Some (Store SZ4 13 5 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_21478 : bv 32 := 0x01068693.
Lemma F_21478 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21660 : word) = Some W_21478.
Proof. vm_refl. Qed.
Lemma D_21478 : decode_any W_21478 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_2147c : bv 32 := 0xfcc76ae3.
Lemma F_2147c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21664 : word) = Some W_2147c.
Proof. vm_refl. Qed.
Lemma D_2147c : decode_any W_2147c = Some (Branch BC_LTU 14 12 8148, 4%Z).
Proof. vm_refl. Qed.

Definition W_21480 : bv 32 := 0x00800713.
Lemma F_21480 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21668 : word) = Some W_21480.
Proof. vm_refl. Qed.
Lemma D_21480 : decode_any W_21480 = Some (OpImm ALU_ADD 14 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21484 : bv 32 := 0x00e66e63.
Lemma F_21484 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2166c : word) = Some W_21484.
Proof. vm_refl. Qed.
Lemma D_21484 : decode_any W_21484 = Some (Branch BC_LTU 12 14 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_21488 : bv 32 := 0x0005a703.
Lemma F_21488 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21670 : word) = Some W_21488.
Proof. vm_refl. Qed.
Lemma D_21488 : decode_any W_21488 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2148c : bv 32 := 0x0045a783.
Lemma F_2148c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21674 : word) = Some W_2148c.
Proof. vm_refl. Qed.
Lemma D_2148c : decode_any W_2148c = Some (Load SZ4 true 15 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21490 : bv 32 := 0x00e6a023.
Lemma F_21490 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21678 : word) = Some W_21490.
Proof. vm_refl. Qed.
Lemma D_21490 : decode_any W_21490 = Some (Store SZ4 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21494 : bv 32 := 0x00f6a223.
Lemma F_21494 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2167c : word) = Some W_21494.
Proof. vm_refl. Qed.
Lemma D_21494 : decode_any W_21494 = Some (Store SZ4 13 15 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21498 : bv 32 := 0x00868693.
Lemma F_21498 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21680 : word) = Some W_21498.
Proof. vm_refl. Qed.
Lemma D_21498 : decode_any W_21498 = Some (OpImm ALU_ADD 13 13 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_2149c : bv 32 := 0x00858593.
Lemma F_2149c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21684 : word) = Some W_2149c.
Proof. vm_refl. Qed.
Lemma D_2149c : decode_any W_2149c = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_214a0 : bv 32 := 0x00467713.
Lemma F_214a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21688 : word) = Some W_214a0.
Proof. vm_refl. Qed.
Lemma D_214a0 : decode_any W_214a0 = Some (OpImm ALU_AND 14 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_214a4 : bv 32 := 0x24070063.
Lemma F_214a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2168c : word) = Some W_214a4.
Proof. vm_refl. Qed.
Lemma D_214a4 : decode_any W_214a4 = Some (Branch BC_EQ 14 0 576, 4%Z).
Proof. vm_refl. Qed.

Definition W_214a8 : bv 32 := 0x0005a703.
Lemma F_214a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21690 : word) = Some W_214a8.
Proof. vm_refl. Qed.
Lemma D_214a8 : decode_any W_214a8 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_214ac : bv 32 := 0x00458593.
Lemma F_214ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21694 : word) = Some W_214ac.
Proof. vm_refl. Qed.
Lemma D_214ac : decode_any W_214ac = Some (OpImm ALU_ADD 11 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_214b0 : bv 32 := 0x00e6a023.
Lemma F_214b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21698 : word) = Some W_214b0.
Proof. vm_refl. Qed.
Lemma D_214b0 : decode_any W_214b0 = Some (Store SZ4 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_214b4 : bv 32 := 0x00468693.
Lemma F_214b4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2169c : word) = Some W_214b4.
Proof. vm_refl. Qed.
Lemma D_214b4 : decode_any W_214b4 = Some (OpImm ALU_ADD 13 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_214b8 : bv 32 := 0x22c0006f.
Lemma F_214b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216a0 : word) = Some W_214b8.
Proof. vm_refl. Qed.
Lemma D_214b8 : decode_any W_214b8 = Some (Jal 0 556, 4%Z).
Proof. vm_refl. Qed.

Definition W_214bc : bv 32 := 0x00e68023.
Lemma F_214bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216a4 : word) = Some W_214bc.
Proof. vm_refl. Qed.
Lemma D_214bc : decode_any W_214bc = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_214c0 : bv 32 := 0x00168693.
Lemma F_214c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216a8 : word) = Some W_214c0.
Proof. vm_refl. Qed.
Lemma D_214c0 : decode_any W_214c0 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_214c4 : bv 32 := 0xfff60613.
Lemma F_214c4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216ac : word) = Some W_214c4.
Proof. vm_refl. Qed.
Lemma D_214c4 : decode_any W_214c4 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_214c8 : bv 32 := 0x01058593.
Lemma F_214c8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216b0 : word) = Some W_214c8.
Proof. vm_refl. Qed.
Lemma D_214c8 : decode_any W_214c8 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_214cc : bv 32 := 0x01200793.
Lemma F_214cc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216b4 : word) = Some W_214cc.
Proof. vm_refl. Qed.
Lemma D_214cc : decode_any W_214cc = Some (OpImm ALU_ADD 15 0 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_214d0 : bv 32 := 0x0087581b.
Lemma F_214d0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216b8 : word) = Some W_214d0.
Proof. vm_refl. Qed.
Lemma D_214d0 : decode_any W_214d0 = Some (ShiftImm32 ALU_SRL 16 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_214d4 : bv 32 := 0xff45a883.
Lemma F_214d4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216bc : word) = Some W_214d4.
Proof. vm_refl. Qed.
Lemma D_214d4 : decode_any W_214d4 = Some (Load SZ4 true 17 11 4084, 4%Z).
Proof. vm_refl. Qed.

Definition W_214d8 : bv 32 := 0xff85a283.
Lemma F_214d8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216c0 : word) = Some W_214d8.
Proof. vm_refl. Qed.
Lemma D_214d8 : decode_any W_214d8 = Some (Load SZ4 true 5 11 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_214dc : bv 32 := 0xffc5a303.
Lemma F_214dc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216c4 : word) = Some W_214dc.
Proof. vm_refl. Qed.
Lemma D_214dc : decode_any W_214dc = Some (Load SZ4 true 6 11 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_214e0 : bv 32 := 0x0005a703.
Lemma F_214e0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216c8 : word) = Some W_214e0.
Proof. vm_refl. Qed.
Lemma D_214e0 : decode_any W_214e0 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_214e4 : bv 32 := 0x01889393.
Lemma F_214e4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216cc : word) = Some W_214e4.
Proof. vm_refl. Qed.
Lemma D_214e4 : decode_any W_214e4 = Some (ShiftImm ALU_SLL 7 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_214e8 : bv 32 := 0x0088d89b.
Lemma F_214e8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216d0 : word) = Some W_214e8.
Proof. vm_refl. Qed.
Lemma D_214e8 : decode_any W_214e8 = Some (ShiftImm32 ALU_SRL 17 17 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_214ec : bv 32 := 0x0103e833.
Lemma F_214ec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216d4 : word) = Some W_214ec.
Proof. vm_refl. Qed.
Lemma D_214ec : decode_any W_214ec = Some (Op ALU_OR 16 7 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_214f0 : bv 32 := 0x01829393.
Lemma F_214f0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216d8 : word) = Some W_214f0.
Proof. vm_refl. Qed.
Lemma D_214f0 : decode_any W_214f0 = Some (ShiftImm ALU_SLL 7 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_214f4 : bv 32 := 0x0082d29b.
Lemma F_214f4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216dc : word) = Some W_214f4.
Proof. vm_refl. Qed.
Lemma D_214f4 : decode_any W_214f4 = Some (ShiftImm32 ALU_SRL 5 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_214f8 : bv 32 := 0x0113e8b3.
Lemma F_214f8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216e0 : word) = Some W_214f8.
Proof. vm_refl. Qed.
Lemma D_214f8 : decode_any W_214f8 = Some (Op ALU_OR 17 7 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_214fc : bv 32 := 0x01831393.
Lemma F_214fc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216e4 : word) = Some W_214fc.
Proof. vm_refl. Qed.
Lemma D_214fc : decode_any W_214fc = Some (ShiftImm ALU_SLL 7 6 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_21500 : bv 32 := 0x0083531b.
Lemma F_21500 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216e8 : word) = Some W_21500.
Proof. vm_refl. Qed.
Lemma D_21500 : decode_any W_21500 = Some (ShiftImm32 ALU_SRL 6 6 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21504 : bv 32 := 0x0053e2b3.
Lemma F_21504 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216ec : word) = Some W_21504.
Proof. vm_refl. Qed.
Lemma D_21504 : decode_any W_21504 = Some (Op ALU_OR 5 7 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_21508 : bv 32 := 0x01871393.
Lemma F_21508 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216f0 : word) = Some W_21508.
Proof. vm_refl. Qed.
Lemma D_21508 : decode_any W_21508 = Some (ShiftImm ALU_SLL 7 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_2150c : bv 32 := 0x0063e333.
Lemma F_2150c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216f4 : word) = Some W_2150c.
Proof. vm_refl. Qed.
Lemma D_2150c : decode_any W_2150c = Some (Op ALU_OR 6 7 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_21510 : bv 32 := 0xff060613.
Lemma F_21510 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216f8 : word) = Some W_21510.
Proof. vm_refl. Qed.
Lemma D_21510 : decode_any W_21510 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_21514 : bv 32 := 0x0106a023.
Lemma F_21514 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x216fc : word) = Some W_21514.
Proof. vm_refl. Qed.
Lemma D_21514 : decode_any W_21514 = Some (Store SZ4 13 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21518 : bv 32 := 0x0116a223.
Lemma F_21518 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21700 : word) = Some W_21518.
Proof. vm_refl. Qed.
Lemma D_21518 : decode_any W_21518 = Some (Store SZ4 13 17 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_2151c : bv 32 := 0x0056a423.
Lemma F_2151c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21704 : word) = Some W_2151c.
Proof. vm_refl. Qed.
Lemma D_2151c : decode_any W_2151c = Some (Store SZ4 13 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21520 : bv 32 := 0x0066a623.
Lemma F_21520 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21708 : word) = Some W_21520.
Proof. vm_refl. Qed.
Lemma D_21520 : decode_any W_21520 = Some (Store SZ4 13 6 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_21524 : bv 32 := 0x01068693.
Lemma F_21524 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2170c : word) = Some W_21524.
Proof. vm_refl. Qed.
Lemma D_21524 : decode_any W_21524 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21528 : bv 32 := 0x01058593.
Lemma F_21528 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21710 : word) = Some W_21528.
Proof. vm_refl. Qed.
Lemma D_21528 : decode_any W_21528 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_2152c : bv 32 := 0xfac7e2e3.
Lemma F_2152c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21714 : word) = Some W_2152c.
Proof. vm_refl. Qed.
Lemma D_2152c : decode_any W_2152c = Some (Branch BC_LTU 15 12 8100, 4%Z).
Proof. vm_refl. Qed.

Definition W_21530 : bv 32 := 0xff158593.
Lemma F_21530 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21718 : word) = Some W_21530.
Proof. vm_refl. Qed.
Lemma D_21530 : decode_any W_21530 = Some (OpImm ALU_ADD 11 11 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_21534 : bv 32 := 0x01000713.
Lemma F_21534 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2171c : word) = Some W_21534.
Proof. vm_refl. Qed.
Lemma D_21534 : decode_any W_21534 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21538 : bv 32 := 0xe4e666e3.
Lemma F_21538 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21720 : word) = Some W_21538.
Proof. vm_refl. Qed.
Lemma D_21538 : decode_any W_21538 = Some (Branch BC_LTU 12 14 7756, 4%Z).
Proof. vm_refl. Qed.

Definition W_2153c : bv 32 := 0x0940006f.
Lemma F_2153c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21724 : word) = Some W_2153c.
Proof. vm_refl. Qed.
Lemma D_2153c : decode_any W_2153c = Some (Jal 0 148, 4%Z).
Proof. vm_refl. Qed.

Definition W_21540 : bv 32 := 0x00875793.
Lemma F_21540 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21728 : word) = Some W_21540.
Proof. vm_refl. Qed.
Lemma D_21540 : decode_any W_21540 = Some (ShiftImm ALU_SRL 15 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21544 : bv 32 := 0x01075813.
Lemma F_21544 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2172c : word) = Some W_21544.
Proof. vm_refl. Qed.
Lemma D_21544 : decode_any W_21544 = Some (ShiftImm ALU_SRL 16 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21548 : bv 32 := 0xffd60613.
Lemma F_21548 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21730 : word) = Some W_21548.
Proof. vm_refl. Qed.
Lemma D_21548 : decode_any W_21548 = Some (OpImm ALU_ADD 12 12 4093, 4%Z).
Proof. vm_refl. Qed.

Definition W_2154c : bv 32 := 0x00e68023.
Lemma F_2154c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21734 : word) = Some W_2154c.
Proof. vm_refl. Qed.
Lemma D_2154c : decode_any W_2154c = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21550 : bv 32 := 0x00f680a3.
Lemma F_21550 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21738 : word) = Some W_21550.
Proof. vm_refl. Qed.
Lemma D_21550 : decode_any W_21550 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21554 : bv 32 := 0x01068123.
Lemma F_21554 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2173c : word) = Some W_21554.
Proof. vm_refl. Qed.
Lemma D_21554 : decode_any W_21554 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_21558 : bv 32 := 0x00368693.
Lemma F_21558 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21740 : word) = Some W_21558.
Proof. vm_refl. Qed.
Lemma D_21558 : decode_any W_21558 = Some (OpImm ALU_ADD 13 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_2155c : bv 32 := 0x01058593.
Lemma F_2155c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21744 : word) = Some W_2155c.
Proof. vm_refl. Qed.
Lemma D_2155c : decode_any W_2155c = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21560 : bv 32 := 0x01000793.
Lemma F_21560 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21748 : word) = Some W_21560.
Proof. vm_refl. Qed.
Lemma D_21560 : decode_any W_21560 = Some (OpImm ALU_ADD 15 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21564 : bv 32 := 0x0187581b.
Lemma F_21564 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2174c : word) = Some W_21564.
Proof. vm_refl. Qed.
Lemma D_21564 : decode_any W_21564 = Some (ShiftImm32 ALU_SRL 16 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_21568 : bv 32 := 0xff45a883.
Lemma F_21568 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21750 : word) = Some W_21568.
Proof. vm_refl. Qed.
Lemma D_21568 : decode_any W_21568 = Some (Load SZ4 true 17 11 4084, 4%Z).
Proof. vm_refl. Qed.

Definition W_2156c : bv 32 := 0xff85a283.
Lemma F_2156c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21754 : word) = Some W_2156c.
Proof. vm_refl. Qed.
Lemma D_2156c : decode_any W_2156c = Some (Load SZ4 true 5 11 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_21570 : bv 32 := 0xffc5a303.
Lemma F_21570 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21758 : word) = Some W_21570.
Proof. vm_refl. Qed.
Lemma D_21570 : decode_any W_21570 = Some (Load SZ4 true 6 11 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_21574 : bv 32 := 0x0005a703.
Lemma F_21574 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2175c : word) = Some W_21574.
Proof. vm_refl. Qed.
Lemma D_21574 : decode_any W_21574 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21578 : bv 32 := 0x00889393.
Lemma F_21578 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21760 : word) = Some W_21578.
Proof. vm_refl. Qed.
Lemma D_21578 : decode_any W_21578 = Some (ShiftImm ALU_SLL 7 17 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_2157c : bv 32 := 0x0188d89b.
Lemma F_2157c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21764 : word) = Some W_2157c.
Proof. vm_refl. Qed.
Lemma D_2157c : decode_any W_2157c = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_21580 : bv 32 := 0x0103e833.
Lemma F_21580 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21768 : word) = Some W_21580.
Proof. vm_refl. Qed.
Lemma D_21580 : decode_any W_21580 = Some (Op ALU_OR 16 7 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21584 : bv 32 := 0x00829393.
Lemma F_21584 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2176c : word) = Some W_21584.
Proof. vm_refl. Qed.
Lemma D_21584 : decode_any W_21584 = Some (ShiftImm ALU_SLL 7 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21588 : bv 32 := 0x0182d29b.
Lemma F_21588 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21770 : word) = Some W_21588.
Proof. vm_refl. Qed.
Lemma D_21588 : decode_any W_21588 = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_2158c : bv 32 := 0x0113e8b3.
Lemma F_2158c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21774 : word) = Some W_2158c.
Proof. vm_refl. Qed.
Lemma D_2158c : decode_any W_2158c = Some (Op ALU_OR 17 7 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_21590 : bv 32 := 0x00831393.
Lemma F_21590 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21778 : word) = Some W_21590.
Proof. vm_refl. Qed.
Lemma D_21590 : decode_any W_21590 = Some (ShiftImm ALU_SLL 7 6 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21594 : bv 32 := 0x0183531b.
Lemma F_21594 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2177c : word) = Some W_21594.
Proof. vm_refl. Qed.
Lemma D_21594 : decode_any W_21594 = Some (ShiftImm32 ALU_SRL 6 6 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_21598 : bv 32 := 0x0053e2b3.
Lemma F_21598 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21780 : word) = Some W_21598.
Proof. vm_refl. Qed.
Lemma D_21598 : decode_any W_21598 = Some (Op ALU_OR 5 7 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_2159c : bv 32 := 0x00871393.
Lemma F_2159c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21784 : word) = Some W_2159c.
Proof. vm_refl. Qed.
Lemma D_2159c : decode_any W_2159c = Some (ShiftImm ALU_SLL 7 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_215a0 : bv 32 := 0x0063e333.
Lemma F_215a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21788 : word) = Some W_215a0.
Proof. vm_refl. Qed.
Lemma D_215a0 : decode_any W_215a0 = Some (Op ALU_OR 6 7 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_215a4 : bv 32 := 0xff060613.
Lemma F_215a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2178c : word) = Some W_215a4.
Proof. vm_refl. Qed.
Lemma D_215a4 : decode_any W_215a4 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_215a8 : bv 32 := 0x0106a023.
Lemma F_215a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21790 : word) = Some W_215a8.
Proof. vm_refl. Qed.
Lemma D_215a8 : decode_any W_215a8 = Some (Store SZ4 13 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_215ac : bv 32 := 0x0116a223.
Lemma F_215ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21794 : word) = Some W_215ac.
Proof. vm_refl. Qed.
Lemma D_215ac : decode_any W_215ac = Some (Store SZ4 13 17 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_215b0 : bv 32 := 0x0056a423.
Lemma F_215b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21798 : word) = Some W_215b0.
Proof. vm_refl. Qed.
Lemma D_215b0 : decode_any W_215b0 = Some (Store SZ4 13 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_215b4 : bv 32 := 0x0066a623.
Lemma F_215b4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2179c : word) = Some W_215b4.
Proof. vm_refl. Qed.
Lemma D_215b4 : decode_any W_215b4 = Some (Store SZ4 13 6 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_215b8 : bv 32 := 0x01068693.
Lemma F_215b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217a0 : word) = Some W_215b8.
Proof. vm_refl. Qed.
Lemma D_215b8 : decode_any W_215b8 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_215bc : bv 32 := 0x01058593.
Lemma F_215bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217a4 : word) = Some W_215bc.
Proof. vm_refl. Qed.
Lemma D_215bc : decode_any W_215bc = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_215c0 : bv 32 := 0xfac7e2e3.
Lemma F_215c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217a8 : word) = Some W_215c0.
Proof. vm_refl. Qed.
Lemma D_215c0 : decode_any W_215c0 = Some (Branch BC_LTU 15 12 8100, 4%Z).
Proof. vm_refl. Qed.

Definition W_215c4 : bv 32 := 0xff358593.
Lemma F_215c4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217ac : word) = Some W_215c4.
Proof. vm_refl. Qed.
Lemma D_215c4 : decode_any W_215c4 = Some (OpImm ALU_ADD 11 11 4083, 4%Z).
Proof. vm_refl. Qed.

Definition W_215c8 : bv 32 := 0x01000713.
Lemma F_215c8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217b0 : word) = Some W_215c8.
Proof. vm_refl. Qed.
Lemma D_215c8 : decode_any W_215c8 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_215cc : bv 32 := 0xdae66ce3.
Lemma F_215cc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217b4 : word) = Some W_215cc.
Proof. vm_refl. Qed.
Lemma D_215cc : decode_any W_215cc = Some (Branch BC_LTU 12 14 7608, 4%Z).
Proof. vm_refl. Qed.

Definition W_215d0 : bv 32 := 0x0005c703.
Lemma F_215d0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217b8 : word) = Some W_215d0.
Proof. vm_refl. Qed.
Lemma D_215d0 : decode_any W_215d0 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_215d4 : bv 32 := 0x0015c783.
Lemma F_215d4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217bc : word) = Some W_215d4.
Proof. vm_refl. Qed.
Lemma D_215d4 : decode_any W_215d4 = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_215d8 : bv 32 := 0x0025c803.
Lemma F_215d8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217c0 : word) = Some W_215d8.
Proof. vm_refl. Qed.
Lemma D_215d8 : decode_any W_215d8 = Some (Load SZ1 false 16 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_215dc : bv 32 := 0x0035c883.
Lemma F_215dc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217c4 : word) = Some W_215dc.
Proof. vm_refl. Qed.
Lemma D_215dc : decode_any W_215dc = Some (Load SZ1 false 17 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_215e0 : bv 32 := 0x0045c283.
Lemma F_215e0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217c8 : word) = Some W_215e0.
Proof. vm_refl. Qed.
Lemma D_215e0 : decode_any W_215e0 = Some (Load SZ1 false 5 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_215e4 : bv 32 := 0x0055c303.
Lemma F_215e4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217cc : word) = Some W_215e4.
Proof. vm_refl. Qed.
Lemma D_215e4 : decode_any W_215e4 = Some (Load SZ1 false 6 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_215e8 : bv 32 := 0x0065c383.
Lemma F_215e8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217d0 : word) = Some W_215e8.
Proof. vm_refl. Qed.
Lemma D_215e8 : decode_any W_215e8 = Some (Load SZ1 false 7 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_215ec : bv 32 := 0x0075ce03.
Lemma F_215ec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217d4 : word) = Some W_215ec.
Proof. vm_refl. Qed.
Lemma D_215ec : decode_any W_215ec = Some (Load SZ1 false 28 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_215f0 : bv 32 := 0x00e68023.
Lemma F_215f0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217d8 : word) = Some W_215f0.
Proof. vm_refl. Qed.
Lemma D_215f0 : decode_any W_215f0 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_215f4 : bv 32 := 0x00f680a3.
Lemma F_215f4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217dc : word) = Some W_215f4.
Proof. vm_refl. Qed.
Lemma D_215f4 : decode_any W_215f4 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_215f8 : bv 32 := 0x01068123.
Lemma F_215f8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217e0 : word) = Some W_215f8.
Proof. vm_refl. Qed.
Lemma D_215f8 : decode_any W_215f8 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_215fc : bv 32 := 0x011681a3.
Lemma F_215fc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217e4 : word) = Some W_215fc.
Proof. vm_refl. Qed.
Lemma D_215fc : decode_any W_215fc = Some (Store SZ1 13 17 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21600 : bv 32 := 0x0085c703.
Lemma F_21600 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217e8 : word) = Some W_21600.
Proof. vm_refl. Qed.
Lemma D_21600 : decode_any W_21600 = Some (Load SZ1 false 14 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21604 : bv 32 := 0x0095c783.
Lemma F_21604 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217ec : word) = Some W_21604.
Proof. vm_refl. Qed.
Lemma D_21604 : decode_any W_21604 = Some (Load SZ1 false 15 11 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_21608 : bv 32 := 0x00a5c803.
Lemma F_21608 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217f0 : word) = Some W_21608.
Proof. vm_refl. Qed.
Lemma D_21608 : decode_any W_21608 = Some (Load SZ1 false 16 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_2160c : bv 32 := 0x00b5c883.
Lemma F_2160c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217f4 : word) = Some W_2160c.
Proof. vm_refl. Qed.
Lemma D_2160c : decode_any W_2160c = Some (Load SZ1 false 17 11 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_21610 : bv 32 := 0x00568223.
Lemma F_21610 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217f8 : word) = Some W_21610.
Proof. vm_refl. Qed.
Lemma D_21610 : decode_any W_21610 = Some (Store SZ1 13 5 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21614 : bv 32 := 0x006682a3.
Lemma F_21614 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x217fc : word) = Some W_21614.
Proof. vm_refl. Qed.
Lemma D_21614 : decode_any W_21614 = Some (Store SZ1 13 6 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_21618 : bv 32 := 0x00768323.
Lemma F_21618 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21800 : word) = Some W_21618.
Proof. vm_refl. Qed.
Lemma D_21618 : decode_any W_21618 = Some (Store SZ1 13 7 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_2161c : bv 32 := 0x01c683a3.
Lemma F_2161c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21804 : word) = Some W_2161c.
Proof. vm_refl. Qed.
Lemma D_2161c : decode_any W_2161c = Some (Store SZ1 13 28 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_21620 : bv 32 := 0x00c5c283.
Lemma F_21620 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21808 : word) = Some W_21620.
Proof. vm_refl. Qed.
Lemma D_21620 : decode_any W_21620 = Some (Load SZ1 false 5 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_21624 : bv 32 := 0x00d5c303.
Lemma F_21624 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2180c : word) = Some W_21624.
Proof. vm_refl. Qed.
Lemma D_21624 : decode_any W_21624 = Some (Load SZ1 false 6 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_21628 : bv 32 := 0x00e5c383.
Lemma F_21628 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21810 : word) = Some W_21628.
Proof. vm_refl. Qed.
Lemma D_21628 : decode_any W_21628 = Some (Load SZ1 false 7 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_2162c : bv 32 := 0x00f5ce03.
Lemma F_2162c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21814 : word) = Some W_2162c.
Proof. vm_refl. Qed.
Lemma D_2162c : decode_any W_2162c = Some (Load SZ1 false 28 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_21630 : bv 32 := 0x01058593.
Lemma F_21630 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21818 : word) = Some W_21630.
Proof. vm_refl. Qed.
Lemma D_21630 : decode_any W_21630 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21634 : bv 32 := 0x00e68423.
Lemma F_21634 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2181c : word) = Some W_21634.
Proof. vm_refl. Qed.
Lemma D_21634 : decode_any W_21634 = Some (Store SZ1 13 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21638 : bv 32 := 0x00f684a3.
Lemma F_21638 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21820 : word) = Some W_21638.
Proof. vm_refl. Qed.
Lemma D_21638 : decode_any W_21638 = Some (Store SZ1 13 15 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_2163c : bv 32 := 0x01068523.
Lemma F_2163c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21824 : word) = Some W_2163c.
Proof. vm_refl. Qed.
Lemma D_2163c : decode_any W_2163c = Some (Store SZ1 13 16 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_21640 : bv 32 := 0x011685a3.
Lemma F_21640 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21828 : word) = Some W_21640.
Proof. vm_refl. Qed.
Lemma D_21640 : decode_any W_21640 = Some (Store SZ1 13 17 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_21644 : bv 32 := 0x01068713.
Lemma F_21644 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2182c : word) = Some W_21644.
Proof. vm_refl. Qed.
Lemma D_21644 : decode_any W_21644 = Some (OpImm ALU_ADD 14 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_21648 : bv 32 := 0x00568623.
Lemma F_21648 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21830 : word) = Some W_21648.
Proof. vm_refl. Qed.
Lemma D_21648 : decode_any W_21648 = Some (Store SZ1 13 5 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_2164c : bv 32 := 0x006686a3.
Lemma F_2164c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21834 : word) = Some W_2164c.
Proof. vm_refl. Qed.
Lemma D_2164c : decode_any W_2164c = Some (Store SZ1 13 6 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_21650 : bv 32 := 0x00768723.
Lemma F_21650 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21838 : word) = Some W_21650.
Proof. vm_refl. Qed.
Lemma D_21650 : decode_any W_21650 = Some (Store SZ1 13 7 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_21654 : bv 32 := 0x01c687a3.
Lemma F_21654 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2183c : word) = Some W_21654.
Proof. vm_refl. Qed.
Lemma D_21654 : decode_any W_21654 = Some (Store SZ1 13 28 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_21658 : bv 32 := 0x00070693.
Lemma F_21658 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21840 : word) = Some W_21658.
Proof. vm_refl. Qed.
Lemma D_21658 : decode_any W_21658 = Some (OpImm ALU_ADD 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2165c : bv 32 := 0x00867713.
Lemma F_2165c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21844 : word) = Some W_2165c.
Proof. vm_refl. Qed.
Lemma D_2165c : decode_any W_2165c = Some (OpImm ALU_AND 14 12 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21660 : bv 32 := 0xd20706e3.
Lemma F_21660 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21848 : word) = Some W_21660.
Proof. vm_refl. Qed.
Lemma D_21660 : decode_any W_21660 = Some (Branch BC_EQ 14 0 7468, 4%Z).
Proof. vm_refl. Qed.

Definition W_21664 : bv 32 := 0x0005c703.
Lemma F_21664 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2184c : word) = Some W_21664.
Proof. vm_refl. Qed.
Lemma D_21664 : decode_any W_21664 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21668 : bv 32 := 0x0015c783.
Lemma F_21668 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21850 : word) = Some W_21668.
Proof. vm_refl. Qed.
Lemma D_21668 : decode_any W_21668 = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_2166c : bv 32 := 0x0025c803.
Lemma F_2166c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21854 : word) = Some W_2166c.
Proof. vm_refl. Qed.
Lemma D_2166c : decode_any W_2166c = Some (Load SZ1 false 16 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_21670 : bv 32 := 0x0035c883.
Lemma F_21670 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21858 : word) = Some W_21670.
Proof. vm_refl. Qed.
Lemma D_21670 : decode_any W_21670 = Some (Load SZ1 false 17 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21674 : bv 32 := 0x0045c283.
Lemma F_21674 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2185c : word) = Some W_21674.
Proof. vm_refl. Qed.
Lemma D_21674 : decode_any W_21674 = Some (Load SZ1 false 5 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_21678 : bv 32 := 0x0055c303.
Lemma F_21678 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21860 : word) = Some W_21678.
Proof. vm_refl. Qed.
Lemma D_21678 : decode_any W_21678 = Some (Load SZ1 false 6 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_2167c : bv 32 := 0x0065c383.
Lemma F_2167c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21864 : word) = Some W_2167c.
Proof. vm_refl. Qed.
Lemma D_2167c : decode_any W_2167c = Some (Load SZ1 false 7 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_21680 : bv 32 := 0x0075ce03.
Lemma F_21680 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21868 : word) = Some W_21680.
Proof. vm_refl. Qed.
Lemma D_21680 : decode_any W_21680 = Some (Load SZ1 false 28 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_21684 : bv 32 := 0x00858593.
Lemma F_21684 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2186c : word) = Some W_21684.
Proof. vm_refl. Qed.
Lemma D_21684 : decode_any W_21684 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21688 : bv 32 := 0x00e68023.
Lemma F_21688 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21870 : word) = Some W_21688.
Proof. vm_refl. Qed.
Lemma D_21688 : decode_any W_21688 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2168c : bv 32 := 0x00f680a3.
Lemma F_2168c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21874 : word) = Some W_2168c.
Proof. vm_refl. Qed.
Lemma D_2168c : decode_any W_2168c = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21690 : bv 32 := 0x01068123.
Lemma F_21690 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21878 : word) = Some W_21690.
Proof. vm_refl. Qed.
Lemma D_21690 : decode_any W_21690 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_21694 : bv 32 := 0x011681a3.
Lemma F_21694 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2187c : word) = Some W_21694.
Proof. vm_refl. Qed.
Lemma D_21694 : decode_any W_21694 = Some (Store SZ1 13 17 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21698 : bv 32 := 0x00868713.
Lemma F_21698 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21880 : word) = Some W_21698.
Proof. vm_refl. Qed.
Lemma D_21698 : decode_any W_21698 = Some (OpImm ALU_ADD 14 13 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_2169c : bv 32 := 0x00568223.
Lemma F_2169c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21884 : word) = Some W_2169c.
Proof. vm_refl. Qed.
Lemma D_2169c : decode_any W_2169c = Some (Store SZ1 13 5 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_216a0 : bv 32 := 0x006682a3.
Lemma F_216a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21888 : word) = Some W_216a0.
Proof. vm_refl. Qed.
Lemma D_216a0 : decode_any W_216a0 = Some (Store SZ1 13 6 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_216a4 : bv 32 := 0x00768323.
Lemma F_216a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2188c : word) = Some W_216a4.
Proof. vm_refl. Qed.
Lemma D_216a4 : decode_any W_216a4 = Some (Store SZ1 13 7 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_216a8 : bv 32 := 0x01c683a3.
Lemma F_216a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21890 : word) = Some W_216a8.
Proof. vm_refl. Qed.
Lemma D_216a8 : decode_any W_216a8 = Some (Store SZ1 13 28 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_216ac : bv 32 := 0x00070693.
Lemma F_216ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21894 : word) = Some W_216ac.
Proof. vm_refl. Qed.
Lemma D_216ac : decode_any W_216ac = Some (OpImm ALU_ADD 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_216b0 : bv 32 := 0x00467713.
Lemma F_216b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21898 : word) = Some W_216b0.
Proof. vm_refl. Qed.
Lemma D_216b0 : decode_any W_216b0 = Some (OpImm ALU_AND 14 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_216b4 : bv 32 := 0x02070863.
Lemma F_216b4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2189c : word) = Some W_216b4.
Proof. vm_refl. Qed.
Lemma D_216b4 : decode_any W_216b4 = Some (Branch BC_EQ 14 0 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_216b8 : bv 32 := 0x0005c703.
Lemma F_216b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218a0 : word) = Some W_216b8.
Proof. vm_refl. Qed.
Lemma D_216b8 : decode_any W_216b8 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_216bc : bv 32 := 0x0015c783.
Lemma F_216bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218a4 : word) = Some W_216bc.
Proof. vm_refl. Qed.
Lemma D_216bc : decode_any W_216bc = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_216c0 : bv 32 := 0x0025c803.
Lemma F_216c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218a8 : word) = Some W_216c0.
Proof. vm_refl. Qed.
Lemma D_216c0 : decode_any W_216c0 = Some (Load SZ1 false 16 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_216c4 : bv 32 := 0x0035c883.
Lemma F_216c4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218ac : word) = Some W_216c4.
Proof. vm_refl. Qed.
Lemma D_216c4 : decode_any W_216c4 = Some (Load SZ1 false 17 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_216c8 : bv 32 := 0x00458593.
Lemma F_216c8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218b0 : word) = Some W_216c8.
Proof. vm_refl. Qed.
Lemma D_216c8 : decode_any W_216c8 = Some (OpImm ALU_ADD 11 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_216cc : bv 32 := 0x00468293.
Lemma F_216cc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218b4 : word) = Some W_216cc.
Proof. vm_refl. Qed.
Lemma D_216cc : decode_any W_216cc = Some (OpImm ALU_ADD 5 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_216d0 : bv 32 := 0x00e68023.
Lemma F_216d0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218b8 : word) = Some W_216d0.
Proof. vm_refl. Qed.
Lemma D_216d0 : decode_any W_216d0 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_216d4 : bv 32 := 0x00f680a3.
Lemma F_216d4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218bc : word) = Some W_216d4.
Proof. vm_refl. Qed.
Lemma D_216d4 : decode_any W_216d4 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_216d8 : bv 32 := 0x01068123.
Lemma F_216d8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218c0 : word) = Some W_216d8.
Proof. vm_refl. Qed.
Lemma D_216d8 : decode_any W_216d8 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_216dc : bv 32 := 0x011681a3.
Lemma F_216dc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218c4 : word) = Some W_216dc.
Proof. vm_refl. Qed.
Lemma D_216dc : decode_any W_216dc = Some (Store SZ1 13 17 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_216e0 : bv 32 := 0x00028693.
Lemma F_216e0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218c8 : word) = Some W_216e0.
Proof. vm_refl. Qed.
Lemma D_216e0 : decode_any W_216e0 = Some (OpImm ALU_ADD 13 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_216e4 : bv 32 := 0x00267713.
Lemma F_216e4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218cc : word) = Some W_216e4.
Proof. vm_refl. Qed.
Lemma D_216e4 : decode_any W_216e4 = Some (OpImm ALU_AND 14 12 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_216e8 : bv 32 := 0x00071863.
Lemma F_216e8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218d0 : word) = Some W_216e8.
Proof. vm_refl. Qed.
Lemma D_216e8 : decode_any W_216e8 = Some (Branch BC_NE 14 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_216ec : bv 32 := 0x00167613.
Lemma F_216ec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218d4 : word) = Some W_216ec.
Proof. vm_refl. Qed.
Lemma D_216ec : decode_any W_216ec = Some (OpImm ALU_AND 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_216f0 : bv 32 := 0x02061663.
Lemma F_216f0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218d8 : word) = Some W_216f0.
Proof. vm_refl. Qed.
Lemma D_216f0 : decode_any W_216f0 = Some (Branch BC_NE 12 0 44, 4%Z).
Proof. vm_refl. Qed.

Definition W_216f4 : bv 32 := 0x00008067.
Lemma F_216f4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218dc : word) = Some W_216f4.
Proof. vm_refl. Qed.
Lemma D_216f4 : decode_any W_216f4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_216f8 : bv 32 := 0x0005c703.
Lemma F_216f8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218e0 : word) = Some W_216f8.
Proof. vm_refl. Qed.
Lemma D_216f8 : decode_any W_216f8 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_216fc : bv 32 := 0x0015c783.
Lemma F_216fc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218e4 : word) = Some W_216fc.
Proof. vm_refl. Qed.
Lemma D_216fc : decode_any W_216fc = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21700 : bv 32 := 0x00258593.
Lemma F_21700 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218e8 : word) = Some W_21700.
Proof. vm_refl. Qed.
Lemma D_21700 : decode_any W_21700 = Some (OpImm ALU_ADD 11 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_21704 : bv 32 := 0x00268813.
Lemma F_21704 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218ec : word) = Some W_21704.
Proof. vm_refl. Qed.
Lemma D_21704 : decode_any W_21704 = Some (OpImm ALU_ADD 16 13 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_21708 : bv 32 := 0x00e68023.
Lemma F_21708 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218f0 : word) = Some W_21708.
Proof. vm_refl. Qed.
Lemma D_21708 : decode_any W_21708 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_2170c : bv 32 := 0x00f680a3.
Lemma F_2170c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218f4 : word) = Some W_2170c.
Proof. vm_refl. Qed.
Lemma D_2170c : decode_any W_2170c = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21710 : bv 32 := 0x00080693.
Lemma F_21710 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218f8 : word) = Some W_21710.
Proof. vm_refl. Qed.
Lemma D_21710 : decode_any W_21710 = Some (OpImm ALU_ADD 13 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21714 : bv 32 := 0x00167613.
Lemma F_21714 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x218fc : word) = Some W_21714.
Proof. vm_refl. Qed.
Lemma D_21714 : decode_any W_21714 = Some (OpImm ALU_AND 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21718 : bv 32 := 0xfc060ee3.
Lemma F_21718 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21900 : word) = Some W_21718.
Proof. vm_refl. Qed.
Lemma D_21718 : decode_any W_21718 = Some (Branch BC_EQ 12 0 8156, 4%Z).
Proof. vm_refl. Qed.

Definition W_2171c : bv 32 := 0x0005c583.
Lemma F_2171c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21904 : word) = Some W_2171c.
Proof. vm_refl. Qed.
Lemma D_2171c : decode_any W_2171c = Some (Load SZ1 false 11 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21720 : bv 32 := 0x00b68023.
Lemma F_21720 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21908 : word) = Some W_21720.
Proof. vm_refl. Qed.
Lemma D_21720 : decode_any W_21720 = Some (Store SZ1 13 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21724 : bv 32 := 0x00008067.
Lemma F_21724 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2190c : word) = Some W_21724.
Proof. vm_refl. Qed.
Lemma D_21724 : decode_any W_21724 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21728 : bv 32 := 0x0e060a63.
Lemma F_21728 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21910 : word) = Some W_21728.
Proof. vm_refl. Qed.
Lemma D_21728 : decode_any W_21728 = Some (Branch BC_EQ 12 0 244, 4%Z).
Proof. vm_refl. Qed.

Definition W_2172c : bv 32 := 0x00b50023.
Lemma F_2172c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21914 : word) = Some W_2172c.
Proof. vm_refl. Qed.
Lemma D_2172c : decode_any W_2172c = Some (Store SZ1 10 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21730 : bv 32 := 0x00c506b3.
Lemma F_21730 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21918 : word) = Some W_21730.
Proof. vm_refl. Qed.
Lemma D_21730 : decode_any W_21730 = Some (Op ALU_ADD 13 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_21734 : bv 32 := 0x00300713.
Lemma F_21734 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2191c : word) = Some W_21734.
Proof. vm_refl. Qed.
Lemma D_21734 : decode_any W_21734 = Some (OpImm ALU_ADD 14 0 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21738 : bv 32 := 0xfeb68fa3.
Lemma F_21738 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21920 : word) = Some W_21738.
Proof. vm_refl. Qed.
Lemma D_21738 : decode_any W_21738 = Some (Store SZ1 13 11 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_2173c : bv 32 := 0x0ee66063.
Lemma F_2173c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21924 : word) = Some W_2173c.
Proof. vm_refl. Qed.
Lemma D_2173c : decode_any W_2173c = Some (Branch BC_LTU 12 14 224, 4%Z).
Proof. vm_refl. Qed.

Definition W_21740 : bv 32 := 0x00b500a3.
Lemma F_21740 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21928 : word) = Some W_21740.
Proof. vm_refl. Qed.
Lemma D_21740 : decode_any W_21740 = Some (Store SZ1 10 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_21744 : bv 32 := 0x00b50123.
Lemma F_21744 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2192c : word) = Some W_21744.
Proof. vm_refl. Qed.
Lemma D_21744 : decode_any W_21744 = Some (Store SZ1 10 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_21748 : bv 32 := 0x00700713.
Lemma F_21748 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21930 : word) = Some W_21748.
Proof. vm_refl. Qed.
Lemma D_21748 : decode_any W_21748 = Some (OpImm ALU_ADD 14 0 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_2174c : bv 32 := 0xfeb68ea3.
Lemma F_2174c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21934 : word) = Some W_2174c.
Proof. vm_refl. Qed.
Lemma D_2174c : decode_any W_2174c = Some (Store SZ1 13 11 4093, 4%Z).
Proof. vm_refl. Qed.

Definition W_21750 : bv 32 := 0xfeb68f23.
Lemma F_21750 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21938 : word) = Some W_21750.
Proof. vm_refl. Qed.
Lemma D_21750 : decode_any W_21750 = Some (Store SZ1 13 11 4094, 4%Z).
Proof. vm_refl. Qed.

Definition W_21754 : bv 32 := 0x0ce66463.
Lemma F_21754 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2193c : word) = Some W_21754.
Proof. vm_refl. Qed.
Lemma D_21754 : decode_any W_21754 = Some (Branch BC_LTU 12 14 200, 4%Z).
Proof. vm_refl. Qed.

Definition W_21758 : bv 32 := 0x00b501a3.
Lemma F_21758 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21940 : word) = Some W_21758.
Proof. vm_refl. Qed.
Lemma D_21758 : decode_any W_21758 = Some (Store SZ1 10 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_2175c : bv 32 := 0x00900793.
Lemma F_2175c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21944 : word) = Some W_2175c.
Proof. vm_refl. Qed.
Lemma D_2175c : decode_any W_2175c = Some (OpImm ALU_ADD 15 0 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_21760 : bv 32 := 0xfeb68e23.
Lemma F_21760 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21948 : word) = Some W_21760.
Proof. vm_refl. Qed.
Lemma D_21760 : decode_any W_21760 = Some (Store SZ1 13 11 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_21764 : bv 32 := 0x0af66c63.
Lemma F_21764 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2194c : word) = Some W_21764.
Proof. vm_refl. Qed.
Lemma D_21764 : decode_any W_21764 = Some (Branch BC_LTU 12 15 184, 4%Z).
Proof. vm_refl. Qed.

Definition W_21768 : bv 32 := 0x40a006bb.
Lemma F_21768 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21950 : word) = Some W_21768.
Proof. vm_refl. Qed.
Lemma D_21768 : decode_any W_21768 = Some (Op32 ALU_SUB 13 0 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_2176c : bv 32 := 0x03859813.
Lemma F_2176c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21954 : word) = Some W_2176c.
Proof. vm_refl. Qed.
Lemma D_2176c : decode_any W_2176c = Some (ShiftImm ALU_SLL 16 11 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_21770 : bv 32 := 0x101015b7.
Lemma F_21770 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21958 : word) = Some W_21770.
Proof. vm_refl. Qed.
Lemma D_21770 : decode_any W_21770 = Some (Lui 11 65793, 4%Z).
Proof. vm_refl. Qed.

Definition W_21774 : bv 32 := 0x0036f693.
Lemma F_21774 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2195c : word) = Some W_21774.
Proof. vm_refl. Qed.
Lemma D_21774 : decode_any W_21774 = Some (OpImm ALU_AND 13 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_21778 : bv 32 := 0x00459713.
Lemma F_21778 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21960 : word) = Some W_21778.
Proof. vm_refl. Qed.
Lemma D_21778 : decode_any W_21778 = Some (ShiftImm ALU_SLL 14 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_2177c : bv 32 := 0x40d60633.
Lemma F_2177c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21964 : word) = Some W_2177c.
Proof. vm_refl. Qed.
Lemma D_2177c : decode_any W_2177c = Some (Op ALU_SUB 12 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_21780 : bv 32 := 0x00d505b3.
Lemma F_21780 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21968 : word) = Some W_21780.
Proof. vm_refl. Qed.
Lemma D_21780 : decode_any W_21780 = Some (Op ALU_ADD 11 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_21784 : bv 32 := 0x10070693.
Lemma F_21784 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2196c : word) = Some W_21784.
Proof. vm_refl. Qed.
Lemma D_21784 : decode_any W_21784 = Some (OpImm ALU_ADD 13 14 256, 4%Z).
Proof. vm_refl. Qed.

Definition W_21788 : bv 32 := 0xffc67713.
Lemma F_21788 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21970 : word) = Some W_21788.
Proof. vm_refl. Qed.
Lemma D_21788 : decode_any W_21788 = Some (OpImm ALU_AND 14 12 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_2178c : bv 32 := 0x02d83633.
Lemma F_2178c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21974 : word) = Some W_2178c.
Proof. vm_refl. Qed.
Lemma D_2178c : decode_any W_2178c = Some (Mul M_MULHU 12 16 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_21790 : bv 32 := 0x00c5a023.
Lemma F_21790 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21978 : word) = Some W_21790.
Proof. vm_refl. Qed.
Lemma D_21790 : decode_any W_21790 = Some (Store SZ4 11 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21794 : bv 32 := 0x00e586b3.
Lemma F_21794 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2197c : word) = Some W_21794.
Proof. vm_refl. Qed.
Lemma D_21794 : decode_any W_21794 = Some (Op ALU_ADD 13 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_21798 : bv 32 := 0xfec6ae23.
Lemma F_21798 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21980 : word) = Some W_21798.
Proof. vm_refl. Qed.
Lemma D_21798 : decode_any W_21798 = Some (Store SZ4 13 12 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_2179c : bv 32 := 0x08f76063.
Lemma F_2179c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21984 : word) = Some W_2179c.
Proof. vm_refl. Qed.
Lemma D_2179c : decode_any W_2179c = Some (Branch BC_LTU 14 15 128, 4%Z).
Proof. vm_refl. Qed.

Definition W_217a0 : bv 32 := 0x00c5a223.
Lemma F_217a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21988 : word) = Some W_217a0.
Proof. vm_refl. Qed.
Lemma D_217a0 : decode_any W_217a0 = Some (Store SZ4 11 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_217a4 : bv 32 := 0x00c5a423.
Lemma F_217a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2198c : word) = Some W_217a4.
Proof. vm_refl. Qed.
Lemma D_217a4 : decode_any W_217a4 = Some (Store SZ4 11 12 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_217a8 : bv 32 := 0x01900793.
Lemma F_217a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21990 : word) = Some W_217a8.
Proof. vm_refl. Qed.
Lemma D_217a8 : decode_any W_217a8 = Some (OpImm ALU_ADD 15 0 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_217ac : bv 32 := 0xfec6aa23.
Lemma F_217ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21994 : word) = Some W_217ac.
Proof. vm_refl. Qed.
Lemma D_217ac : decode_any W_217ac = Some (Store SZ4 13 12 4084, 4%Z).
Proof. vm_refl. Qed.

Definition W_217b0 : bv 32 := 0xfec6ac23.
Lemma F_217b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21998 : word) = Some W_217b0.
Proof. vm_refl. Qed.
Lemma D_217b0 : decode_any W_217b0 = Some (Store SZ4 13 12 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_217b4 : bv 32 := 0x06f76463.
Lemma F_217b4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x2199c : word) = Some W_217b4.
Proof. vm_refl. Qed.
Lemma D_217b4 : decode_any W_217b4 = Some (Branch BC_LTU 14 15 104, 4%Z).
Proof. vm_refl. Qed.

Definition W_217b8 : bv 32 := 0x00c5a623.
Lemma F_217b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219a0 : word) = Some W_217b8.
Proof. vm_refl. Qed.
Lemma D_217b8 : decode_any W_217b8 = Some (Store SZ4 11 12 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_217bc : bv 32 := 0x00c5a823.
Lemma F_217bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219a4 : word) = Some W_217bc.
Proof. vm_refl. Qed.
Lemma D_217bc : decode_any W_217bc = Some (Store SZ4 11 12 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_217c0 : bv 32 := 0x00c5aa23.
Lemma F_217c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219a8 : word) = Some W_217c0.
Proof. vm_refl. Qed.
Lemma D_217c0 : decode_any W_217c0 = Some (Store SZ4 11 12 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_217c4 : bv 32 := 0x00c5ac23.
Lemma F_217c4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219ac : word) = Some W_217c4.
Proof. vm_refl. Qed.
Lemma D_217c4 : decode_any W_217c4 = Some (Store SZ4 11 12 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_217c8 : bv 32 := 0x0045f793.
Lemma F_217c8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219b0 : word) = Some W_217c8.
Proof. vm_refl. Qed.
Lemma D_217c8 : decode_any W_217c8 = Some (OpImm ALU_AND 15 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_217cc : bv 32 := 0x02000813.
Lemma F_217cc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219b4 : word) = Some W_217cc.
Proof. vm_refl. Qed.
Lemma D_217cc : decode_any W_217cc = Some (OpImm ALU_ADD 16 0 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_217d0 : bv 32 := 0x01878793.
Lemma F_217d0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219b8 : word) = Some W_217d0.
Proof. vm_refl. Qed.
Lemma D_217d0 : decode_any W_217d0 = Some (OpImm ALU_ADD 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_217d4 : bv 32 := 0x40f70733.
Lemma F_217d4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219bc : word) = Some W_217d4.
Proof. vm_refl. Qed.
Lemma D_217d4 : decode_any W_217d4 = Some (Op ALU_SUB 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_217d8 : bv 32 := 0xfec6a223.
Lemma F_217d8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219c0 : word) = Some W_217d8.
Proof. vm_refl. Qed.
Lemma D_217d8 : decode_any W_217d8 = Some (Store SZ4 13 12 4068, 4%Z).
Proof. vm_refl. Qed.

Definition W_217dc : bv 32 := 0xfec6a423.
Lemma F_217dc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219c4 : word) = Some W_217dc.
Proof. vm_refl. Qed.
Lemma D_217dc : decode_any W_217dc = Some (Store SZ4 13 12 4072, 4%Z).
Proof. vm_refl. Qed.

Definition W_217e0 : bv 32 := 0xfec6a623.
Lemma F_217e0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219c8 : word) = Some W_217e0.
Proof. vm_refl. Qed.
Lemma D_217e0 : decode_any W_217e0 = Some (Store SZ4 13 12 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_217e4 : bv 32 := 0xfec6a823.
Lemma F_217e4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219cc : word) = Some W_217e4.
Proof. vm_refl. Qed.
Lemma D_217e4 : decode_any W_217e4 = Some (Store SZ4 13 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_217e8 : bv 32 := 0x03076a63.
Lemma F_217e8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219d0 : word) = Some W_217e8.
Proof. vm_refl. Qed.
Lemma D_217e8 : decode_any W_217e8 = Some (Branch BC_LTU 14 16 52, 4%Z).
Proof. vm_refl. Qed.

Definition W_217ec : bv 32 := 0x02061613.
Lemma F_217ec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219d4 : word) = Some W_217ec.
Proof. vm_refl. Qed.
Lemma D_217ec : decode_any W_217ec = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_217f0 : bv 32 := 0x00f585b3.
Lemma F_217f0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219d8 : word) = Some W_217f0.
Proof. vm_refl. Qed.
Lemma D_217f0 : decode_any W_217f0 = Some (Op ALU_ADD 11 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_217f4 : bv 32 := 0x02065693.
Lemma F_217f4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219dc : word) = Some W_217f4.
Proof. vm_refl. Qed.
Lemma D_217f4 : decode_any W_217f4 = Some (ShiftImm ALU_SRL 13 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_217f8 : bv 32 := 0x00d66633.
Lemma F_217f8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219e0 : word) = Some W_217f8.
Proof. vm_refl. Qed.
Lemma D_217f8 : decode_any W_217f8 = Some (Op ALU_OR 12 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_217fc : bv 32 := 0x01f00693.
Lemma F_217fc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219e4 : word) = Some W_217fc.
Proof. vm_refl. Qed.
Lemma D_217fc : decode_any W_217fc = Some (OpImm ALU_ADD 13 0 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_21800 : bv 32 := 0x00c5b023.
Lemma F_21800 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219e8 : word) = Some W_21800.
Proof. vm_refl. Qed.
Lemma D_21800 : decode_any W_21800 = Some (Store SZ8 11 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_21804 : bv 32 := 0x00c5b423.
Lemma F_21804 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219ec : word) = Some W_21804.
Proof. vm_refl. Qed.
Lemma D_21804 : decode_any W_21804 = Some (Store SZ8 11 12 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_21808 : bv 32 := 0x00c5b823.
Lemma F_21808 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219f0 : word) = Some W_21808.
Proof. vm_refl. Qed.
Lemma D_21808 : decode_any W_21808 = Some (Store SZ8 11 12 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_2180c : bv 32 := 0x00c5bc23.
Lemma F_2180c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219f4 : word) = Some W_2180c.
Proof. vm_refl. Qed.
Lemma D_2180c : decode_any W_2180c = Some (Store SZ8 11 12 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_21810 : bv 32 := 0xfe070713.
Lemma F_21810 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219f8 : word) = Some W_21810.
Proof. vm_refl. Qed.
Lemma D_21810 : decode_any W_21810 = Some (OpImm ALU_ADD 14 14 4064, 4%Z).
Proof. vm_refl. Qed.

Definition W_21814 : bv 32 := 0x02058593.
Lemma F_21814 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x219fc : word) = Some W_21814.
Proof. vm_refl. Qed.
Lemma D_21814 : decode_any W_21814 = Some (OpImm ALU_ADD 11 11 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_21818 : bv 32 := 0xfee6e4e3.
Lemma F_21818 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21a00 : word) = Some W_21818.
Proof. vm_refl. Qed.
Lemma D_21818 : decode_any W_21818 = Some (Branch BC_LTU 13 14 8168, 4%Z).
Proof. vm_refl. Qed.

Definition W_2181c : bv 32 := 0x00008067.
Lemma F_2181c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x21a04 : word) = Some W_2181c.
Proof. vm_refl. Qed.
Lemma D_2181c : decode_any W_2181c = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.
End U7_code_21000_21d00.

Module U7Adler_code.
Import Stdlib.ZArith.ZArith.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.AsanMemset_code.
(* The numbers in the names are not addresses: in this module's statements F_<n> the address is n + 0x1b4. *)
Definition W_17c88 : bv 32 := 0xf8010113.
Lemma F_17c88 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e3c : word) = Some W_17c88.
Proof. vm_refl. Qed.
Lemma D_17c88 : decode_any W_17c88 = Some (OpImm ALU_ADD 2 2 3968, 4%Z).
Proof. vm_refl. Qed.

Definition W_17c8c : bv 32 := 0x06113c23.
Lemma F_17c8c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e40 : word) = Some W_17c8c.
Proof. vm_refl. Qed.
Lemma D_17c8c : decode_any W_17c8c = Some (Store SZ8 2 1 120, 4%Z).
Proof. vm_refl. Qed.

Definition W_17c90 : bv 32 := 0x06813823.
Lemma F_17c90 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e44 : word) = Some W_17c90.
Proof. vm_refl. Qed.
Lemma D_17c90 : decode_any W_17c90 = Some (Store SZ8 2 8 112, 4%Z).
Proof. vm_refl. Qed.

Definition W_17c94 : bv 32 := 0x06913423.
Lemma F_17c94 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e48 : word) = Some W_17c94.
Proof. vm_refl. Qed.
Lemma D_17c94 : decode_any W_17c94 = Some (Store SZ8 2 9 104, 4%Z).
Proof. vm_refl. Qed.

Definition W_17c98 : bv 32 := 0x07213023.
Lemma F_17c98 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e4c : word) = Some W_17c98.
Proof. vm_refl. Qed.
Lemma D_17c98 : decode_any W_17c98 = Some (Store SZ8 2 18 96, 4%Z).
Proof. vm_refl. Qed.

Definition W_17c9c : bv 32 := 0x05313c23.
Lemma F_17c9c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e50 : word) = Some W_17c9c.
Proof. vm_refl. Qed.
Lemma D_17c9c : decode_any W_17c9c = Some (Store SZ8 2 19 88, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ca0 : bv 32 := 0x05413823.
Lemma F_17ca0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e54 : word) = Some W_17ca0.
Proof. vm_refl. Qed.
Lemma D_17ca0 : decode_any W_17ca0 = Some (Store SZ8 2 20 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ca4 : bv 32 := 0x05513423.
Lemma F_17ca4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e58 : word) = Some W_17ca4.
Proof. vm_refl. Qed.
Lemma D_17ca4 : decode_any W_17ca4 = Some (Store SZ8 2 21 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ca8 : bv 32 := 0x05613023.
Lemma F_17ca8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e5c : word) = Some W_17ca8.
Proof. vm_refl. Qed.
Lemma D_17ca8 : decode_any W_17ca8 = Some (Store SZ8 2 22 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cac : bv 32 := 0x03713c23.
Lemma F_17cac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e60 : word) = Some W_17cac.
Proof. vm_refl. Qed.
Lemma D_17cac : decode_any W_17cac = Some (Store SZ8 2 23 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cb0 : bv 32 := 0x03813823.
Lemma F_17cb0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e64 : word) = Some W_17cb0.
Proof. vm_refl. Qed.
Lemma D_17cb0 : decode_any W_17cb0 = Some (Store SZ8 2 24 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cb4 : bv 32 := 0x03913423.
Lemma F_17cb4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e68 : word) = Some W_17cb4.
Proof. vm_refl. Qed.
Lemma D_17cb4 : decode_any W_17cb4 = Some (Store SZ8 2 25 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cb8 : bv 32 := 0x03a13023.
Lemma F_17cb8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e6c : word) = Some W_17cb8.
Proof. vm_refl. Qed.
Lemma D_17cb8 : decode_any W_17cb8 = Some (Store SZ8 2 26 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cbc : bv 32 := 0x01b13c23.
Lemma F_17cbc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e70 : word) = Some W_17cbc.
Proof. vm_refl. Qed.
Lemma D_17cbc : decode_any W_17cbc = Some (Store SZ8 2 27 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cc0 : bv 32 := 0x0105569b.
Lemma F_17cc0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e74 : word) = Some W_17cc0.
Proof. vm_refl. Qed.
Lemma D_17cc0 : decode_any W_17cc0 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cc4 : bv 32 := 0x03051713.
Lemma F_17cc4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e78 : word) = Some W_17cc4.
Proof. vm_refl. Qed.
Lemma D_17cc4 : decode_any W_17cc4 = Some (ShiftImm ALU_SLL 14 10 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cc8 : bv 32 := 0x00100513.
Lemma F_17cc8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e7c : word) = Some W_17cc8.
Proof. vm_refl. Qed.
Lemma D_17cc8 : decode_any W_17cc8 = Some (OpImm ALU_ADD 10 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ccc : bv 32 := 0x03075713.
Lemma F_17ccc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e80 : word) = Some W_17ccc.
Proof. vm_refl. Qed.
Lemma D_17ccc : decode_any W_17ccc = Some (ShiftImm ALU_SRL 14 14 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cd0 : bv 32 := 0x04a61c63.
Lemma F_17cd0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e84 : word) = Some W_17cd0.
Proof. vm_refl. Qed.
Lemma D_17cd0 : decode_any W_17cd0 = Some (Branch BC_NE 12 10 88, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cd4 : bv 32 := 0x4e058063.
Lemma F_17cd4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e88 : word) = Some W_17cd4.
Proof. vm_refl. Qed.
Lemma D_17cd4 : decode_any W_17cd4 = Some (Branch BC_EQ 11 0 1248, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cd8 : bv 32 := 0x0005c503.
Lemma F_17cd8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e8c : word) = Some W_17cd8.
Proof. vm_refl. Qed.
Lemma D_17cd8 : decode_any W_17cd8 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cdc : bv 32 := 0x000105b7.
Lemma F_17cdc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e90 : word) = Some W_17cdc.
Proof. vm_refl. Qed.
Lemma D_17cdc : decode_any W_17cdc = Some (Lui 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ce0 : bv 32 := 0xffff0637.
Lemma F_17ce0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e94 : word) = Some W_17ce0.
Proof. vm_refl. Qed.
Lemma D_17ce0 : decode_any W_17ce0 = Some (Lui 12 1048560, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ce4 : bv 32 := 0xff05859b.
Lemma F_17ce4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e98 : word) = Some W_17ce4.
Proof. vm_refl. Qed.
Lemma D_17ce4 : decode_any W_17ce4 = Some (OpImm32 11 11 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ce8 : bv 32 := 0x00f6061b.
Lemma F_17ce8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17e9c : word) = Some W_17ce8.
Proof. vm_refl. Qed.
Lemma D_17ce8 : decode_any W_17ce8 = Some (OpImm32 12 12 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cec : bv 32 := 0x00a70533.
Lemma F_17cec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ea0 : word) = Some W_17cec.
Proof. vm_refl. Qed.
Lemma D_17cec : decode_any W_17cec = Some (Op ALU_ADD 10 14 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cf0 : bv 32 := 0x00a5b733.
Lemma F_17cf0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ea4 : word) = Some W_17cf0.
Proof. vm_refl. Qed.
Lemma D_17cf0 : decode_any W_17cf0 = Some (Op ALU_SLTU 14 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cf4 : bv 32 := 0x40e00733.
Lemma F_17cf4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ea8 : word) = Some W_17cf4.
Proof. vm_refl. Qed.
Lemma D_17cf4 : decode_any W_17cf4 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cf8 : bv 32 := 0x00c77633.
Lemma F_17cf8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17eac : word) = Some W_17cf8.
Proof. vm_refl. Qed.
Lemma D_17cf8 : decode_any W_17cf8 = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_17cfc : bv 32 := 0xf000f737.
Lemma F_17cfc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17eb0 : word) = Some W_17cfc.
Proof. vm_refl. Qed.
Lemma D_17cfc : decode_any W_17cfc = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d00 : bv 32 := 0x00c50533.
Lemma F_17d00 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17eb4 : word) = Some W_17d00.
Proof. vm_refl. Qed.
Lemma D_17d00 : decode_any W_17d00 = Some (Op ALU_ADD 10 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d04 : bv 32 := 0x00d506b3.
Lemma F_17d04 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17eb8 : word) = Some W_17d04.
Proof. vm_refl. Qed.
Lemma D_17d04 : decode_any W_17d04 = Some (Op ALU_ADD 13 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d08 : bv 32 := 0x00d5b5b3.
Lemma F_17d08 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ebc : word) = Some W_17d08.
Proof. vm_refl. Qed.
Lemma D_17d08 : decode_any W_17d08 = Some (Op ALU_SLTU 11 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d0c : bv 32 := 0x01069693.
Lemma F_17d0c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ec0 : word) = Some W_17d0c.
Proof. vm_refl. Qed.
Lemma D_17d0c : decode_any W_17d0c = Some (ShiftImm ALU_SLL 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d10 : bv 32 := 0x40b005b3.
Lemma F_17d10 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ec4 : word) = Some W_17d10.
Proof. vm_refl. Qed.
Lemma D_17d10 : decode_any W_17d10 = Some (Op ALU_SUB 11 0 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d14 : bv 32 := 0x00471713.
Lemma F_17d14 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ec8 : word) = Some W_17d14.
Proof. vm_refl. Qed.
Lemma D_17d14 : decode_any W_17d14 = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d18 : bv 32 := 0x00e5f5b3.
Lemma F_17d18 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ecc : word) = Some W_17d18.
Proof. vm_refl. Qed.
Lemma D_17d18 : decode_any W_17d18 = Some (Op ALU_AND 11 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d1c : bv 32 := 0x00b685b3.
Lemma F_17d1c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ed0 : word) = Some W_17d1c.
Proof. vm_refl. Qed.
Lemma D_17d1c : decode_any W_17d1c = Some (Op ALU_ADD 11 13 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d20 : bv 32 := 0x00a5e533.
Lemma F_17d20 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ed4 : word) = Some W_17d20.
Proof. vm_refl. Qed.
Lemma D_17d20 : decode_any W_17d20 = Some (Op ALU_OR 10 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d24 : bv 32 := 0x4540006f.
Lemma F_17d24 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ed8 : word) = Some W_17d24.
Proof. vm_refl. Qed.
Lemma D_17d24 : decode_any W_17d24 = Some (Jal 0 1108, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d28 : bv 32 := 0x44058863.
Lemma F_17d28 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17edc : word) = Some W_17d28.
Proof. vm_refl. Qed.
Lemma D_17d28 : decode_any W_17d28 = Some (Branch BC_EQ 11 0 1104, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d2c : bv 32 := 0x01000513.
Lemma F_17d2c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ee0 : word) = Some W_17d2c.
Proof. vm_refl. Qed.
Lemma D_17d2c : decode_any W_17d2c = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d30 : bv 32 := 0x08a67a63.
Lemma F_17d30 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ee4 : word) = Some W_17d30.
Proof. vm_refl. Qed.
Lemma D_17d30 : decode_any W_17d30 = Some (Branch BC_GEU 12 10 148, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d34 : bv 32 := 0x02060e63.
Lemma F_17d34 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ee8 : word) = Some W_17d34.
Proof. vm_refl. Qed.
Lemma D_17d34 : decode_any W_17d34 = Some (Branch BC_EQ 12 0 60, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d38 : bv 32 := 0xfff5c513.
Lemma F_17d38 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17eec : word) = Some W_17d38.
Proof. vm_refl. Qed.
Lemma D_17d38 : decode_any W_17d38 = Some (OpImm ALU_XOR 10 11 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d3c : bv 32 := 0xfff60613.
Lemma F_17d3c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ef0 : word) = Some W_17d3c.
Proof. vm_refl. Qed.
Lemma D_17d3c : decode_any W_17d3c = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d40 : bv 32 := 0x00c56463.
Lemma F_17d40 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ef4 : word) = Some W_17d40.
Proof. vm_refl. Qed.
Lemma D_17d40 : decode_any W_17d40 = Some (Branch BC_LTU 10 12 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d44 : bv 32 := 0x00060513.
Lemma F_17d44 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ef8 : word) = Some W_17d44.
Proof. vm_refl. Qed.
Lemma D_17d44 : decode_any W_17d44 = Some (OpImm ALU_ADD 10 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d48 : bv 32 := 0x00b50533.
Lemma F_17d48 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17efc : word) = Some W_17d48.
Proof. vm_refl. Qed.
Lemma D_17d48 : decode_any W_17d48 = Some (Op ALU_ADD 10 10 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d4c : bv 32 := 0x00150513.
Lemma F_17d4c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f00 : word) = Some W_17d4c.
Proof. vm_refl. Qed.
Lemma D_17d4c : decode_any W_17d4c = Some (OpImm ALU_ADD 10 10 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d50 : bv 32 := 0xfff00613.
Lemma F_17d50 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f04 : word) = Some W_17d50.
Proof. vm_refl. Qed.
Lemma D_17d50 : decode_any W_17d50 = Some (OpImm ALU_ADD 12 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d54 : bv 32 := 0x46c58063.
Lemma F_17d54 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f08 : word) = Some W_17d54.
Proof. vm_refl. Qed.
Lemma D_17d54 : decode_any W_17d54 = Some (Branch BC_EQ 11 12 1120, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d58 : bv 32 := 0x0005c783.
Lemma F_17d58 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f0c : word) = Some W_17d58.
Proof. vm_refl. Qed.
Lemma D_17d58 : decode_any W_17d58 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d5c : bv 32 := 0x00158813.
Lemma F_17d5c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f10 : word) = Some W_17d5c.
Proof. vm_refl. Qed.
Lemma D_17d5c : decode_any W_17d5c = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d60 : bv 32 := 0x00f70733.
Lemma F_17d60 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f14 : word) = Some W_17d60.
Proof. vm_refl. Qed.
Lemma D_17d60 : decode_any W_17d60 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d64 : bv 32 := 0x00d706b3.
Lemma F_17d64 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f18 : word) = Some W_17d64.
Proof. vm_refl. Qed.
Lemma D_17d64 : decode_any W_17d64 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d68 : bv 32 := 0x00080593.
Lemma F_17d68 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f1c : word) = Some W_17d68.
Proof. vm_refl. Qed.
Lemma D_17d68 : decode_any W_17d68 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d6c : bv 32 := 0xfea814e3.
Lemma F_17d6c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f20 : word) = Some W_17d6c.
Proof. vm_refl. Qed.
Lemma D_17d6c : decode_any W_17d6c = Some (Branch BC_NE 16 10 8168, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d70 : bv 32 := 0x00010537.
Lemma F_17d70 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f24 : word) = Some W_17d70.
Proof. vm_refl. Qed.
Lemma D_17d70 : decode_any W_17d70 = Some (Lui 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d74 : bv 32 := 0xffff05b7.
Lemma F_17d74 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f28 : word) = Some W_17d74.
Proof. vm_refl. Qed.
Lemma D_17d74 : decode_any W_17d74 = Some (Lui 11 1048560, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d78 : bv 32 := 0xffff8617.
Lemma F_17d78 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f2c : word) = Some W_17d78.
Proof. vm_refl. Qed.
Lemma D_17d78 : decode_any W_17d78 = Some (Auipc 12 1048568, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d7c : bv 32 := 0xff05079b.
Lemma F_17d7c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f30 : word) = Some W_17d7c.
Proof. vm_refl. Qed.
Lemma D_17d7c : decode_any W_17d7c = Some (OpImm32 15 10 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d80 : bv 32 := 0x00f5859b.
Lemma F_17d80 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f34 : word) = Some W_17d80.
Proof. vm_refl. Qed.
Lemma D_17d80 : decode_any W_17d80 = Some (OpImm32 11 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d84 : bv 32 := 0x63c63603.
Lemma F_17d84 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f38 : word) = Some W_17d84.
Proof. vm_refl. Qed.
Lemma D_17d84 : decode_any W_17d84 = Some (Load SZ8 true 12 12 1596, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d88 : bv 32 := 0x00e7b7b3.
Lemma F_17d88 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f3c : word) = Some W_17d88.
Proof. vm_refl. Qed.
Lemma D_17d88 : decode_any W_17d88 = Some (Op ALU_SLTU 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d8c : bv 32 := 0x40f007b3.
Lemma F_17d8c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f40 : word) = Some W_17d8c.
Proof. vm_refl. Qed.
Lemma D_17d8c : decode_any W_17d8c = Some (Op ALU_SUB 15 0 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d90 : bv 32 := 0x00b7f5b3.
Lemma F_17d90 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f44 : word) = Some W_17d90.
Proof. vm_refl. Qed.
Lemma D_17d90 : decode_any W_17d90 = Some (Op ALU_AND 11 15 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d94 : bv 32 := 0x00b705b3.
Lemma F_17d94 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f48 : word) = Some W_17d94.
Proof. vm_refl. Qed.
Lemma D_17d94 : decode_any W_17d94 = Some (Op ALU_ADD 11 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d98 : bv 32 := 0x02c6b633.
Lemma F_17d98 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f4c : word) = Some W_17d98.
Proof. vm_refl. Qed.
Lemma D_17d98 : decode_any W_17d98 = Some (Mul M_MULHU 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_17d9c : bv 32 := 0x40c68733.
Lemma F_17d9c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f50 : word) = Some W_17d9c.
Proof. vm_refl. Qed.
Lemma D_17d9c : decode_any W_17d9c = Some (Op ALU_SUB 14 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_17da0 : bv 32 := 0x00175713.
Lemma F_17da0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f54 : word) = Some W_17da0.
Proof. vm_refl. Qed.
Lemma D_17da0 : decode_any W_17da0 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17da4 : bv 32 := 0x00c70633.
Lemma F_17da4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f58 : word) = Some W_17da4.
Proof. vm_refl. Qed.
Lemma D_17da4 : decode_any W_17da4 = Some (Op ALU_ADD 12 14 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_17da8 : bv 32 := 0x00f65613.
Lemma F_17da8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f5c : word) = Some W_17da8.
Proof. vm_refl. Qed.
Lemma D_17da8 : decode_any W_17da8 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dac : bv 32 := 0xff15051b.
Lemma F_17dac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f60 : word) = Some W_17dac.
Proof. vm_refl. Qed.
Lemma D_17dac : decode_any W_17dac = Some (OpImm32 10 10 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_17db0 : bv 32 := 0x02a60533.
Lemma F_17db0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f64 : word) = Some W_17db0.
Proof. vm_refl. Qed.
Lemma D_17db0 : decode_any W_17db0 = Some (Mul M_MUL 10 12 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_17db4 : bv 32 := 0x40a686b3.
Lemma F_17db4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f68 : word) = Some W_17db4.
Proof. vm_refl. Qed.
Lemma D_17db4 : decode_any W_17db4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_17db8 : bv 32 := 0x01069513.
Lemma F_17db8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f6c : word) = Some W_17db8.
Proof. vm_refl. Qed.
Lemma D_17db8 : decode_any W_17db8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dbc : bv 32 := 0x00b56533.
Lemma F_17dbc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f70 : word) = Some W_17dbc.
Proof. vm_refl. Qed.
Lemma D_17dbc : decode_any W_17dbc = Some (Op ALU_OR 10 10 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dc0 : bv 32 := 0x3b80006f.
Lemma F_17dc0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f74 : word) = Some W_17dc0.
Proof. vm_refl. Qed.
Lemma D_17dc0 : decode_any W_17dc0 = Some (Jal 0 952, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dc4 : bv 32 := 0x00465513.
Lemma F_17dc4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f78 : word) = Some W_17dc4.
Proof. vm_refl. Qed.
Lemma D_17dc4 : decode_any W_17dc4 = Some (ShiftImm ALU_SRL 10 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dc8 : bv 32 := 0x15b00793.
Lemma F_17dc8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f7c : word) = Some W_17dc8.
Proof. vm_refl. Qed.
Lemma D_17dc8 : decode_any W_17dc8 = Some (OpImm ALU_ADD 15 0 347, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dcc : bv 32 := 0x1ef56063.
Lemma F_17dcc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f80 : word) = Some W_17dcc.
Proof. vm_refl. Qed.
Lemma D_17dcc : decode_any W_17dcc = Some (Branch BC_LTU 10 15 480, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dd0 : bv 32 := 0xfffffab7.
Lemma F_17dd0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f84 : word) = Some W_17dd0.
Proof. vm_refl. Qed.
Lemma D_17dd0 : decode_any W_17dd0 = Some (Lui 21 1048575, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dd4 : bv 32 := 0x00001b37.
Lemma F_17dd4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f88 : word) = Some W_17dd4.
Proof. vm_refl. Qed.
Lemma D_17dd4 : decode_any W_17dd4 = Some (Lui 22 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dd8 : bv 32 := 0xfff00513.
Lemma F_17dd8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f8c : word) = Some W_17dd8.
Proof. vm_refl. Qed.
Lemma D_17dd8 : decode_any W_17dd8 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ddc : bv 32 := 0xffd00793.
Lemma F_17ddc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f90 : word) = Some W_17ddc.
Proof. vm_refl. Qed.
Lemma D_17ddc : decode_any W_17ddc = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

Definition W_17de0 : bv 32 := 0xffc00813.
Lemma F_17de0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f94 : word) = Some W_17de0.
Proof. vm_refl. Qed.
Lemma D_17de0 : decode_any W_17de0 = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_17de4 : bv 32 := 0xffb00893.
Lemma F_17de4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f98 : word) = Some W_17de4.
Proof. vm_refl. Qed.
Lemma D_17de4 : decode_any W_17de4 = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

Definition W_17de8 : bv 32 := 0xffa00293.
Lemma F_17de8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17f9c : word) = Some W_17de8.
Proof. vm_refl. Qed.
Lemma D_17de8 : decode_any W_17de8 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dec : bv 32 := 0xff900313.
Lemma F_17dec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fa0 : word) = Some W_17dec.
Proof. vm_refl. Qed.
Lemma D_17dec : decode_any W_17dec = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

Definition W_17df0 : bv 32 := 0xff800393.
Lemma F_17df0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fa4 : word) = Some W_17df0.
Proof. vm_refl. Qed.
Lemma D_17df0 : decode_any W_17df0 = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_17df4 : bv 32 := 0xff700e13.
Lemma F_17df4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fa8 : word) = Some W_17df4.
Proof. vm_refl. Qed.
Lemma D_17df4 : decode_any W_17df4 = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

Definition W_17df8 : bv 32 := 0xff600e93.
Lemma F_17df8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fac : word) = Some W_17df8.
Proof. vm_refl. Qed.
Lemma D_17df8 : decode_any W_17df8 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

Definition W_17dfc : bv 32 := 0xff500f13.
Lemma F_17dfc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fb0 : word) = Some W_17dfc.
Proof. vm_refl. Qed.
Lemma D_17dfc : decode_any W_17dfc = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e00 : bv 32 := 0xff400f93.
Lemma F_17e00 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fb4 : word) = Some W_17e00.
Proof. vm_refl. Qed.
Lemma D_17e00 : decode_any W_17e00 = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e04 : bv 32 := 0xff300413.
Lemma F_17e04 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fb8 : word) = Some W_17e04.
Proof. vm_refl. Qed.
Lemma D_17e04 : decode_any W_17e04 = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e08 : bv 32 := 0xff200493.
Lemma F_17e08 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fbc : word) = Some W_17e08.
Proof. vm_refl. Qed.
Lemma D_17e08 : decode_any W_17e08 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e0c : bv 32 := 0xff100913.
Lemma F_17e0c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fc0 : word) = Some W_17e0c.
Proof. vm_refl. Qed.
Lemma D_17e0c : decode_any W_17e0c = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e10 : bv 32 := 0xff000993.
Lemma F_17e10 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fc4 : word) = Some W_17e10.
Proof. vm_refl. Qed.
Lemma D_17e10 : decode_any W_17e10 = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e14 : bv 32 := 0xfef00a13.
Lemma F_17e14 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fc8 : word) = Some W_17e14.
Proof. vm_refl. Qed.
Lemma D_17e14 : decode_any W_17e14 = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e18 : bv 32 := 0xffff8b97.
Lemma F_17e18 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fcc : word) = Some W_17e18.
Proof. vm_refl. Qed.
Lemma D_17e18 : decode_any W_17e18 = Some (Auipc 23 1048568, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e1c : bv 32 := 0xa50a8a9b.
Lemma F_17e1c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fd0 : word) = Some W_17e1c.
Proof. vm_refl. Qed.
Lemma D_17e1c : decode_any W_17e1c = Some (OpImm32 21 21 2640, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e20 : bv 32 := 0x01513823.
Lemma F_17e20 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fd4 : word) = Some W_17e20.
Proof. vm_refl. Qed.
Lemma D_17e20 : decode_any W_17e20 = Some (Store SZ8 2 21 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e24 : bv 32 := 0x5b0b0a9b.
Lemma F_17e24 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fd8 : word) = Some W_17e24.
Proof. vm_refl. Qed.
Lemma D_17e24 : decode_any W_17e24 = Some (OpImm32 21 22 1456, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e28 : bv 32 := 0x01513423.
Lemma F_17e28 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fdc : word) = Some W_17e28.
Proof. vm_refl. Qed.
Lemma D_17e28 : decode_any W_17e28 = Some (Store SZ8 2 21 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e2c : bv 32 := 0x59cbbb83.
Lemma F_17e2c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fe0 : word) = Some W_17e2c.
Proof. vm_refl. Qed.
Lemma D_17e2c : decode_any W_17e2c = Some (Load SZ8 true 23 23 1436, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e30 : bv 32 := 0x00010c37.
Lemma F_17e30 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fe4 : word) = Some W_17e30.
Proof. vm_refl. Qed.
Lemma D_17e30 : decode_any W_17e30 = Some (Lui 24 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e34 : bv 32 := 0xff1c0c1b.
Lemma F_17e34 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fe8 : word) = Some W_17e34.
Proof. vm_refl. Qed.
Lemma D_17e34 : decode_any W_17e34 = Some (OpImm32 24 24 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e38 : bv 32 := 0x00058d13.
Lemma F_17e38 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17fec : word) = Some W_17e38.
Proof. vm_refl. Qed.
Lemma D_17e38 : decode_any W_17e38 = Some (OpImm ALU_ADD 26 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e3c : bv 32 := 0x01013583.
Lemma F_17e3c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ff0 : word) = Some W_17e3c.
Proof. vm_refl. Qed.
Lemma D_17e3c : decode_any W_17e3c = Some (Load SZ8 true 11 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e40 : bv 32 := 0x00b60633.
Lemma F_17e40 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ff4 : word) = Some W_17e40.
Proof. vm_refl. Qed.
Lemma D_17e40 : decode_any W_17e40 = Some (Op ALU_ADD 12 12 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e44 : bv 32 := 0x00813583.
Lemma F_17e44 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ff8 : word) = Some W_17e44.
Proof. vm_refl. Qed.
Lemma D_17e44 : decode_any W_17e44 = Some (Load SZ8 true 11 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e48 : bv 32 := 0x00bd05b3.
Lemma F_17e48 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x17ffc : word) = Some W_17e48.
Proof. vm_refl. Qed.
Lemma D_17e48 : decode_any W_17e48 = Some (Op ALU_ADD 11 26 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e4c : bv 32 := 0xea500d93.
Lemma F_17e4c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18000 : word) = Some W_17e4c.
Proof. vm_refl. Qed.
Lemma D_17e4c : decode_any W_17e4c = Some (OpImm ALU_ADD 27 0 3749, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e50 : bv 32 := 0x36ad0263.
Lemma F_17e50 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18004 : word) = Some W_17e50.
Proof. vm_refl. Qed.
Lemma D_17e50 : decode_any W_17e50 = Some (Branch BC_EQ 26 10 868, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e54 : bv 32 := 0x37a7e063.
Lemma F_17e54 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18008 : word) = Some W_17e54.
Proof. vm_refl. Qed.
Lemma D_17e54 : decode_any W_17e54 = Some (Branch BC_LTU 15 26 864, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e58 : bv 32 := 0x35a86e63.
Lemma F_17e58 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1800c : word) = Some W_17e58.
Proof. vm_refl. Qed.
Lemma D_17e58 : decode_any W_17e58 = Some (Branch BC_LTU 16 26 860, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e5c : bv 32 := 0x35a8ec63.
Lemma F_17e5c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18010 : word) = Some W_17e5c.
Proof. vm_refl. Qed.
Lemma D_17e5c : decode_any W_17e5c = Some (Branch BC_LTU 17 26 856, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e60 : bv 32 := 0x35a2ea63.
Lemma F_17e60 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18014 : word) = Some W_17e60.
Proof. vm_refl. Qed.
Lemma D_17e60 : decode_any W_17e60 = Some (Branch BC_LTU 5 26 852, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e64 : bv 32 := 0x35a36863.
Lemma F_17e64 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18018 : word) = Some W_17e64.
Proof. vm_refl. Qed.
Lemma D_17e64 : decode_any W_17e64 = Some (Branch BC_LTU 6 26 848, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e68 : bv 32 := 0x35a3e663.
Lemma F_17e68 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1801c : word) = Some W_17e68.
Proof. vm_refl. Qed.
Lemma D_17e68 : decode_any W_17e68 = Some (Branch BC_LTU 7 26 844, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e6c : bv 32 := 0x35ae6463.
Lemma F_17e6c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18020 : word) = Some W_17e6c.
Proof. vm_refl. Qed.
Lemma D_17e6c : decode_any W_17e6c = Some (Branch BC_LTU 28 26 840, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e70 : bv 32 := 0x35aee263.
Lemma F_17e70 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18024 : word) = Some W_17e70.
Proof. vm_refl. Qed.
Lemma D_17e70 : decode_any W_17e70 = Some (Branch BC_LTU 29 26 836, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e74 : bv 32 := 0x35af6063.
Lemma F_17e74 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18028 : word) = Some W_17e74.
Proof. vm_refl. Qed.
Lemma D_17e74 : decode_any W_17e74 = Some (Branch BC_LTU 30 26 832, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e78 : bv 32 := 0x33afee63.
Lemma F_17e78 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1802c : word) = Some W_17e78.
Proof. vm_refl. Qed.
Lemma D_17e78 : decode_any W_17e78 = Some (Branch BC_LTU 31 26 828, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e7c : bv 32 := 0x33a46c63.
Lemma F_17e7c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18030 : word) = Some W_17e7c.
Proof. vm_refl. Qed.
Lemma D_17e7c : decode_any W_17e7c = Some (Branch BC_LTU 8 26 824, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e80 : bv 32 := 0x33a4ea63.
Lemma F_17e80 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18034 : word) = Some W_17e80.
Proof. vm_refl. Qed.
Lemma D_17e80 : decode_any W_17e80 = Some (Branch BC_LTU 9 26 820, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e84 : bv 32 := 0x33a96863.
Lemma F_17e84 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18038 : word) = Some W_17e84.
Proof. vm_refl. Qed.
Lemma D_17e84 : decode_any W_17e84 = Some (Branch BC_LTU 18 26 816, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e88 : bv 32 := 0x33a9e663.
Lemma F_17e88 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1803c : word) = Some W_17e88.
Proof. vm_refl. Qed.
Lemma D_17e88 : decode_any W_17e88 = Some (Branch BC_LTU 19 26 812, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e8c : bv 32 := 0x33aa6463.
Lemma F_17e8c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18040 : word) = Some W_17e8c.
Proof. vm_refl. Qed.
Lemma D_17e8c : decode_any W_17e8c = Some (Branch BC_LTU 20 26 808, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e90 : bv 32 := 0x000d4083.
Lemma F_17e90 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18044 : word) = Some W_17e90.
Proof. vm_refl. Qed.
Lemma D_17e90 : decode_any W_17e90 = Some (Load SZ1 false 1 26 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e94 : bv 32 := 0x001d4c83.
Lemma F_17e94 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18048 : word) = Some W_17e94.
Proof. vm_refl. Qed.
Lemma D_17e94 : decode_any W_17e94 = Some (Load SZ1 false 25 26 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e98 : bv 32 := 0x002d4a83.
Lemma F_17e98 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1804c : word) = Some W_17e98.
Proof. vm_refl. Qed.
Lemma D_17e98 : decode_any W_17e98 = Some (Load SZ1 false 21 26 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_17e9c : bv 32 := 0x003d4b03.
Lemma F_17e9c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18050 : word) = Some W_17e9c.
Proof. vm_refl. Qed.
Lemma D_17e9c : decode_any W_17e9c = Some (Load SZ1 false 22 26 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ea0 : bv 32 := 0x00170733.
Lemma F_17ea0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18054 : word) = Some W_17ea0.
Proof. vm_refl. Qed.
Lemma D_17ea0 : decode_any W_17ea0 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ea4 : bv 32 := 0x00d706b3.
Lemma F_17ea4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18058 : word) = Some W_17ea4.
Proof. vm_refl. Qed.
Lemma D_17ea4 : decode_any W_17ea4 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ea8 : bv 32 := 0x01970733.
Lemma F_17ea8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1805c : word) = Some W_17ea8.
Proof. vm_refl. Qed.
Lemma D_17ea8 : decode_any W_17ea8 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_17eac : bv 32 := 0x00e686b3.
Lemma F_17eac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18060 : word) = Some W_17eac.
Proof. vm_refl. Qed.
Lemma D_17eac : decode_any W_17eac = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17eb0 : bv 32 := 0x01570733.
Lemma F_17eb0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18064 : word) = Some W_17eb0.
Proof. vm_refl. Qed.
Lemma D_17eb0 : decode_any W_17eb0 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17eb4 : bv 32 := 0x00e686b3.
Lemma F_17eb4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18068 : word) = Some W_17eb4.
Proof. vm_refl. Qed.
Lemma D_17eb4 : decode_any W_17eb4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17eb8 : bv 32 := 0x01670733.
Lemma F_17eb8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1806c : word) = Some W_17eb8.
Proof. vm_refl. Qed.
Lemma D_17eb8 : decode_any W_17eb8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ebc : bv 32 := 0x004d4a83.
Lemma F_17ebc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18070 : word) = Some W_17ebc.
Proof. vm_refl. Qed.
Lemma D_17ebc : decode_any W_17ebc = Some (Load SZ1 false 21 26 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ec0 : bv 32 := 0x005d4b03.
Lemma F_17ec0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18074 : word) = Some W_17ec0.
Proof. vm_refl. Qed.
Lemma D_17ec0 : decode_any W_17ec0 = Some (Load SZ1 false 22 26 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ec4 : bv 32 := 0x006d4c83.
Lemma F_17ec4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18078 : word) = Some W_17ec4.
Proof. vm_refl. Qed.
Lemma D_17ec4 : decode_any W_17ec4 = Some (Load SZ1 false 25 26 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ec8 : bv 32 := 0x007d4083.
Lemma F_17ec8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1807c : word) = Some W_17ec8.
Proof. vm_refl. Qed.
Lemma D_17ec8 : decode_any W_17ec8 = Some (Load SZ1 false 1 26 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ecc : bv 32 := 0x00e686b3.
Lemma F_17ecc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18080 : word) = Some W_17ecc.
Proof. vm_refl. Qed.
Lemma D_17ecc : decode_any W_17ecc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ed0 : bv 32 := 0x01570733.
Lemma F_17ed0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18084 : word) = Some W_17ed0.
Proof. vm_refl. Qed.
Lemma D_17ed0 : decode_any W_17ed0 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ed4 : bv 32 := 0x00e686b3.
Lemma F_17ed4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18088 : word) = Some W_17ed4.
Proof. vm_refl. Qed.
Lemma D_17ed4 : decode_any W_17ed4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ed8 : bv 32 := 0x01670733.
Lemma F_17ed8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1808c : word) = Some W_17ed8.
Proof. vm_refl. Qed.
Lemma D_17ed8 : decode_any W_17ed8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17edc : bv 32 := 0x00e686b3.
Lemma F_17edc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18090 : word) = Some W_17edc.
Proof. vm_refl. Qed.
Lemma D_17edc : decode_any W_17edc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ee0 : bv 32 := 0x01970733.
Lemma F_17ee0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18094 : word) = Some W_17ee0.
Proof. vm_refl. Qed.
Lemma D_17ee0 : decode_any W_17ee0 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ee4 : bv 32 := 0x00e686b3.
Lemma F_17ee4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18098 : word) = Some W_17ee4.
Proof. vm_refl. Qed.
Lemma D_17ee4 : decode_any W_17ee4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ee8 : bv 32 := 0x00170733.
Lemma F_17ee8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1809c : word) = Some W_17ee8.
Proof. vm_refl. Qed.
Lemma D_17ee8 : decode_any W_17ee8 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17eec : bv 32 := 0x008d4a83.
Lemma F_17eec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180a0 : word) = Some W_17eec.
Proof. vm_refl. Qed.
Lemma D_17eec : decode_any W_17eec = Some (Load SZ1 false 21 26 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ef0 : bv 32 := 0x009d4b03.
Lemma F_17ef0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180a4 : word) = Some W_17ef0.
Proof. vm_refl. Qed.
Lemma D_17ef0 : decode_any W_17ef0 = Some (Load SZ1 false 22 26 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ef4 : bv 32 := 0x00ad4c83.
Lemma F_17ef4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180a8 : word) = Some W_17ef4.
Proof. vm_refl. Qed.
Lemma D_17ef4 : decode_any W_17ef4 = Some (Load SZ1 false 25 26 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ef8 : bv 32 := 0x00bd4083.
Lemma F_17ef8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180ac : word) = Some W_17ef8.
Proof. vm_refl. Qed.
Lemma D_17ef8 : decode_any W_17ef8 = Some (Load SZ1 false 1 26 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_17efc : bv 32 := 0x00e686b3.
Lemma F_17efc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180b0 : word) = Some W_17efc.
Proof. vm_refl. Qed.
Lemma D_17efc : decode_any W_17efc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f00 : bv 32 := 0x01570733.
Lemma F_17f00 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180b4 : word) = Some W_17f00.
Proof. vm_refl. Qed.
Lemma D_17f00 : decode_any W_17f00 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f04 : bv 32 := 0x00e686b3.
Lemma F_17f04 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180b8 : word) = Some W_17f04.
Proof. vm_refl. Qed.
Lemma D_17f04 : decode_any W_17f04 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f08 : bv 32 := 0x01670733.
Lemma F_17f08 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180bc : word) = Some W_17f08.
Proof. vm_refl. Qed.
Lemma D_17f08 : decode_any W_17f08 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f0c : bv 32 := 0x00e686b3.
Lemma F_17f0c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180c0 : word) = Some W_17f0c.
Proof. vm_refl. Qed.
Lemma D_17f0c : decode_any W_17f0c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f10 : bv 32 := 0x01970733.
Lemma F_17f10 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180c4 : word) = Some W_17f10.
Proof. vm_refl. Qed.
Lemma D_17f10 : decode_any W_17f10 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f14 : bv 32 := 0x00e686b3.
Lemma F_17f14 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180c8 : word) = Some W_17f14.
Proof. vm_refl. Qed.
Lemma D_17f14 : decode_any W_17f14 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f18 : bv 32 := 0x00170733.
Lemma F_17f18 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180cc : word) = Some W_17f18.
Proof. vm_refl. Qed.
Lemma D_17f18 : decode_any W_17f18 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f1c : bv 32 := 0x00cd4a83.
Lemma F_17f1c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180d0 : word) = Some W_17f1c.
Proof. vm_refl. Qed.
Lemma D_17f1c : decode_any W_17f1c = Some (Load SZ1 false 21 26 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f20 : bv 32 := 0x00dd4b03.
Lemma F_17f20 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180d4 : word) = Some W_17f20.
Proof. vm_refl. Qed.
Lemma D_17f20 : decode_any W_17f20 = Some (Load SZ1 false 22 26 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f24 : bv 32 := 0x00ed4c83.
Lemma F_17f24 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180d8 : word) = Some W_17f24.
Proof. vm_refl. Qed.
Lemma D_17f24 : decode_any W_17f24 = Some (Load SZ1 false 25 26 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f28 : bv 32 := 0x00fd4083.
Lemma F_17f28 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180dc : word) = Some W_17f28.
Proof. vm_refl. Qed.
Lemma D_17f28 : decode_any W_17f28 = Some (Load SZ1 false 1 26 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f2c : bv 32 := 0x00e686b3.
Lemma F_17f2c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180e0 : word) = Some W_17f2c.
Proof. vm_refl. Qed.
Lemma D_17f2c : decode_any W_17f2c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f30 : bv 32 := 0x01570733.
Lemma F_17f30 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180e4 : word) = Some W_17f30.
Proof. vm_refl. Qed.
Lemma D_17f30 : decode_any W_17f30 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f34 : bv 32 := 0x00e686b3.
Lemma F_17f34 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180e8 : word) = Some W_17f34.
Proof. vm_refl. Qed.
Lemma D_17f34 : decode_any W_17f34 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f38 : bv 32 := 0x01670733.
Lemma F_17f38 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180ec : word) = Some W_17f38.
Proof. vm_refl. Qed.
Lemma D_17f38 : decode_any W_17f38 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f3c : bv 32 := 0x00e686b3.
Lemma F_17f3c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180f0 : word) = Some W_17f3c.
Proof. vm_refl. Qed.
Lemma D_17f3c : decode_any W_17f3c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f40 : bv 32 := 0x01970733.
Lemma F_17f40 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180f4 : word) = Some W_17f40.
Proof. vm_refl. Qed.
Lemma D_17f40 : decode_any W_17f40 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f44 : bv 32 := 0x001d8d9b.
Lemma F_17f44 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180f8 : word) = Some W_17f44.
Proof. vm_refl. Qed.
Lemma D_17f44 : decode_any W_17f44 = Some (OpImm32 27 27 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f48 : bv 32 := 0x00e686b3.
Lemma F_17f48 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x180fc : word) = Some W_17f48.
Proof. vm_refl. Qed.
Lemma D_17f48 : decode_any W_17f48 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f4c : bv 32 := 0x00170733.
Lemma F_17f4c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18100 : word) = Some W_17f4c.
Proof. vm_refl. Qed.
Lemma D_17f4c : decode_any W_17f4c = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f50 : bv 32 := 0x00e686b3.
Lemma F_17f50 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18104 : word) = Some W_17f50.
Proof. vm_refl. Qed.
Lemma D_17f50 : decode_any W_17f50 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f54 : bv 32 := 0x010d0d13.
Lemma F_17f54 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18108 : word) = Some W_17f54.
Proof. vm_refl. Qed.
Lemma D_17f54 : decode_any W_17f54 = Some (OpImm ALU_ADD 26 26 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f58 : bv 32 := 0xee0d9ce3.
Lemma F_17f58 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1810c : word) = Some W_17f58.
Proof. vm_refl. Qed.
Lemma D_17f58 : decode_any W_17f58 = Some (Branch BC_NE 27 0 7928, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f5c : bv 32 := 0x03773ab3.
Lemma F_17f5c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18110 : word) = Some W_17f5c.
Proof. vm_refl. Qed.
Lemma D_17f5c : decode_any W_17f5c = Some (Mul M_MULHU 21 14 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f60 : bv 32 := 0x0376bb33.
Lemma F_17f60 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18114 : word) = Some W_17f60.
Proof. vm_refl. Qed.
Lemma D_17f60 : decode_any W_17f60 = Some (Mul M_MULHU 22 13 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f64 : bv 32 := 0x41570cb3.
Lemma F_17f64 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18118 : word) = Some W_17f64.
Proof. vm_refl. Qed.
Lemma D_17f64 : decode_any W_17f64 = Some (Op ALU_SUB 25 14 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f68 : bv 32 := 0x001cdc93.
Lemma F_17f68 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1811c : word) = Some W_17f68.
Proof. vm_refl. Qed.
Lemma D_17f68 : decode_any W_17f68 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f6c : bv 32 := 0x015c8ab3.
Lemma F_17f6c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18120 : word) = Some W_17f6c.
Proof. vm_refl. Qed.
Lemma D_17f6c : decode_any W_17f6c = Some (Op ALU_ADD 21 25 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f70 : bv 32 := 0x41668cb3.
Lemma F_17f70 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18124 : word) = Some W_17f70.
Proof. vm_refl. Qed.
Lemma D_17f70 : decode_any W_17f70 = Some (Op ALU_SUB 25 13 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f74 : bv 32 := 0x001cdc93.
Lemma F_17f74 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18128 : word) = Some W_17f74.
Proof. vm_refl. Qed.
Lemma D_17f74 : decode_any W_17f74 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f78 : bv 32 := 0x016c8b33.
Lemma F_17f78 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1812c : word) = Some W_17f78.
Proof. vm_refl. Qed.
Lemma D_17f78 : decode_any W_17f78 = Some (Op ALU_ADD 22 25 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f7c : bv 32 := 0x00fada93.
Lemma F_17f7c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18130 : word) = Some W_17f7c.
Proof. vm_refl. Qed.
Lemma D_17f7c : decode_any W_17f7c = Some (ShiftImm ALU_SRL 21 21 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f80 : bv 32 := 0x038a8ab3.
Lemma F_17f80 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18134 : word) = Some W_17f80.
Proof. vm_refl. Qed.
Lemma D_17f80 : decode_any W_17f80 = Some (Mul M_MUL 21 21 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f84 : bv 32 := 0x41570733.
Lemma F_17f84 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18138 : word) = Some W_17f84.
Proof. vm_refl. Qed.
Lemma D_17f84 : decode_any W_17f84 = Some (Op ALU_SUB 14 14 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f88 : bv 32 := 0x00465a93.
Lemma F_17f88 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1813c : word) = Some W_17f88.
Proof. vm_refl. Qed.
Lemma D_17f88 : decode_any W_17f88 = Some (ShiftImm ALU_SRL 21 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f8c : bv 32 := 0x00fb5b13.
Lemma F_17f8c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18140 : word) = Some W_17f8c.
Proof. vm_refl. Qed.
Lemma D_17f8c : decode_any W_17f8c = Some (ShiftImm ALU_SRL 22 22 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f90 : bv 32 := 0x038b0b33.
Lemma F_17f90 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18144 : word) = Some W_17f90.
Proof. vm_refl. Qed.
Lemma D_17f90 : decode_any W_17f90 = Some (Mul M_MUL 22 22 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f94 : bv 32 := 0x416686b3.
Lemma F_17f94 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18148 : word) = Some W_17f94.
Proof. vm_refl. Qed.
Lemma D_17f94 : decode_any W_17f94 = Some (Op ALU_SUB 13 13 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f98 : bv 32 := 0x15a00b13.
Lemma F_17f98 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1814c : word) = Some W_17f98.
Proof. vm_refl. Qed.
Lemma D_17f98 : decode_any W_17f98 = Some (OpImm ALU_ADD 22 0 346, 4%Z).
Proof. vm_refl. Qed.

Definition W_17f9c : bv 32 := 0xe95b6ee3.
Lemma F_17f9c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18150 : word) = Some W_17f9c.
Proof. vm_refl. Qed.
Lemma D_17f9c : decode_any W_17f9c = Some (Branch BC_LTU 22 21 7836, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fa0 : bv 32 := 0x1c060863.
Lemma F_17fa0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18154 : word) = Some W_17fa0.
Proof. vm_refl. Qed.
Lemma D_17fa0 : decode_any W_17fa0 = Some (Branch BC_EQ 12 0 464, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fa4 : bv 32 := 0x01000513.
Lemma F_17fa4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18158 : word) = Some W_17fa4.
Proof. vm_refl. Qed.
Lemma D_17fa4 : decode_any W_17fa4 = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fa8 : bv 32 := 0x16a66063.
Lemma F_17fa8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1815c : word) = Some W_17fa8.
Proof. vm_refl. Qed.
Lemma D_17fa8 : decode_any W_17fa8 = Some (Branch BC_LTU 12 10 352, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fac : bv 32 := 0xfff00513.
Lemma F_17fac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18160 : word) = Some W_17fac.
Proof. vm_refl. Qed.
Lemma D_17fac : decode_any W_17fac = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fb0 : bv 32 := 0xffd00793.
Lemma F_17fb0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18164 : word) = Some W_17fb0.
Proof. vm_refl. Qed.
Lemma D_17fb0 : decode_any W_17fb0 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fb4 : bv 32 := 0xffc00813.
Lemma F_17fb4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18168 : word) = Some W_17fb4.
Proof. vm_refl. Qed.
Lemma D_17fb4 : decode_any W_17fb4 = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fb8 : bv 32 := 0xffb00893.
Lemma F_17fb8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1816c : word) = Some W_17fb8.
Proof. vm_refl. Qed.
Lemma D_17fb8 : decode_any W_17fb8 = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fbc : bv 32 := 0xffa00293.
Lemma F_17fbc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18170 : word) = Some W_17fbc.
Proof. vm_refl. Qed.
Lemma D_17fbc : decode_any W_17fbc = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fc0 : bv 32 := 0xff900313.
Lemma F_17fc0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18174 : word) = Some W_17fc0.
Proof. vm_refl. Qed.
Lemma D_17fc0 : decode_any W_17fc0 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fc4 : bv 32 := 0xff800393.
Lemma F_17fc4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18178 : word) = Some W_17fc4.
Proof. vm_refl. Qed.
Lemma D_17fc4 : decode_any W_17fc4 = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fc8 : bv 32 := 0xff700e13.
Lemma F_17fc8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1817c : word) = Some W_17fc8.
Proof. vm_refl. Qed.
Lemma D_17fc8 : decode_any W_17fc8 = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fcc : bv 32 := 0xff600e93.
Lemma F_17fcc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18180 : word) = Some W_17fcc.
Proof. vm_refl. Qed.
Lemma D_17fcc : decode_any W_17fcc = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fd0 : bv 32 := 0xff500f13.
Lemma F_17fd0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18184 : word) = Some W_17fd0.
Proof. vm_refl. Qed.
Lemma D_17fd0 : decode_any W_17fd0 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fd4 : bv 32 := 0xff400f93.
Lemma F_17fd4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18188 : word) = Some W_17fd4.
Proof. vm_refl. Qed.
Lemma D_17fd4 : decode_any W_17fd4 = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fd8 : bv 32 := 0xff300413.
Lemma F_17fd8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1818c : word) = Some W_17fd8.
Proof. vm_refl. Qed.
Lemma D_17fd8 : decode_any W_17fd8 = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fdc : bv 32 := 0xff200493.
Lemma F_17fdc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18190 : word) = Some W_17fdc.
Proof. vm_refl. Qed.
Lemma D_17fdc : decode_any W_17fdc = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fe0 : bv 32 := 0xff100913.
Lemma F_17fe0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18194 : word) = Some W_17fe0.
Proof. vm_refl. Qed.
Lemma D_17fe0 : decode_any W_17fe0 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fe4 : bv 32 := 0xff000993.
Lemma F_17fe4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18198 : word) = Some W_17fe4.
Proof. vm_refl. Qed.
Lemma D_17fe4 : decode_any W_17fe4 = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fe8 : bv 32 := 0xfef00a13.
Lemma F_17fe8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1819c : word) = Some W_17fe8.
Proof. vm_refl. Qed.
Lemma D_17fe8 : decode_any W_17fe8 = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

Definition W_17fec : bv 32 := 0x00f00a93.
Lemma F_17fec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181a0 : word) = Some W_17fec.
Proof. vm_refl. Qed.
Lemma D_17fec : decode_any W_17fec = Some (OpImm ALU_ADD 21 0 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ff0 : bv 32 := 0x1ca58263.
Lemma F_17ff0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181a4 : word) = Some W_17ff0.
Proof. vm_refl. Qed.
Lemma D_17ff0 : decode_any W_17ff0 = Some (Branch BC_EQ 11 10 452, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ff4 : bv 32 := 0x1cb7e063.
Lemma F_17ff4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181a8 : word) = Some W_17ff4.
Proof. vm_refl. Qed.
Lemma D_17ff4 : decode_any W_17ff4 = Some (Branch BC_LTU 15 11 448, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ff8 : bv 32 := 0x1ab86e63.
Lemma F_17ff8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181ac : word) = Some W_17ff8.
Proof. vm_refl. Qed.
Lemma D_17ff8 : decode_any W_17ff8 = Some (Branch BC_LTU 16 11 444, 4%Z).
Proof. vm_refl. Qed.

Definition W_17ffc : bv 32 := 0x1ab8ec63.
Lemma F_17ffc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181b0 : word) = Some W_17ffc.
Proof. vm_refl. Qed.
Lemma D_17ffc : decode_any W_17ffc = Some (Branch BC_LTU 17 11 440, 4%Z).
Proof. vm_refl. Qed.

Definition W_18000 : bv 32 := 0x1ab2ea63.
Lemma F_18000 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181b4 : word) = Some W_18000.
Proof. vm_refl. Qed.
Lemma D_18000 : decode_any W_18000 = Some (Branch BC_LTU 5 11 436, 4%Z).
Proof. vm_refl. Qed.

Definition W_18004 : bv 32 := 0x1ab36863.
Lemma F_18004 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181b8 : word) = Some W_18004.
Proof. vm_refl. Qed.
Lemma D_18004 : decode_any W_18004 = Some (Branch BC_LTU 6 11 432, 4%Z).
Proof. vm_refl. Qed.

Definition W_18008 : bv 32 := 0x1ab3e663.
Lemma F_18008 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181bc : word) = Some W_18008.
Proof. vm_refl. Qed.
Lemma D_18008 : decode_any W_18008 = Some (Branch BC_LTU 7 11 428, 4%Z).
Proof. vm_refl. Qed.

Definition W_1800c : bv 32 := 0x1abe6463.
Lemma F_1800c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181c0 : word) = Some W_1800c.
Proof. vm_refl. Qed.
Lemma D_1800c : decode_any W_1800c = Some (Branch BC_LTU 28 11 424, 4%Z).
Proof. vm_refl. Qed.

Definition W_18010 : bv 32 := 0x1abee263.
Lemma F_18010 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181c4 : word) = Some W_18010.
Proof. vm_refl. Qed.
Lemma D_18010 : decode_any W_18010 = Some (Branch BC_LTU 29 11 420, 4%Z).
Proof. vm_refl. Qed.

Definition W_18014 : bv 32 := 0x1abf6063.
Lemma F_18014 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181c8 : word) = Some W_18014.
Proof. vm_refl. Qed.
Lemma D_18014 : decode_any W_18014 = Some (Branch BC_LTU 30 11 416, 4%Z).
Proof. vm_refl. Qed.

Definition W_18018 : bv 32 := 0x18bfee63.
Lemma F_18018 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181cc : word) = Some W_18018.
Proof. vm_refl. Qed.
Lemma D_18018 : decode_any W_18018 = Some (Branch BC_LTU 31 11 412, 4%Z).
Proof. vm_refl. Qed.

Definition W_1801c : bv 32 := 0x18b46c63.
Lemma F_1801c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181d0 : word) = Some W_1801c.
Proof. vm_refl. Qed.
Lemma D_1801c : decode_any W_1801c = Some (Branch BC_LTU 8 11 408, 4%Z).
Proof. vm_refl. Qed.

Definition W_18020 : bv 32 := 0x18b4ea63.
Lemma F_18020 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181d4 : word) = Some W_18020.
Proof. vm_refl. Qed.
Lemma D_18020 : decode_any W_18020 = Some (Branch BC_LTU 9 11 404, 4%Z).
Proof. vm_refl. Qed.

Definition W_18024 : bv 32 := 0x18b96863.
Lemma F_18024 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181d8 : word) = Some W_18024.
Proof. vm_refl. Qed.
Lemma D_18024 : decode_any W_18024 = Some (Branch BC_LTU 18 11 400, 4%Z).
Proof. vm_refl. Qed.

Definition W_18028 : bv 32 := 0x18b9e663.
Lemma F_18028 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181dc : word) = Some W_18028.
Proof. vm_refl. Qed.
Lemma D_18028 : decode_any W_18028 = Some (Branch BC_LTU 19 11 396, 4%Z).
Proof. vm_refl. Qed.

Definition W_1802c : bv 32 := 0x18ba6463.
Lemma F_1802c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181e0 : word) = Some W_1802c.
Proof. vm_refl. Qed.
Lemma D_1802c : decode_any W_1802c = Some (Branch BC_LTU 20 11 392, 4%Z).
Proof. vm_refl. Qed.

Definition W_18030 : bv 32 := 0x0005cb03.
Lemma F_18030 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181e4 : word) = Some W_18030.
Proof. vm_refl. Qed.
Lemma D_18030 : decode_any W_18030 = Some (Load SZ1 false 22 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_18034 : bv 32 := 0x0015cb83.
Lemma F_18034 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181e8 : word) = Some W_18034.
Proof. vm_refl. Qed.
Lemma D_18034 : decode_any W_18034 = Some (Load SZ1 false 23 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_18038 : bv 32 := 0x0025cc03.
Lemma F_18038 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181ec : word) = Some W_18038.
Proof. vm_refl. Qed.
Lemma D_18038 : decode_any W_18038 = Some (Load SZ1 false 24 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1803c : bv 32 := 0x0035cc83.
Lemma F_1803c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181f0 : word) = Some W_1803c.
Proof. vm_refl. Qed.
Lemma D_1803c : decode_any W_1803c = Some (Load SZ1 false 25 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_18040 : bv 32 := 0x01670733.
Lemma F_18040 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181f4 : word) = Some W_18040.
Proof. vm_refl. Qed.
Lemma D_18040 : decode_any W_18040 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_18044 : bv 32 := 0x00d706b3.
Lemma F_18044 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181f8 : word) = Some W_18044.
Proof. vm_refl. Qed.
Lemma D_18044 : decode_any W_18044 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_18048 : bv 32 := 0x01770733.
Lemma F_18048 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x181fc : word) = Some W_18048.
Proof. vm_refl. Qed.
Lemma D_18048 : decode_any W_18048 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1804c : bv 32 := 0x00e686b3.
Lemma F_1804c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18200 : word) = Some W_1804c.
Proof. vm_refl. Qed.
Lemma D_1804c : decode_any W_1804c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18050 : bv 32 := 0x01870733.
Lemma F_18050 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18204 : word) = Some W_18050.
Proof. vm_refl. Qed.
Lemma D_18050 : decode_any W_18050 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_18054 : bv 32 := 0x00e686b3.
Lemma F_18054 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18208 : word) = Some W_18054.
Proof. vm_refl. Qed.
Lemma D_18054 : decode_any W_18054 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18058 : bv 32 := 0x01970733.
Lemma F_18058 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1820c : word) = Some W_18058.
Proof. vm_refl. Qed.
Lemma D_18058 : decode_any W_18058 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_1805c : bv 32 := 0x0045cb03.
Lemma F_1805c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18210 : word) = Some W_1805c.
Proof. vm_refl. Qed.
Lemma D_1805c : decode_any W_1805c = Some (Load SZ1 false 22 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_18060 : bv 32 := 0x0055cb83.
Lemma F_18060 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18214 : word) = Some W_18060.
Proof. vm_refl. Qed.
Lemma D_18060 : decode_any W_18060 = Some (Load SZ1 false 23 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_18064 : bv 32 := 0x0065cc03.
Lemma F_18064 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18218 : word) = Some W_18064.
Proof. vm_refl. Qed.
Lemma D_18064 : decode_any W_18064 = Some (Load SZ1 false 24 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_18068 : bv 32 := 0x0075cc83.
Lemma F_18068 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1821c : word) = Some W_18068.
Proof. vm_refl. Qed.
Lemma D_18068 : decode_any W_18068 = Some (Load SZ1 false 25 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1806c : bv 32 := 0x00e686b3.
Lemma F_1806c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18220 : word) = Some W_1806c.
Proof. vm_refl. Qed.
Lemma D_1806c : decode_any W_1806c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18070 : bv 32 := 0x01670733.
Lemma F_18070 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18224 : word) = Some W_18070.
Proof. vm_refl. Qed.
Lemma D_18070 : decode_any W_18070 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_18074 : bv 32 := 0x00e686b3.
Lemma F_18074 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18228 : word) = Some W_18074.
Proof. vm_refl. Qed.
Lemma D_18074 : decode_any W_18074 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18078 : bv 32 := 0x01770733.
Lemma F_18078 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1822c : word) = Some W_18078.
Proof. vm_refl. Qed.
Lemma D_18078 : decode_any W_18078 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1807c : bv 32 := 0x00e686b3.
Lemma F_1807c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18230 : word) = Some W_1807c.
Proof. vm_refl. Qed.
Lemma D_1807c : decode_any W_1807c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18080 : bv 32 := 0x01870733.
Lemma F_18080 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18234 : word) = Some W_18080.
Proof. vm_refl. Qed.
Lemma D_18080 : decode_any W_18080 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_18084 : bv 32 := 0x00e686b3.
Lemma F_18084 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18238 : word) = Some W_18084.
Proof. vm_refl. Qed.
Lemma D_18084 : decode_any W_18084 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18088 : bv 32 := 0x01970733.
Lemma F_18088 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1823c : word) = Some W_18088.
Proof. vm_refl. Qed.
Lemma D_18088 : decode_any W_18088 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_1808c : bv 32 := 0x0085cb03.
Lemma F_1808c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18240 : word) = Some W_1808c.
Proof. vm_refl. Qed.
Lemma D_1808c : decode_any W_1808c = Some (Load SZ1 false 22 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_18090 : bv 32 := 0x0095cb83.
Lemma F_18090 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18244 : word) = Some W_18090.
Proof. vm_refl. Qed.
Lemma D_18090 : decode_any W_18090 = Some (Load SZ1 false 23 11 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_18094 : bv 32 := 0x00a5cc03.
Lemma F_18094 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18248 : word) = Some W_18094.
Proof. vm_refl. Qed.
Lemma D_18094 : decode_any W_18094 = Some (Load SZ1 false 24 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_18098 : bv 32 := 0x00b5cc83.
Lemma F_18098 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1824c : word) = Some W_18098.
Proof. vm_refl. Qed.
Lemma D_18098 : decode_any W_18098 = Some (Load SZ1 false 25 11 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1809c : bv 32 := 0x00e686b3.
Lemma F_1809c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18250 : word) = Some W_1809c.
Proof. vm_refl. Qed.
Lemma D_1809c : decode_any W_1809c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180a0 : bv 32 := 0x01670733.
Lemma F_180a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18254 : word) = Some W_180a0.
Proof. vm_refl. Qed.
Lemma D_180a0 : decode_any W_180a0 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_180a4 : bv 32 := 0x00e686b3.
Lemma F_180a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18258 : word) = Some W_180a4.
Proof. vm_refl. Qed.
Lemma D_180a4 : decode_any W_180a4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180a8 : bv 32 := 0x01770733.
Lemma F_180a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1825c : word) = Some W_180a8.
Proof. vm_refl. Qed.
Lemma D_180a8 : decode_any W_180a8 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_180ac : bv 32 := 0x00e686b3.
Lemma F_180ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18260 : word) = Some W_180ac.
Proof. vm_refl. Qed.
Lemma D_180ac : decode_any W_180ac = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180b0 : bv 32 := 0x01870733.
Lemma F_180b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18264 : word) = Some W_180b0.
Proof. vm_refl. Qed.
Lemma D_180b0 : decode_any W_180b0 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_180b4 : bv 32 := 0x00e686b3.
Lemma F_180b4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18268 : word) = Some W_180b4.
Proof. vm_refl. Qed.
Lemma D_180b4 : decode_any W_180b4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180b8 : bv 32 := 0x01970733.
Lemma F_180b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1826c : word) = Some W_180b8.
Proof. vm_refl. Qed.
Lemma D_180b8 : decode_any W_180b8 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_180bc : bv 32 := 0x00c5cb03.
Lemma F_180bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18270 : word) = Some W_180bc.
Proof. vm_refl. Qed.
Lemma D_180bc : decode_any W_180bc = Some (Load SZ1 false 22 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_180c0 : bv 32 := 0x00d5cb83.
Lemma F_180c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18274 : word) = Some W_180c0.
Proof. vm_refl. Qed.
Lemma D_180c0 : decode_any W_180c0 = Some (Load SZ1 false 23 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_180c4 : bv 32 := 0x00e5cc03.
Lemma F_180c4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18278 : word) = Some W_180c4.
Proof. vm_refl. Qed.
Lemma D_180c4 : decode_any W_180c4 = Some (Load SZ1 false 24 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180c8 : bv 32 := 0x00f5cc83.
Lemma F_180c8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1827c : word) = Some W_180c8.
Proof. vm_refl. Qed.
Lemma D_180c8 : decode_any W_180c8 = Some (Load SZ1 false 25 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_180cc : bv 32 := 0x00e686b3.
Lemma F_180cc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18280 : word) = Some W_180cc.
Proof. vm_refl. Qed.
Lemma D_180cc : decode_any W_180cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180d0 : bv 32 := 0x01670733.
Lemma F_180d0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18284 : word) = Some W_180d0.
Proof. vm_refl. Qed.
Lemma D_180d0 : decode_any W_180d0 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_180d4 : bv 32 := 0x00e686b3.
Lemma F_180d4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18288 : word) = Some W_180d4.
Proof. vm_refl. Qed.
Lemma D_180d4 : decode_any W_180d4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180d8 : bv 32 := 0x01770733.
Lemma F_180d8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1828c : word) = Some W_180d8.
Proof. vm_refl. Qed.
Lemma D_180d8 : decode_any W_180d8 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_180dc : bv 32 := 0x00e686b3.
Lemma F_180dc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18290 : word) = Some W_180dc.
Proof. vm_refl. Qed.
Lemma D_180dc : decode_any W_180dc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180e0 : bv 32 := 0x01870733.
Lemma F_180e0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18294 : word) = Some W_180e0.
Proof. vm_refl. Qed.
Lemma D_180e0 : decode_any W_180e0 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_180e4 : bv 32 := 0xff060613.
Lemma F_180e4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18298 : word) = Some W_180e4.
Proof. vm_refl. Qed.
Lemma D_180e4 : decode_any W_180e4 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_180e8 : bv 32 := 0x01058b13.
Lemma F_180e8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1829c : word) = Some W_180e8.
Proof. vm_refl. Qed.
Lemma D_180e8 : decode_any W_180e8 = Some (OpImm ALU_ADD 22 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_180ec : bv 32 := 0x00e686b3.
Lemma F_180ec : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182a0 : word) = Some W_180ec.
Proof. vm_refl. Qed.
Lemma D_180ec : decode_any W_180ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180f0 : bv 32 := 0x01970733.
Lemma F_180f0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182a4 : word) = Some W_180f0.
Proof. vm_refl. Qed.
Lemma D_180f0 : decode_any W_180f0 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

Definition W_180f4 : bv 32 := 0x00e686b3.
Lemma F_180f4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182a8 : word) = Some W_180f4.
Proof. vm_refl. Qed.
Lemma D_180f4 : decode_any W_180f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_180f8 : bv 32 := 0x000b0593.
Lemma F_180f8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182ac : word) = Some W_180f8.
Proof. vm_refl. Qed.
Lemma D_180f8 : decode_any W_180f8 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_180fc : bv 32 := 0xeecaeae3.
Lemma F_180fc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182b0 : word) = Some W_180fc.
Proof. vm_refl. Qed.
Lemma D_180fc : decode_any W_180fc = Some (Branch BC_LTU 21 12 7924, 4%Z).
Proof. vm_refl. Qed.

Definition W_18100 : bv 32 := 0x000b0593.
Lemma F_18100 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182b4 : word) = Some W_18100.
Proof. vm_refl. Qed.
Lemma D_18100 : decode_any W_18100 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_18104 : bv 32 := 0x02060263.
Lemma F_18104 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182b8 : word) = Some W_18104.
Proof. vm_refl. Qed.
Lemma D_18104 : decode_any W_18104 = Some (Branch BC_EQ 12 0 36, 4%Z).
Proof. vm_refl. Qed.

Definition W_18108 : bv 32 := 0xfff00513.
Lemma F_18108 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182bc : word) = Some W_18108.
Proof. vm_refl. Qed.
Lemma D_18108 : decode_any W_18108 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1810c : bv 32 := 0x0aa58463.
Lemma F_1810c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182c0 : word) = Some W_1810c.
Proof. vm_refl. Qed.
Lemma D_1810c : decode_any W_1810c = Some (Branch BC_EQ 11 10 168, 4%Z).
Proof. vm_refl. Qed.

Definition W_18110 : bv 32 := 0x0005c783.
Lemma F_18110 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182c4 : word) = Some W_18110.
Proof. vm_refl. Qed.
Lemma D_18110 : decode_any W_18110 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_18114 : bv 32 := 0x00158593.
Lemma F_18114 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182c8 : word) = Some W_18114.
Proof. vm_refl. Qed.
Lemma D_18114 : decode_any W_18114 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_18118 : bv 32 := 0xfff60613.
Lemma F_18118 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182cc : word) = Some W_18118.
Proof. vm_refl. Qed.
Lemma D_18118 : decode_any W_18118 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1811c : bv 32 := 0x00f70733.
Lemma F_1811c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182d0 : word) = Some W_1811c.
Proof. vm_refl. Qed.
Lemma D_1811c : decode_any W_1811c = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_18120 : bv 32 := 0x00d706b3.
Lemma F_18120 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182d4 : word) = Some W_18120.
Proof. vm_refl. Qed.
Lemma D_18120 : decode_any W_18120 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_18124 : bv 32 := 0xfe0614e3.
Lemma F_18124 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182d8 : word) = Some W_18124.
Proof. vm_refl. Qed.
Lemma D_18124 : decode_any W_18124 = Some (Branch BC_NE 12 0 8168, 4%Z).
Proof. vm_refl. Qed.

Definition W_18128 : bv 32 := 0xffff8517.
Lemma F_18128 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182dc : word) = Some W_18128.
Proof. vm_refl. Qed.
Lemma D_18128 : decode_any W_18128 = Some (Auipc 10 1048568, 4%Z).
Proof. vm_refl. Qed.

Definition W_1812c : bv 32 := 0x28c53503.
Lemma F_1812c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182e0 : word) = Some W_1812c.
Proof. vm_refl. Qed.
Lemma D_1812c : decode_any W_1812c = Some (Load SZ8 true 10 10 652, 4%Z).
Proof. vm_refl. Qed.

Definition W_18130 : bv 32 := 0x02a735b3.
Lemma F_18130 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182e4 : word) = Some W_18130.
Proof. vm_refl. Qed.
Lemma D_18130 : decode_any W_18130 = Some (Mul M_MULHU 11 14 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_18134 : bv 32 := 0x02a6b533.
Lemma F_18134 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182e8 : word) = Some W_18134.
Proof. vm_refl. Qed.
Lemma D_18134 : decode_any W_18134 = Some (Mul M_MULHU 10 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_18138 : bv 32 := 0x40b70633.
Lemma F_18138 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182ec : word) = Some W_18138.
Proof. vm_refl. Qed.
Lemma D_18138 : decode_any W_18138 = Some (Op ALU_SUB 12 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1813c : bv 32 := 0x00165613.
Lemma F_1813c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182f0 : word) = Some W_1813c.
Proof. vm_refl. Qed.
Lemma D_1813c : decode_any W_1813c = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_18140 : bv 32 := 0x00b605b3.
Lemma F_18140 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182f4 : word) = Some W_18140.
Proof. vm_refl. Qed.
Lemma D_18140 : decode_any W_18140 = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_18144 : bv 32 := 0x40a68633.
Lemma F_18144 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182f8 : word) = Some W_18144.
Proof. vm_refl. Qed.
Lemma D_18144 : decode_any W_18144 = Some (Op ALU_SUB 12 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_18148 : bv 32 := 0x00165613.
Lemma F_18148 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x182fc : word) = Some W_18148.
Proof. vm_refl. Qed.
Lemma D_18148 : decode_any W_18148 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1814c : bv 32 := 0x00a60533.
Lemma F_1814c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18300 : word) = Some W_1814c.
Proof. vm_refl. Qed.
Lemma D_1814c : decode_any W_1814c = Some (Op ALU_ADD 10 12 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_18150 : bv 32 := 0x00010637.
Lemma F_18150 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18304 : word) = Some W_18150.
Proof. vm_refl. Qed.
Lemma D_18150 : decode_any W_18150 = Some (Lui 12 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_18154 : bv 32 := 0xff16061b.
Lemma F_18154 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18308 : word) = Some W_18154.
Proof. vm_refl. Qed.
Lemma D_18154 : decode_any W_18154 = Some (OpImm32 12 12 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_18158 : bv 32 := 0x00f5d593.
Lemma F_18158 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1830c : word) = Some W_18158.
Proof. vm_refl. Qed.
Lemma D_18158 : decode_any W_18158 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1815c : bv 32 := 0x00f55513.
Lemma F_1815c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18310 : word) = Some W_1815c.
Proof. vm_refl. Qed.
Lemma D_1815c : decode_any W_1815c = Some (ShiftImm ALU_SRL 10 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_18160 : bv 32 := 0x02c585b3.
Lemma F_18160 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18314 : word) = Some W_18160.
Proof. vm_refl. Qed.
Lemma D_18160 : decode_any W_18160 = Some (Mul M_MUL 11 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_18164 : bv 32 := 0x02c50533.
Lemma F_18164 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18318 : word) = Some W_18164.
Proof. vm_refl. Qed.
Lemma D_18164 : decode_any W_18164 = Some (Mul M_MUL 10 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_18168 : bv 32 := 0x40b70733.
Lemma F_18168 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1831c : word) = Some W_18168.
Proof. vm_refl. Qed.
Lemma D_18168 : decode_any W_18168 = Some (Op ALU_SUB 14 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1816c : bv 32 := 0x40a686b3.
Lemma F_1816c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18320 : word) = Some W_1816c.
Proof. vm_refl. Qed.
Lemma D_1816c : decode_any W_1816c = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_18170 : bv 32 := 0x01069513.
Lemma F_18170 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18324 : word) = Some W_18170.
Proof. vm_refl. Qed.
Lemma D_18170 : decode_any W_18170 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_18174 : bv 32 := 0x00e56533.
Lemma F_18174 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18328 : word) = Some W_18174.
Proof. vm_refl. Qed.
Lemma D_18174 : decode_any W_18174 = Some (Op ALU_OR 10 10 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_18178 : bv 32 := 0x07813083.
Lemma F_18178 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1832c : word) = Some W_18178.
Proof. vm_refl. Qed.
Lemma D_18178 : decode_any W_18178 = Some (Load SZ8 true 1 2 120, 4%Z).
Proof. vm_refl. Qed.

Definition W_1817c : bv 32 := 0x07013403.
Lemma F_1817c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18330 : word) = Some W_1817c.
Proof. vm_refl. Qed.
Lemma D_1817c : decode_any W_1817c = Some (Load SZ8 true 8 2 112, 4%Z).
Proof. vm_refl. Qed.

Definition W_18180 : bv 32 := 0x06813483.
Lemma F_18180 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18334 : word) = Some W_18180.
Proof. vm_refl. Qed.
Lemma D_18180 : decode_any W_18180 = Some (Load SZ8 true 9 2 104, 4%Z).
Proof. vm_refl. Qed.

Definition W_18184 : bv 32 := 0x06013903.
Lemma F_18184 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18338 : word) = Some W_18184.
Proof. vm_refl. Qed.
Lemma D_18184 : decode_any W_18184 = Some (Load SZ8 true 18 2 96, 4%Z).
Proof. vm_refl. Qed.

Definition W_18188 : bv 32 := 0x05813983.
Lemma F_18188 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1833c : word) = Some W_18188.
Proof. vm_refl. Qed.
Lemma D_18188 : decode_any W_18188 = Some (Load SZ8 true 19 2 88, 4%Z).
Proof. vm_refl. Qed.

Definition W_1818c : bv 32 := 0x05013a03.
Lemma F_1818c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18340 : word) = Some W_1818c.
Proof. vm_refl. Qed.
Lemma D_1818c : decode_any W_1818c = Some (Load SZ8 true 20 2 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_18190 : bv 32 := 0x04813a83.
Lemma F_18190 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18344 : word) = Some W_18190.
Proof. vm_refl. Qed.
Lemma D_18190 : decode_any W_18190 = Some (Load SZ8 true 21 2 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_18194 : bv 32 := 0x04013b03.
Lemma F_18194 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18348 : word) = Some W_18194.
Proof. vm_refl. Qed.
Lemma D_18194 : decode_any W_18194 = Some (Load SZ8 true 22 2 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_18198 : bv 32 := 0x03813b83.
Lemma F_18198 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1834c : word) = Some W_18198.
Proof. vm_refl. Qed.
Lemma D_18198 : decode_any W_18198 = Some (Load SZ8 true 23 2 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1819c : bv 32 := 0x03013c03.
Lemma F_1819c : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18350 : word) = Some W_1819c.
Proof. vm_refl. Qed.
Lemma D_1819c : decode_any W_1819c = Some (Load SZ8 true 24 2 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_181a0 : bv 32 := 0x02813c83.
Lemma F_181a0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18354 : word) = Some W_181a0.
Proof. vm_refl. Qed.
Lemma D_181a0 : decode_any W_181a0 = Some (Load SZ8 true 25 2 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_181a4 : bv 32 := 0x02013d03.
Lemma F_181a4 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18358 : word) = Some W_181a4.
Proof. vm_refl. Qed.
Lemma D_181a4 : decode_any W_181a4 = Some (Load SZ8 true 26 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_181a8 : bv 32 := 0x01813d83.
Lemma F_181a8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1835c : word) = Some W_181a8.
Proof. vm_refl. Qed.
Lemma D_181a8 : decode_any W_181a8 = Some (Load SZ8 true 27 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_181ac : bv 32 := 0x08010113.
Lemma F_181ac : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18360 : word) = Some W_181ac.
Proof. vm_refl. Qed.
Lemma D_181ac : decode_any W_181ac = Some (OpImm ALU_ADD 2 2 128, 4%Z).
Proof. vm_refl. Qed.

Definition W_181b0 : bv 32 := 0x00008067.
Lemma F_181b0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18364 : word) = Some W_181b0.
Proof. vm_refl. Qed.
Lemma D_181b0 : decode_any W_181b0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_181b8 : bv 32 := 0x02061613.
Lemma F_181b8 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x1836c : word) = Some W_181b8.
Proof. vm_refl. Qed.
Lemma D_181b8 : decode_any W_181b8 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_181bc : bv 32 := 0x02065613.
Lemma F_181bc : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18370 : word) = Some W_181bc.
Proof. vm_refl. Qed.
Lemma D_181bc : decode_any W_181bc = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_181c0 : bv 32 := 0xac9ff06f.
Lemma F_181c0 : fetch_word TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments (0x18374 : word) = Some W_181c0.
Proof. vm_refl. Qed.
Lemma D_181c0 : decode_any W_181c0 = Some (Jal 0 2095816, 4%Z).
Proof. vm_refl. Qed.
End U7Adler_code.
