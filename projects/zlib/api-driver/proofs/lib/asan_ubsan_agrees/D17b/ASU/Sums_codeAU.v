(* AU code-words module, the twin of              for the asan-ubsan image: every word is a word of the source code
   text, found by an exact unique run match in the asan-ubsan image's code segments and named by its AddrAU
   symbol + offset; F_<n> ties it to that image (fetch_word, checked by vm_compute when this file compiles);
   D_<n> is the source text's decode statement. Use: stepi F_<n> D_<n>. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W___sanitizer_internal_memcpy__0 : bv 32 := 0x02060063.
Lemma F___sanitizer_internal_memcpy__0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x0)) : word) = Some W___sanitizer_internal_memcpy__0.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__0 : decode_any W___sanitizer_internal_memcpy__0 = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__4 : bv 32 := 0x00c50633.
Lemma F___sanitizer_internal_memcpy__4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x4)) : word) = Some W___sanitizer_internal_memcpy__4.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__4 : decode_any W___sanitizer_internal_memcpy__4 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__8 : bv 32 := 0x00050693.
Lemma F___sanitizer_internal_memcpy__8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x8)) : word) = Some W___sanitizer_internal_memcpy__8.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__8 : decode_any W___sanitizer_internal_memcpy__8 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__c : bv 32 := 0x0005c703.
Lemma F___sanitizer_internal_memcpy__c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0xc)) : word) = Some W___sanitizer_internal_memcpy__c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__c : decode_any W___sanitizer_internal_memcpy__c = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__10 : bv 32 := 0x00e68023.
Lemma F___sanitizer_internal_memcpy__10 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x10)) : word) = Some W___sanitizer_internal_memcpy__10.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__10 : decode_any W___sanitizer_internal_memcpy__10 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__14 : bv 32 := 0x00168693.
Lemma F___sanitizer_internal_memcpy__14 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x14)) : word) = Some W___sanitizer_internal_memcpy__14.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__14 : decode_any W___sanitizer_internal_memcpy__14 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__18 : bv 32 := 0x00158593.
Lemma F___sanitizer_internal_memcpy__18 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x18)) : word) = Some W___sanitizer_internal_memcpy__18.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__18 : decode_any W___sanitizer_internal_memcpy__18 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__1c : bv 32 := 0xfec698e3.
Lemma F___sanitizer_internal_memcpy__1c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x1c)) : word) = Some W___sanitizer_internal_memcpy__1c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__1c : decode_any W___sanitizer_internal_memcpy__1c = Some (Branch BC_NE 13 12 8176, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memcpy__20 : bv 32 := 0x00008067.
Lemma F___sanitizer_internal_memcpy__20 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memcpy + 0x20)) : word) = Some W___sanitizer_internal_memcpy__20.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memcpy__20 : decode_any W___sanitizer_internal_memcpy__20 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__0 : bv 32 := 0x00a666b3.
Lemma F___sanitizer_internal_memset__0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x0)) : word) = Some W___sanitizer_internal_memset__0.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__0 : decode_any W___sanitizer_internal_memset__0 = Some (Op ALU_OR 13 12 10, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__4 : bv 32 := 0x00f6f693.
Lemma F___sanitizer_internal_memset__4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x4)) : word) = Some W___sanitizer_internal_memset__4.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__4 : decode_any W___sanitizer_internal_memset__4 = Some (OpImm ALU_AND 13 13 15, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__8 : bv 32 := 0x02068063.
Lemma F___sanitizer_internal_memset__8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x8)) : word) = Some W___sanitizer_internal_memset__8.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__8 : decode_any W___sanitizer_internal_memset__8 = Some (Branch BC_EQ 13 0 32, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__c : bv 32 := 0x04060863.
Lemma F___sanitizer_internal_memset__c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0xc)) : word) = Some W___sanitizer_internal_memset__c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__c : decode_any W___sanitizer_internal_memset__c = Some (Branch BC_EQ 12 0 80, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__10 : bv 32 := 0x00c50633.
Lemma F___sanitizer_internal_memset__10 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x10)) : word) = Some W___sanitizer_internal_memset__10.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__10 : decode_any W___sanitizer_internal_memset__10 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__14 : bv 32 := 0x00050693.
Lemma F___sanitizer_internal_memset__14 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x14)) : word) = Some W___sanitizer_internal_memset__14.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__14 : decode_any W___sanitizer_internal_memset__14 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__18 : bv 32 := 0x00b68023.
Lemma F___sanitizer_internal_memset__18 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x18)) : word) = Some W___sanitizer_internal_memset__18.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__18 : decode_any W___sanitizer_internal_memset__18 = Some (Store SZ1 13 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__1c : bv 32 := 0x00168693.
Lemma F___sanitizer_internal_memset__1c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x1c)) : word) = Some W___sanitizer_internal_memset__1c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__1c : decode_any W___sanitizer_internal_memset__1c = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__20 : bv 32 := 0xfec69ce3.
Lemma F___sanitizer_internal_memset__20 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x20)) : word) = Some W___sanitizer_internal_memset__20.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__20 : decode_any W___sanitizer_internal_memset__20 = Some (Branch BC_NE 13 12 8184, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__24 : bv 32 := 0x0380006f.
Lemma F___sanitizer_internal_memset__24 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x24)) : word) = Some W___sanitizer_internal_memset__24.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__24 : decode_any W___sanitizer_internal_memset__24 = Some (Jal 0 56, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__28 : bv 32 := 0x02060a63.
Lemma F___sanitizer_internal_memset__28 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x28)) : word) = Some W___sanitizer_internal_memset__28.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__28 : decode_any W___sanitizer_internal_memset__28 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__2c : bv 32 := 0x00c50633.
Lemma F___sanitizer_internal_memset__2c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x2c)) : word) = Some W___sanitizer_internal_memset__2c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__2c : decode_any W___sanitizer_internal_memset__2c = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__30 : bv 32 := 0x00859693.
Lemma F___sanitizer_internal_memset__30 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x30)) : word) = Some W___sanitizer_internal_memset__30.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__30 : decode_any W___sanitizer_internal_memset__30 = Some (ShiftImm ALU_SLL 13 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__34 : bv 32 := 0x00b6e5b3.
Lemma F___sanitizer_internal_memset__34 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x34)) : word) = Some W___sanitizer_internal_memset__34.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__34 : decode_any W___sanitizer_internal_memset__34 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__38 : bv 32 := 0x01059693.
Lemma F___sanitizer_internal_memset__38 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x38)) : word) = Some W___sanitizer_internal_memset__38.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__38 : decode_any W___sanitizer_internal_memset__38 = Some (ShiftImm ALU_SLL 13 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__3c : bv 32 := 0x00b6e5b3.
Lemma F___sanitizer_internal_memset__3c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x3c)) : word) = Some W___sanitizer_internal_memset__3c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__3c : decode_any W___sanitizer_internal_memset__3c = Some (Op ALU_OR 11 13 11, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__40 : bv 32 := 0x02059693.
Lemma F___sanitizer_internal_memset__40 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x40)) : word) = Some W___sanitizer_internal_memset__40.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__40 : decode_any W___sanitizer_internal_memset__40 = Some (ShiftImm ALU_SLL 13 11 32, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__44 : bv 32 := 0x00b6e5b3.
Lemma F___sanitizer_internal_memset__44 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x44)) : word) = Some W___sanitizer_internal_memset__44.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__44 : decode_any W___sanitizer_internal_memset__44 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__48 : bv 32 := 0x00050693.
Lemma F___sanitizer_internal_memset__48 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x48)) : word) = Some W___sanitizer_internal_memset__48.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__48 : decode_any W___sanitizer_internal_memset__48 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__4c : bv 32 := 0x00b6b023.
Lemma F___sanitizer_internal_memset__4c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x4c)) : word) = Some W___sanitizer_internal_memset__4c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__4c : decode_any W___sanitizer_internal_memset__4c = Some (Store SZ8 13 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__50 : bv 32 := 0x00b6b423.
Lemma F___sanitizer_internal_memset__50 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x50)) : word) = Some W___sanitizer_internal_memset__50.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__50 : decode_any W___sanitizer_internal_memset__50 = Some (Store SZ8 13 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__54 : bv 32 := 0x01068693.
Lemma F___sanitizer_internal_memset__54 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x54)) : word) = Some W___sanitizer_internal_memset__54.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__54 : decode_any W___sanitizer_internal_memset__54 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__58 : bv 32 := 0xfec6eae3.
Lemma F___sanitizer_internal_memset__58 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x58)) : word) = Some W___sanitizer_internal_memset__58.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__58 : decode_any W___sanitizer_internal_memset__58 = Some (Branch BC_LTU 13 12 8180, 4%Z).
Proof. vm_refl. Qed.

Definition W___sanitizer_internal_memset__5c : bv 32 := 0x00008067.
Lemma F___sanitizer_internal_memset__5c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___sanitizer_internal_memset + 0x5c)) : word) = Some W___sanitizer_internal_memset__5c.
Proof. vm_refl. Qed.
Lemma D___sanitizer_internal_memset__5c : decode_any W___sanitizer_internal_memset__5c = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__0 : bv 32 := 0xff010113.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x0)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__0.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__0 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__0 = Some (OpImm ALU_ADD 2 2 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__4 : bv 32 := 0x00113423.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x4)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__4.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__4 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__4 = Some (Store SZ8 2 1 8, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__8 : bv 32 := 0x00058693.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x8)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__8.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__8 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__8 = Some (OpImm ALU_ADD 13 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__c : bv 32 := 0x00100713.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0xc)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__c = Some (OpImm ALU_ADD 14 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__10 : bv 32 := 0x02871713.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__10 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x10)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__10.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__10 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__10 = Some (ShiftImm ALU_SLL 14 14 40, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__14 : bv 32 := 0x00170593.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__14 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x14)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__14.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__14 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__14 = Some (OpImm ALU_ADD 11 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__18 : bv 32 := 0x08b6f263.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__18 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x18)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__18.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__18 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__18 = Some (Branch BC_GEU 13 11 132, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__1c : bv 32 := 0x00000593.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__1c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x1c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__1c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__1c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__1c = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__20 : bv 32 := 0x00d50733.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__20 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x20)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__20.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__20 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__20 = Some (Op ALU_ADD 14 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__24 : bv 32 := 0x00750793.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__24 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x24)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__24.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__24 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__24 = Some (OpImm ALU_ADD 15 10 7, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__28 : bv 32 := 0xff87f793.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__28 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x28)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__28.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__28 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__28 = Some (OpImm ALU_AND 15 15 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__2c : bv 32 := 0xff877613.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__2c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x2c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__2c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__2c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__2c = Some (OpImm ALU_AND 12 14 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__30 : bv 32 := 0x02f57463.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__30 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x30)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__30.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__30 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__30 = Some (Branch BC_GEU 10 15 40, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__34 : bv 32 := 0x02068263.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__34 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x34)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__34.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__34 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__34 = Some (Branch BC_EQ 13 0 36, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__38 : bv 32 := 0x00000593.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__38 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x38)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__38.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__38 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__38 = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__3c : bv 32 := 0x00150693.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__3c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x3c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__3c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__3c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__3c = Some (OpImm ALU_ADD 13 10 1, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__40 : bv 32 := 0x00068813.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__40 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x40)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__40.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__40 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__40 = Some (OpImm ALU_ADD 16 13 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__44 : bv 32 := 0xfff6c683.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__44 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x44)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__44.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__44 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__44 = Some (Load SZ1 false 13 13 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__48 : bv 32 := 0x00d5e5b3.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__48 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x48)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__48.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__48 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__48 = Some (Op ALU_OR 11 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__4c : bv 32 := 0x00f87663.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__4c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x4c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__4c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__4c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__4c = Some (Branch BC_GEU 16 15 12, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__50 : bv 32 := 0x00180693.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__50 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x50)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__50.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__50 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__50 = Some (OpImm ALU_ADD 13 16 1, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__54 : bv 32 := 0xfee866e3.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__54 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x54)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__54.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__54 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__54 = Some (Branch BC_LTU 16 14 8172, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__58 : bv 32 := 0x00c7fa63.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__58 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x58)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__58.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__58 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__58 = Some (Branch BC_GEU 15 12 20, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__5c : bv 32 := 0x0007b683.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__5c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x5c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__5c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__5c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__5c = Some (Load SZ8 true 13 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__60 : bv 32 := 0x00878793.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__60 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x60)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__60.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__60 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__60 = Some (OpImm ALU_ADD 15 15 8, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__64 : bv 32 := 0x00b6e5b3.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__64 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x64)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__64.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__64 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__64 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__68 : bv 32 := 0xfec7eae3.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__68 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x68)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__68.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__68 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__68 = Some (Branch BC_LTU 15 12 8180, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__6c : bv 32 := 0x02a66063.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__6c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x6c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__6c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__6c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__6c = Some (Branch BC_LTU 12 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__70 : bv 32 := 0x00e67e63.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__70 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x70)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__70.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__70 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__70 = Some (Branch BC_GEU 12 14 28, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__74 : bv 32 := 0x40c70733.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__74 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x74)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__74.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__74 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__74 = Some (Op ALU_SUB 14 14 12, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__78 : bv 32 := 0x00064503.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__78 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x78)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__78.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__78 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__78 = Some (Load SZ1 false 10 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__7c : bv 32 := 0xfff70713.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__7c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x7c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__7c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__7c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__7c = Some (OpImm ALU_ADD 14 14 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__80 : bv 32 := 0x00a5e5b3.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__80 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x80)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__80.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__80 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__80 = Some (Op ALU_OR 11 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__84 : bv 32 := 0x00160613.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__84 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x84)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__84.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__84 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__84 = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__88 : bv 32 := 0xfe0718e3.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__88 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x88)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__88.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__88 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__88 = Some (Branch BC_NE 14 0 8176, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__8c : bv 32 := 0x0015b513.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__8c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x8c)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__8c.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__8c : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__8c = Some (OpImm ALU_SLTU 10 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__90 : bv 32 := 0x00813083.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__90 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x90)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__90.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__90 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__90 = Some (Load SZ8 true 1 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__94 : bv 32 := 0x01010113.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__94 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x94)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__94.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__94 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__94 = Some (OpImm ALU_ADD 2 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W__ZN11__sanitizer11mem_is_zeroEPKcm__98 : bv 32 := 0x00008067.
Lemma F__ZN11__sanitizer11mem_is_zeroEPKcm__98 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f__ZN11__sanitizer11mem_is_zeroEPKcm + 0x98)) : word) = Some W__ZN11__sanitizer11mem_is_zeroEPKcm__98.
Proof. vm_refl. Qed.
Lemma D__ZN11__sanitizer11mem_is_zeroEPKcm__98 : decode_any W__ZN11__sanitizer11mem_is_zeroEPKcm__98 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.
