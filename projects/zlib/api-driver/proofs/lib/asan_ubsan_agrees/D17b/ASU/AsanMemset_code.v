                                                                                                                                                                                                                                                                                  
                                              
                                  
                                                   
                                  
                                  
                                  
                                  
                                  
                                  
                                  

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

                                  
Definition W_memset__0 : bv 32 := 0xe060a63.
Lemma F_memset__0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset)) : word) = Some W_memset__0.
Proof. vm_refl. Qed.
Lemma D_memset__0 : decode_any W_memset__0 = Some (Branch BC_EQ 12 0 244, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__4 : bv 32 := 0xb50023.
Lemma F_memset__4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x4)) : word) = Some W_memset__4.
Proof. vm_refl. Qed.
Lemma D_memset__4 : decode_any W_memset__4 = Some (Store SZ1 10 11 0, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__8 : bv 32 := 0xc506b3.
Lemma F_memset__8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x8)) : word) = Some W_memset__8.
Proof. vm_refl. Qed.
Lemma D_memset__8 : decode_any W_memset__8 = Some (Op ALU_ADD 13 10 12, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__c : bv 32 := 0x300713.
Lemma F_memset__c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xc)) : word) = Some W_memset__c.
Proof. vm_refl. Qed.
Lemma D_memset__c : decode_any W_memset__c = Some (OpImm ALU_ADD 14 0 3, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__10 : bv 32 := 0xfeb68fa3.
Lemma F_memset__10 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x10)) : word) = Some W_memset__10.
Proof. vm_refl. Qed.
Lemma D_memset__10 : decode_any W_memset__10 = Some (Store SZ1 13 11 4095, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__14 : bv 32 := 0xee66063.
Lemma F_memset__14 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x14)) : word) = Some W_memset__14.
Proof. vm_refl. Qed.
Lemma D_memset__14 : decode_any W_memset__14 = Some (Branch BC_LTU 12 14 224, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__18 : bv 32 := 0xb500a3.
Lemma F_memset__18 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x18)) : word) = Some W_memset__18.
Proof. vm_refl. Qed.
Lemma D_memset__18 : decode_any W_memset__18 = Some (Store SZ1 10 11 1, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__1c : bv 32 := 0xb50123.
Lemma F_memset__1c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x1c)) : word) = Some W_memset__1c.
Proof. vm_refl. Qed.
Lemma D_memset__1c : decode_any W_memset__1c = Some (Store SZ1 10 11 2, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__20 : bv 32 := 0x700713.
Lemma F_memset__20 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x20)) : word) = Some W_memset__20.
Proof. vm_refl. Qed.
Lemma D_memset__20 : decode_any W_memset__20 = Some (OpImm ALU_ADD 14 0 7, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__24 : bv 32 := 0xfeb68ea3.
Lemma F_memset__24 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x24)) : word) = Some W_memset__24.
Proof. vm_refl. Qed.
Lemma D_memset__24 : decode_any W_memset__24 = Some (Store SZ1 13 11 4093, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__28 : bv 32 := 0xfeb68f23.
Lemma F_memset__28 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x28)) : word) = Some W_memset__28.
Proof. vm_refl. Qed.
Lemma D_memset__28 : decode_any W_memset__28 = Some (Store SZ1 13 11 4094, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__2c : bv 32 := 0xce66463.
Lemma F_memset__2c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x2c)) : word) = Some W_memset__2c.
Proof. vm_refl. Qed.
Lemma D_memset__2c : decode_any W_memset__2c = Some (Branch BC_LTU 12 14 200, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__30 : bv 32 := 0xb501a3.
Lemma F_memset__30 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x30)) : word) = Some W_memset__30.
Proof. vm_refl. Qed.
Lemma D_memset__30 : decode_any W_memset__30 = Some (Store SZ1 10 11 3, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__34 : bv 32 := 0x900793.
Lemma F_memset__34 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x34)) : word) = Some W_memset__34.
Proof. vm_refl. Qed.
Lemma D_memset__34 : decode_any W_memset__34 = Some (OpImm ALU_ADD 15 0 9, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__38 : bv 32 := 0xfeb68e23.
Lemma F_memset__38 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x38)) : word) = Some W_memset__38.
Proof. vm_refl. Qed.
Lemma D_memset__38 : decode_any W_memset__38 = Some (Store SZ1 13 11 4092, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__3c : bv 32 := 0xaf66c63.
Lemma F_memset__3c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x3c)) : word) = Some W_memset__3c.
Proof. vm_refl. Qed.
Lemma D_memset__3c : decode_any W_memset__3c = Some (Branch BC_LTU 12 15 184, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__40 : bv 32 := 0x40a006bb.
Lemma F_memset__40 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x40)) : word) = Some W_memset__40.
Proof. vm_refl. Qed.
Lemma D_memset__40 : decode_any W_memset__40 = Some (Op32 ALU_SUB 13 0 10, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__44 : bv 32 := 0x3859813.
Lemma F_memset__44 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x44)) : word) = Some W_memset__44.
Proof. vm_refl. Qed.
Lemma D_memset__44 : decode_any W_memset__44 = Some (ShiftImm ALU_SLL 16 11 56, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__48 : bv 32 := 0x101015b7.
Lemma F_memset__48 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x48)) : word) = Some W_memset__48.
Proof. vm_refl. Qed.
Lemma D_memset__48 : decode_any W_memset__48 = Some (Lui 11 65793, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__4c : bv 32 := 0x36f693.
Lemma F_memset__4c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x4c)) : word) = Some W_memset__4c.
Proof. vm_refl. Qed.
Lemma D_memset__4c : decode_any W_memset__4c = Some (OpImm ALU_AND 13 13 3, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__50 : bv 32 := 0x459713.
Lemma F_memset__50 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x50)) : word) = Some W_memset__50.
Proof. vm_refl. Qed.
Lemma D_memset__50 : decode_any W_memset__50 = Some (ShiftImm ALU_SLL 14 11 4, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__54 : bv 32 := 0x40d60633.
Lemma F_memset__54 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x54)) : word) = Some W_memset__54.
Proof. vm_refl. Qed.
Lemma D_memset__54 : decode_any W_memset__54 = Some (Op ALU_SUB 12 12 13, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__58 : bv 32 := 0xd505b3.
Lemma F_memset__58 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x58)) : word) = Some W_memset__58.
Proof. vm_refl. Qed.
Lemma D_memset__58 : decode_any W_memset__58 = Some (Op ALU_ADD 11 10 13, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__5c : bv 32 := 0x10070693.
Lemma F_memset__5c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x5c)) : word) = Some W_memset__5c.
Proof. vm_refl. Qed.
Lemma D_memset__5c : decode_any W_memset__5c = Some (OpImm ALU_ADD 13 14 256, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__60 : bv 32 := 0xffc67713.
Lemma F_memset__60 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x60)) : word) = Some W_memset__60.
Proof. vm_refl. Qed.
Lemma D_memset__60 : decode_any W_memset__60 = Some (OpImm ALU_AND 14 12 4092, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__64 : bv 32 := 0x2d83633.
Lemma F_memset__64 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x64)) : word) = Some W_memset__64.
Proof. vm_refl. Qed.
Lemma D_memset__64 : decode_any W_memset__64 = Some (Mul M_MULHU 12 16 13, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__68 : bv 32 := 0xc5a023.
Lemma F_memset__68 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x68)) : word) = Some W_memset__68.
Proof. vm_refl. Qed.
Lemma D_memset__68 : decode_any W_memset__68 = Some (Store SZ4 11 12 0, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__6c : bv 32 := 0xe586b3.
Lemma F_memset__6c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x6c)) : word) = Some W_memset__6c.
Proof. vm_refl. Qed.
Lemma D_memset__6c : decode_any W_memset__6c = Some (Op ALU_ADD 13 11 14, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__70 : bv 32 := 0xfec6ae23.
Lemma F_memset__70 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x70)) : word) = Some W_memset__70.
Proof. vm_refl. Qed.
Lemma D_memset__70 : decode_any W_memset__70 = Some (Store SZ4 13 12 4092, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__74 : bv 32 := 0x8f76063.
Lemma F_memset__74 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x74)) : word) = Some W_memset__74.
Proof. vm_refl. Qed.
Lemma D_memset__74 : decode_any W_memset__74 = Some (Branch BC_LTU 14 15 128, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__78 : bv 32 := 0xc5a223.
Lemma F_memset__78 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x78)) : word) = Some W_memset__78.
Proof. vm_refl. Qed.
Lemma D_memset__78 : decode_any W_memset__78 = Some (Store SZ4 11 12 4, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__7c : bv 32 := 0xc5a423.
Lemma F_memset__7c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x7c)) : word) = Some W_memset__7c.
Proof. vm_refl. Qed.
Lemma D_memset__7c : decode_any W_memset__7c = Some (Store SZ4 11 12 8, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__80 : bv 32 := 0x1900793.
Lemma F_memset__80 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x80)) : word) = Some W_memset__80.
Proof. vm_refl. Qed.
Lemma D_memset__80 : decode_any W_memset__80 = Some (OpImm ALU_ADD 15 0 25, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__84 : bv 32 := 0xfec6aa23.
Lemma F_memset__84 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x84)) : word) = Some W_memset__84.
Proof. vm_refl. Qed.
Lemma D_memset__84 : decode_any W_memset__84 = Some (Store SZ4 13 12 4084, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__88 : bv 32 := 0xfec6ac23.
Lemma F_memset__88 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x88)) : word) = Some W_memset__88.
Proof. vm_refl. Qed.
Lemma D_memset__88 : decode_any W_memset__88 = Some (Store SZ4 13 12 4088, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__8c : bv 32 := 0x6f76463.
Lemma F_memset__8c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x8c)) : word) = Some W_memset__8c.
Proof. vm_refl. Qed.
Lemma D_memset__8c : decode_any W_memset__8c = Some (Branch BC_LTU 14 15 104, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__90 : bv 32 := 0xc5a623.
Lemma F_memset__90 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x90)) : word) = Some W_memset__90.
Proof. vm_refl. Qed.
Lemma D_memset__90 : decode_any W_memset__90 = Some (Store SZ4 11 12 12, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__94 : bv 32 := 0xc5a823.
Lemma F_memset__94 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x94)) : word) = Some W_memset__94.
Proof. vm_refl. Qed.
Lemma D_memset__94 : decode_any W_memset__94 = Some (Store SZ4 11 12 16, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__98 : bv 32 := 0xc5aa23.
Lemma F_memset__98 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x98)) : word) = Some W_memset__98.
Proof. vm_refl. Qed.
Lemma D_memset__98 : decode_any W_memset__98 = Some (Store SZ4 11 12 20, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__9c : bv 32 := 0xc5ac23.
Lemma F_memset__9c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0x9c)) : word) = Some W_memset__9c.
Proof. vm_refl. Qed.
Lemma D_memset__9c : decode_any W_memset__9c = Some (Store SZ4 11 12 24, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__a0 : bv 32 := 0x45f793.
Lemma F_memset__a0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xa0)) : word) = Some W_memset__a0.
Proof. vm_refl. Qed.
Lemma D_memset__a0 : decode_any W_memset__a0 = Some (OpImm ALU_AND 15 11 4, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__a4 : bv 32 := 0x2000813.
Lemma F_memset__a4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xa4)) : word) = Some W_memset__a4.
Proof. vm_refl. Qed.
Lemma D_memset__a4 : decode_any W_memset__a4 = Some (OpImm ALU_ADD 16 0 32, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__a8 : bv 32 := 0x1878793.
Lemma F_memset__a8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xa8)) : word) = Some W_memset__a8.
Proof. vm_refl. Qed.
Lemma D_memset__a8 : decode_any W_memset__a8 = Some (OpImm ALU_ADD 15 15 24, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__ac : bv 32 := 0x40f70733.
Lemma F_memset__ac : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xac)) : word) = Some W_memset__ac.
Proof. vm_refl. Qed.
Lemma D_memset__ac : decode_any W_memset__ac = Some (Op ALU_SUB 14 14 15, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__b0 : bv 32 := 0xfec6a223.
Lemma F_memset__b0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xb0)) : word) = Some W_memset__b0.
Proof. vm_refl. Qed.
Lemma D_memset__b0 : decode_any W_memset__b0 = Some (Store SZ4 13 12 4068, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__b4 : bv 32 := 0xfec6a423.
Lemma F_memset__b4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xb4)) : word) = Some W_memset__b4.
Proof. vm_refl. Qed.
Lemma D_memset__b4 : decode_any W_memset__b4 = Some (Store SZ4 13 12 4072, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__b8 : bv 32 := 0xfec6a623.
Lemma F_memset__b8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xb8)) : word) = Some W_memset__b8.
Proof. vm_refl. Qed.
Lemma D_memset__b8 : decode_any W_memset__b8 = Some (Store SZ4 13 12 4076, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__bc : bv 32 := 0xfec6a823.
Lemma F_memset__bc : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xbc)) : word) = Some W_memset__bc.
Proof. vm_refl. Qed.
Lemma D_memset__bc : decode_any W_memset__bc = Some (Store SZ4 13 12 4080, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__c0 : bv 32 := 0x3076a63.
Lemma F_memset__c0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xc0)) : word) = Some W_memset__c0.
Proof. vm_refl. Qed.
Lemma D_memset__c0 : decode_any W_memset__c0 = Some (Branch BC_LTU 14 16 52, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__c4 : bv 32 := 0x2061613.
Lemma F_memset__c4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xc4)) : word) = Some W_memset__c4.
Proof. vm_refl. Qed.
Lemma D_memset__c4 : decode_any W_memset__c4 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__c8 : bv 32 := 0xf585b3.
Lemma F_memset__c8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xc8)) : word) = Some W_memset__c8.
Proof. vm_refl. Qed.
Lemma D_memset__c8 : decode_any W_memset__c8 = Some (Op ALU_ADD 11 11 15, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__cc : bv 32 := 0x2065693.
Lemma F_memset__cc : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xcc)) : word) = Some W_memset__cc.
Proof. vm_refl. Qed.
Lemma D_memset__cc : decode_any W_memset__cc = Some (ShiftImm ALU_SRL 13 12 32, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__d0 : bv 32 := 0xd66633.
Lemma F_memset__d0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xd0)) : word) = Some W_memset__d0.
Proof. vm_refl. Qed.
Lemma D_memset__d0 : decode_any W_memset__d0 = Some (Op ALU_OR 12 12 13, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__d4 : bv 32 := 0x1f00693.
Lemma F_memset__d4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xd4)) : word) = Some W_memset__d4.
Proof. vm_refl. Qed.
Lemma D_memset__d4 : decode_any W_memset__d4 = Some (OpImm ALU_ADD 13 0 31, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__d8 : bv 32 := 0xc5b023.
Lemma F_memset__d8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xd8)) : word) = Some W_memset__d8.
Proof. vm_refl. Qed.
Lemma D_memset__d8 : decode_any W_memset__d8 = Some (Store SZ8 11 12 0, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__dc : bv 32 := 0xc5b423.
Lemma F_memset__dc : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xdc)) : word) = Some W_memset__dc.
Proof. vm_refl. Qed.
Lemma D_memset__dc : decode_any W_memset__dc = Some (Store SZ8 11 12 8, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__e0 : bv 32 := 0xc5b823.
Lemma F_memset__e0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xe0)) : word) = Some W_memset__e0.
Proof. vm_refl. Qed.
Lemma D_memset__e0 : decode_any W_memset__e0 = Some (Store SZ8 11 12 16, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__e4 : bv 32 := 0xc5bc23.
Lemma F_memset__e4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xe4)) : word) = Some W_memset__e4.
Proof. vm_refl. Qed.
Lemma D_memset__e4 : decode_any W_memset__e4 = Some (Store SZ8 11 12 24, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__e8 : bv 32 := 0xfe070713.
Lemma F_memset__e8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xe8)) : word) = Some W_memset__e8.
Proof. vm_refl. Qed.
Lemma D_memset__e8 : decode_any W_memset__e8 = Some (OpImm ALU_ADD 14 14 4064, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__ec : bv 32 := 0x2058593.
Lemma F_memset__ec : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xec)) : word) = Some W_memset__ec.
Proof. vm_refl. Qed.
Lemma D_memset__ec : decode_any W_memset__ec = Some (OpImm ALU_ADD 11 11 32, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__f0 : bv 32 := 0xfee6e4e3.
Lemma F_memset__f0 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xf0)) : word) = Some W_memset__f0.
Proof. vm_refl. Qed.
Lemma D_memset__f0 : decode_any W_memset__f0 = Some (Branch BC_LTU 13 14 8168, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W_memset__f4 : bv 32 := 0x8067.
Lemma F_memset__f4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f_memset + 0xf4)) : word) = Some W_memset__f4.
Proof. vm_refl. Qed.
Lemma D_memset__f4 : decode_any W_memset__f4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

                                  
Abbreviation MSEGS := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments.
Definition ms_base : Z := (addr! (AddrAU.f_memset))%Z.
Definition Fo_000 := F_memset__0.
Definition Do_000 := D_memset__0.
Definition Fo_004 := F_memset__4.
Definition Do_004 := D_memset__4.
Definition Fo_008 := F_memset__8.
Definition Do_008 := D_memset__8.
Definition Fo_00c := F_memset__c.
Definition Do_00c := D_memset__c.
Definition Fo_010 := F_memset__10.
Definition Do_010 := D_memset__10.
Definition Fo_014 := F_memset__14.
Definition Do_014 := D_memset__14.
Definition Fo_018 := F_memset__18.
Definition Do_018 := D_memset__18.
Definition Fo_01c := F_memset__1c.
Definition Do_01c := D_memset__1c.
Definition Fo_020 := F_memset__20.
Definition Do_020 := D_memset__20.
Definition Fo_024 := F_memset__24.
Definition Do_024 := D_memset__24.
Definition Fo_028 := F_memset__28.
Definition Do_028 := D_memset__28.
Definition Fo_02c := F_memset__2c.
Definition Do_02c := D_memset__2c.
Definition Fo_030 := F_memset__30.
Definition Do_030 := D_memset__30.
Definition Fo_034 := F_memset__34.
Definition Do_034 := D_memset__34.
Definition Fo_038 := F_memset__38.
Definition Do_038 := D_memset__38.
Definition Fo_03c := F_memset__3c.
Definition Do_03c := D_memset__3c.
Definition Fo_040 := F_memset__40.
Definition Do_040 := D_memset__40.
Definition Fo_044 := F_memset__44.
Definition Do_044 := D_memset__44.
Definition Fo_048 := F_memset__48.
Definition Do_048 := D_memset__48.
Definition Fo_04c := F_memset__4c.
Definition Do_04c := D_memset__4c.
Definition Fo_050 := F_memset__50.
Definition Do_050 := D_memset__50.
Definition Fo_054 := F_memset__54.
Definition Do_054 := D_memset__54.
Definition Fo_058 := F_memset__58.
Definition Do_058 := D_memset__58.
Definition Fo_05c := F_memset__5c.
Definition Do_05c := D_memset__5c.
Definition Fo_060 := F_memset__60.
Definition Do_060 := D_memset__60.
Definition Fo_064 := F_memset__64.
Definition Do_064 := D_memset__64.
Definition Fo_068 := F_memset__68.
Definition Do_068 := D_memset__68.
Definition Fo_06c := F_memset__6c.
Definition Do_06c := D_memset__6c.
Definition Fo_070 := F_memset__70.
Definition Do_070 := D_memset__70.
Definition Fo_074 := F_memset__74.
Definition Do_074 := D_memset__74.
Definition Fo_078 := F_memset__78.
Definition Do_078 := D_memset__78.
Definition Fo_07c := F_memset__7c.
Definition Do_07c := D_memset__7c.
Definition Fo_080 := F_memset__80.
Definition Do_080 := D_memset__80.
Definition Fo_084 := F_memset__84.
Definition Do_084 := D_memset__84.
Definition Fo_088 := F_memset__88.
Definition Do_088 := D_memset__88.
Definition Fo_08c := F_memset__8c.
Definition Do_08c := D_memset__8c.
Definition Fo_090 := F_memset__90.
Definition Do_090 := D_memset__90.
Definition Fo_094 := F_memset__94.
Definition Do_094 := D_memset__94.
Definition Fo_098 := F_memset__98.
Definition Do_098 := D_memset__98.
Definition Fo_09c := F_memset__9c.
Definition Do_09c := D_memset__9c.
Definition Fo_0a0 := F_memset__a0.
Definition Do_0a0 := D_memset__a0.
Definition Fo_0a4 := F_memset__a4.
Definition Do_0a4 := D_memset__a4.
Definition Fo_0a8 := F_memset__a8.
Definition Do_0a8 := D_memset__a8.
Definition Fo_0ac := F_memset__ac.
Definition Do_0ac := D_memset__ac.
Definition Fo_0b0 := F_memset__b0.
Definition Do_0b0 := D_memset__b0.
Definition Fo_0b4 := F_memset__b4.
Definition Do_0b4 := D_memset__b4.
Definition Fo_0b8 := F_memset__b8.
Definition Do_0b8 := D_memset__b8.
Definition Fo_0bc := F_memset__bc.
Definition Do_0bc := D_memset__bc.
Definition Fo_0c0 := F_memset__c0.
Definition Do_0c0 := D_memset__c0.
Definition Fo_0c4 := F_memset__c4.
Definition Do_0c4 := D_memset__c4.
Definition Fo_0c8 := F_memset__c8.
Definition Do_0c8 := D_memset__c8.
Definition Fo_0cc := F_memset__cc.
Definition Do_0cc := D_memset__cc.
Definition Fo_0d0 := F_memset__d0.
Definition Do_0d0 := D_memset__d0.
Definition Fo_0d4 := F_memset__d4.
Definition Do_0d4 := D_memset__d4.
Definition Fo_0d8 := F_memset__d8.
Definition Do_0d8 := D_memset__d8.
Definition Fo_0dc := F_memset__dc.
Definition Do_0dc := D_memset__dc.
Definition Fo_0e0 := F_memset__e0.
Definition Do_0e0 := D_memset__e0.
Definition Fo_0e4 := F_memset__e4.
Definition Do_0e4 := D_memset__e4.
Definition Fo_0e8 := F_memset__e8.
Definition Do_0e8 := D_memset__e8.
Definition Fo_0ec := F_memset__ec.
Definition Do_0ec := D_memset__ec.
Definition Fo_0f0 := F_memset__f0.
Definition Do_0f0 := D_memset__f0.
Definition Fo_0f4 := F_memset__f4.
Definition Do_0f4 := D_memset__f4.
