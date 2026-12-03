                                                                                                                                                                                                                                                                                   
                                              
                                  
                                                   
                                  
                                  
                                  
                                  
                                  
                                  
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

                                  
Definition W___init_libc__38 : bv 32 := 0x4b503.
Lemma F___init_libc__38 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0x38)) : word) = Some W___init_libc__38.
Proof. vm_refl. Qed.
Lemma D___init_libc__38 : decode_any W___init_libc__38 = Some (Load SZ8 true 10 9 0, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W___init_libc__3c : bv 32 := 0x848493.
Lemma F___init_libc__3c : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0x3c)) : word) = Some W___init_libc__3c.
Proof. vm_refl. Qed.
Lemma D___init_libc__3c : decode_any W___init_libc__3c = Some (OpImm ALU_ADD 9 9 8, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W___init_libc__40 : bv 32 := 0xfe051ce3.
Lemma F___init_libc__40 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0x40)) : word) = Some W___init_libc__40.
Proof. vm_refl. Qed.
Lemma D___init_libc__40 : decode_any W___init_libc__40 = Some (Branch BC_NE 10 0 8184, 4%Z).
Proof. vm_refl. Qed.


                                  
Definition W___init_libc__f4 : bv 32 := 0xb53023.
Lemma F___init_libc__f4 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0xf4)) : word) = Some W___init_libc__f4.
Proof. vm_refl. Qed.
Lemma D___init_libc__f4 : decode_any W___init_libc__f4 = Some (Store SZ8 10 11 0, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W___init_libc__f8 : bv 32 := 0x158593.
Lemma F___init_libc__f8 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0xf8)) : word) = Some W___init_libc__f8.
Proof. vm_refl. Qed.
Lemma D___init_libc__f8 : decode_any W___init_libc__f8 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W___init_libc__fc : bv 32 := 0xfff5c683.
Lemma F___init_libc__fc : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0xfc)) : word) = Some W___init_libc__fc.
Proof. vm_refl. Qed.
Lemma D___init_libc__fc : decode_any W___init_libc__fc = Some (Load SZ1 false 13 11 4095, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W___init_libc__100 : bv 32 := 0xfec68ae3.
Lemma F___init_libc__100 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0x100)) : word) = Some W___init_libc__100.
Proof. vm_refl. Qed.
Lemma D___init_libc__100 : decode_any W___init_libc__100 = Some (Branch BC_EQ 13 12 8180, 4%Z).
Proof. vm_refl. Qed.

                                  
Definition W___init_libc__104 : bv 32 := 0xfe069ae3.
Lemma F___init_libc__104 : fetch_word Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments ((waddr! (AddrAU.f___init_libc + 0x104)) : word) = Some W___init_libc__104.
Proof. vm_refl. Qed.
Lemma D___init_libc__104 : decode_any W___init_libc__104 = Some (Branch BC_NE 13 0 8180, 4%Z).
Proof. vm_refl. Qed.
