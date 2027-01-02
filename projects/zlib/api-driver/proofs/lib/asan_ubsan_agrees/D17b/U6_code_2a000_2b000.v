(* This file states or restates instruction words of the task's compiled program.                        
                                                                                                                                       
                                                                                                                                                                                                                                                    
                                                                                                                                                     
                                                          
                                                                                                         
                                                                                                 
                                                                                                   
                                                    
                                                                                                           
                                                                                                         
                                                                            
*)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2U.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* f_memcpy + 0x0 = memcpy+0x0: 0035f693 *)
Definition W_memcpy_x0 : bv 32 := 0x0035f693.
Lemma F_memcpy_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x0)%Z) (bv 64)) : word) = Some W_memcpy_x0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x0 : decode_any W_memcpy_x0 = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x4 = memcpy+0x4: 10068863 *)
Definition W_memcpy_x4 : bv 32 := 0x10068863.
Lemma F_memcpy_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x4)%Z) (bv 64)) : word) = Some W_memcpy_x4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x4 : decode_any W_memcpy_x4 = Some (Branch BC_EQ 13 0 272, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x8 = memcpy+0x8: 02060e63 *)
Definition W_memcpy_x8 : bv 32 := 0x02060e63.
Lemma F_memcpy_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x8)%Z) (bv 64)) : word) = Some W_memcpy_x8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x8 : decode_any W_memcpy_x8 = Some (Branch BC_EQ 12 0 60, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xc = memcpy+0xc:          *)
Definition W_memcpy_xc : bv 32 := 0x00158713.
Lemma F_memcpy_xc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xc)%Z) (bv 64)) : word) = Some W_memcpy_xc.
Proof. vm_refl. Qed.
Lemma D_memcpy_xc : decode_any W_memcpy_xc = Some (OpImm ALU_ADD 14 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x10 = memcpy+0x10:          *)
Definition W_memcpy_x10 : bv 32 := 0x00100793.
Lemma F_memcpy_x10 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x10)%Z) (bv 64)) : word) = Some W_memcpy_x10.
Proof. vm_refl. Qed.
Lemma D_memcpy_x10 : decode_any W_memcpy_x10 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x14 = memcpy+0x14: 00050693 *)
Definition W_memcpy_x14 : bv 32 := 0x00050693.
Lemma F_memcpy_x14 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x14)%Z) (bv 64)) : word) = Some W_memcpy_x14.
Proof. vm_refl. Qed.
Lemma D_memcpy_x14 : decode_any W_memcpy_x14 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x18 = memcpy+0x18: 0005c883 *)
Definition W_memcpy_x18 : bv 32 := 0x0005c883.
Lemma F_memcpy_x18 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x18)%Z) (bv 64)) : word) = Some W_memcpy_x18.
Proof. vm_refl. Qed.
Lemma D_memcpy_x18 : decode_any W_memcpy_x18 = Some (Load SZ1 false 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1c = memcpy+0x1c: 00060813 *)
Definition W_memcpy_x1c : bv 32 := 0x00060813.
Lemma F_memcpy_x1c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1c)%Z) (bv 64)) : word) = Some W_memcpy_x1c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1c : decode_any W_memcpy_x1c = Some (OpImm ALU_ADD 16 12 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x20 = memcpy+0x20:          *)
Definition W_memcpy_x20 : bv 32 := 0x00158593.
Lemma F_memcpy_x20 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x20)%Z) (bv 64)) : word) = Some W_memcpy_x20.
Proof. vm_refl. Qed.
Lemma D_memcpy_x20 : decode_any W_memcpy_x20 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x24 = memcpy+0x24:          *)
Definition W_memcpy_x24 : bv 32 := 0x00377293.
Lemma F_memcpy_x24 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x24)%Z) (bv 64)) : word) = Some W_memcpy_x24.
Proof. vm_refl. Qed.
Lemma D_memcpy_x24 : decode_any W_memcpy_x24 = Some (OpImm ALU_AND 5 14 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x28 = memcpy+0x28:          *)
Definition W_memcpy_x28 : bv 32 := 0x01168023.
Lemma F_memcpy_x28 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x28)%Z) (bv 64)) : word) = Some W_memcpy_x28.
Proof. vm_refl. Qed.
Lemma D_memcpy_x28 : decode_any W_memcpy_x28 = Some (Store SZ1 13 17 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2c = memcpy+0x2c:          *)
Definition W_memcpy_x2c : bv 32 := 0x00168693.
Lemma F_memcpy_x2c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2c)%Z) (bv 64)) : word) = Some W_memcpy_x2c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2c : decode_any W_memcpy_x2c = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x30 = memcpy+0x30: fff60613 *)
Definition W_memcpy_x30 : bv 32 := 0xfff60613.
Lemma F_memcpy_x30 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x30)%Z) (bv 64)) : word) = Some W_memcpy_x30.
Proof. vm_refl. Qed.
Lemma D_memcpy_x30 : decode_any W_memcpy_x30 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x34 = memcpy+0x34: 00028a63 *)
Definition W_memcpy_x34 : bv 32 := 0x00028a63.
Lemma F_memcpy_x34 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x34)%Z) (bv 64)) : word) = Some W_memcpy_x34.
Proof. vm_refl. Qed.
Lemma D_memcpy_x34 : decode_any W_memcpy_x34 = Some (Branch BC_EQ 5 0 20, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x38 = memcpy+0x38:          *)
Definition W_memcpy_x38 : bv 32 := 0x00170713.
Lemma F_memcpy_x38 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x38)%Z) (bv 64)) : word) = Some W_memcpy_x38.
Proof. vm_refl. Qed.
Lemma D_memcpy_x38 : decode_any W_memcpy_x38 = Some (OpImm ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3c = memcpy+0x3c: fcf81ee3 *)
Definition W_memcpy_x3c : bv 32 := 0xfcf81ee3.
Lemma F_memcpy_x3c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3c)%Z) (bv 64)) : word) = Some W_memcpy_x3c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3c : decode_any W_memcpy_x3c = Some (Branch BC_NE 16 15 8156, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x40 = memcpy+0x40: 0080006f *)
Definition W_memcpy_x40 : bv 32 := 0x0080006f.
Lemma F_memcpy_x40 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x40)%Z) (bv 64)) : word) = Some W_memcpy_x40.
Proof. vm_refl. Qed.
Lemma D_memcpy_x40 : decode_any W_memcpy_x40 = Some (Jal 0 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x44 = memcpy+0x44: 00050693 *)
Definition W_memcpy_x44 : bv 32 := 0x00050693.
Lemma F_memcpy_x44 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x44)%Z) (bv 64)) : word) = Some W_memcpy_x44.
Proof. vm_refl. Qed.
Lemma D_memcpy_x44 : decode_any W_memcpy_x44 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x48 = memcpy+0x48: 0036f793 *)
Definition W_memcpy_x48 : bv 32 := 0x0036f793.
Lemma F_memcpy_x48 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x48)%Z) (bv 64)) : word) = Some W_memcpy_x48.
Proof. vm_refl. Qed.
Lemma D_memcpy_x48 : decode_any W_memcpy_x48 = Some (OpImm ALU_AND 15 13 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x4c = memcpy+0x4c: 0c078a63 *)
Definition W_memcpy_x4c : bv 32 := 0x0c078a63.
Lemma F_memcpy_x4c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x4c)%Z) (bv 64)) : word) = Some W_memcpy_x4c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x4c : decode_any W_memcpy_x4c = Some (Branch BC_EQ 15 0 212, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x50 = memcpy+0x50:          *)
Definition W_memcpy_x50 : bv 32 := 0x02000713.
Lemma F_memcpy_x50 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x50)%Z) (bv 64)) : word) = Some W_memcpy_x50.
Proof. vm_refl. Qed.
Lemma D_memcpy_x50 : decode_any W_memcpy_x50 = Some (OpImm ALU_ADD 14 0 32, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x54 = memcpy+0x54: 02e67063 *)
Definition W_memcpy_x54 : bv 32 := 0x02e67063.
Lemma F_memcpy_x54 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x54)%Z) (bv 64)) : word) = Some W_memcpy_x54.
Proof. vm_refl. Qed.
Lemma D_memcpy_x54 : decode_any W_memcpy_x54 = Some (Branch BC_GEU 12 14 32, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x58 = memcpy+0x58:          *)
Definition W_memcpy_x58 : bv 32 := 0x01000713.
Lemma F_memcpy_x58 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x58)%Z) (bv 64)) : word) = Some W_memcpy_x58.
Proof. vm_refl. Qed.
Lemma D_memcpy_x58 : decode_any W_memcpy_x58 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x5c = memcpy+0x5c: 24e67863 *)
Definition W_memcpy_x5c : bv 32 := 0x24e67863.
Lemma F_memcpy_x5c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x5c)%Z) (bv 64)) : word) = Some W_memcpy_x5c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x5c : decode_any W_memcpy_x5c = Some (Branch BC_GEU 12 14 592, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x60 = memcpy+0x60:          *)
Definition W_memcpy_x60 : bv 32 := 0x00867713.
Lemma F_memcpy_x60 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x60)%Z) (bv 64)) : word) = Some W_memcpy_x60.
Proof. vm_refl. Qed.
Lemma D_memcpy_x60 : decode_any W_memcpy_x60 = Some (OpImm ALU_AND 14 12 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x64 = memcpy+0x64: 2c071e63 *)
Definition W_memcpy_x64 : bv 32 := 0x2c071e63.
Lemma F_memcpy_x64 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x64)%Z) (bv 64)) : word) = Some W_memcpy_x64.
Proof. vm_refl. Qed.
Lemma D_memcpy_x64 : decode_any W_memcpy_x64 = Some (Branch BC_NE 14 0 732, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x68 = memcpy+0x68:          *)
Definition W_memcpy_x68 : bv 32 := 0x00467713.
Lemma F_memcpy_x68 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x68)%Z) (bv 64)) : word) = Some W_memcpy_x68.
Proof. vm_refl. Qed.
Lemma D_memcpy_x68 : decode_any W_memcpy_x68 = Some (OpImm ALU_AND 14 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x6c = memcpy+0x6c: 32071463 *)
Definition W_memcpy_x6c : bv 32 := 0x32071463.
Lemma F_memcpy_x6c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x6c)%Z) (bv 64)) : word) = Some W_memcpy_x6c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x6c : decode_any W_memcpy_x6c = Some (Branch BC_NE 14 0 808, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x70 = memcpy+0x70: 3500006f *)
Definition W_memcpy_x70 : bv 32 := 0x3500006f.
Lemma F_memcpy_x70 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x70)%Z) (bv 64)) : word) = Some W_memcpy_x70.
Proof. vm_refl. Qed.
Lemma D_memcpy_x70 : decode_any W_memcpy_x70 = Some (Jal 0 848, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x74 = memcpy+0x74: 0005a703 *)
Definition W_memcpy_x74 : bv 32 := 0x0005a703.
Lemma F_memcpy_x74 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x74)%Z) (bv 64)) : word) = Some W_memcpy_x74.
Proof. vm_refl. Qed.
Lemma D_memcpy_x74 : decode_any W_memcpy_x74 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x78 = memcpy+0x78:          *)
Definition W_memcpy_x78 : bv 32 := 0x00300813.
Lemma F_memcpy_x78 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x78)%Z) (bv 64)) : word) = Some W_memcpy_x78.
Proof. vm_refl. Qed.
Lemma D_memcpy_x78 : decode_any W_memcpy_x78 = Some (OpImm ALU_ADD 16 0 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x7c = memcpy+0x7c: 11078e63 *)
Definition W_memcpy_x7c : bv 32 := 0x11078e63.
Lemma F_memcpy_x7c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x7c)%Z) (bv 64)) : word) = Some W_memcpy_x7c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x7c : decode_any W_memcpy_x7c = Some (Branch BC_EQ 15 16 284, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x80 = memcpy+0x80:          *)
Definition W_memcpy_x80 : bv 32 := 0x00200813.
Lemma F_memcpy_x80 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x80)%Z) (bv 64)) : word) = Some W_memcpy_x80.
Proof. vm_refl. Qed.
Lemma D_memcpy_x80 : decode_any W_memcpy_x80 = Some (OpImm ALU_ADD 16 0 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x84 = memcpy+0x84: 19079c63 *)
Definition W_memcpy_x84 : bv 32 := 0x19079c63.
Lemma F_memcpy_x84 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x84)%Z) (bv 64)) : word) = Some W_memcpy_x84.
Proof. vm_refl. Qed.
Lemma D_memcpy_x84 : decode_any W_memcpy_x84 = Some (Branch BC_NE 15 16 408, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x88 = memcpy+0x88:          *)
Definition W_memcpy_x88 : bv 32 := 0x00875793.
Lemma F_memcpy_x88 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x88)%Z) (bv 64)) : word) = Some W_memcpy_x88.
Proof. vm_refl. Qed.
Lemma D_memcpy_x88 : decode_any W_memcpy_x88 = Some (ShiftImm ALU_SRL 15 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x8c = memcpy+0x8c: ffe60613 *)
Definition W_memcpy_x8c : bv 32 := 0xffe60613.
Lemma F_memcpy_x8c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x8c)%Z) (bv 64)) : word) = Some W_memcpy_x8c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x8c : decode_any W_memcpy_x8c = Some (OpImm ALU_ADD 12 12 4094, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x90 = memcpy+0x90: 00e68023 *)
Definition W_memcpy_x90 : bv 32 := 0x00e68023.
Lemma F_memcpy_x90 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x90)%Z) (bv 64)) : word) = Some W_memcpy_x90.
Proof. vm_refl. Qed.
Lemma D_memcpy_x90 : decode_any W_memcpy_x90 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x94 = memcpy+0x94: 00f680a3 *)
Definition W_memcpy_x94 : bv 32 := 0x00f680a3.
Lemma F_memcpy_x94 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x94)%Z) (bv 64)) : word) = Some W_memcpy_x94.
Proof. vm_refl. Qed.
Lemma D_memcpy_x94 : decode_any W_memcpy_x94 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x98 = memcpy+0x98:          *)
Definition W_memcpy_x98 : bv 32 := 0x00268693.
Lemma F_memcpy_x98 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x98)%Z) (bv 64)) : word) = Some W_memcpy_x98.
Proof. vm_refl. Qed.
Lemma D_memcpy_x98 : decode_any W_memcpy_x98 = Some (OpImm ALU_ADD 13 13 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x9c = memcpy+0x9c:          *)
Definition W_memcpy_x9c : bv 32 := 0x01058593.
Lemma F_memcpy_x9c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x9c)%Z) (bv 64)) : word) = Some W_memcpy_x9c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x9c : decode_any W_memcpy_x9c = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xa0 = memcpy+0xa0:          *)
Definition W_memcpy_xa0 : bv 32 := 0x01100793.
Lemma F_memcpy_xa0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xa0)%Z) (bv 64)) : word) = Some W_memcpy_xa0.
Proof. vm_refl. Qed.
Lemma D_memcpy_xa0 : decode_any W_memcpy_xa0 = Some (OpImm ALU_ADD 15 0 17, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xa4 = memcpy+0xa4: 0107581b *)
Definition W_memcpy_xa4 : bv 32 := 0x0107581b.
Lemma F_memcpy_xa4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xa4)%Z) (bv 64)) : word) = Some W_memcpy_xa4.
Proof. vm_refl. Qed.
Lemma D_memcpy_xa4 : decode_any W_memcpy_xa4 = Some (ShiftImm32 ALU_SRL 16 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xa8 = memcpy+0xa8: ff45a883 *)
Definition W_memcpy_xa8 : bv 32 := 0xff45a883.
Lemma F_memcpy_xa8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xa8)%Z) (bv 64)) : word) = Some W_memcpy_xa8.
Proof. vm_refl. Qed.
Lemma D_memcpy_xa8 : decode_any W_memcpy_xa8 = Some (Load SZ4 true 17 11 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xac = memcpy+0xac: ff85a283 *)
Definition W_memcpy_xac : bv 32 := 0xff85a283.
Lemma F_memcpy_xac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xac)%Z) (bv 64)) : word) = Some W_memcpy_xac.
Proof. vm_refl. Qed.
Lemma D_memcpy_xac : decode_any W_memcpy_xac = Some (Load SZ4 true 5 11 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xb0 = memcpy+0xb0: ffc5a303 *)
Definition W_memcpy_xb0 : bv 32 := 0xffc5a303.
Lemma F_memcpy_xb0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xb0)%Z) (bv 64)) : word) = Some W_memcpy_xb0.
Proof. vm_refl. Qed.
Lemma D_memcpy_xb0 : decode_any W_memcpy_xb0 = Some (Load SZ4 true 6 11 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xb4 = memcpy+0xb4: 0005a703 *)
Definition W_memcpy_xb4 : bv 32 := 0x0005a703.
Lemma F_memcpy_xb4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xb4)%Z) (bv 64)) : word) = Some W_memcpy_xb4.
Proof. vm_refl. Qed.
Lemma D_memcpy_xb4 : decode_any W_memcpy_xb4 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xb8 = memcpy+0xb8:          *)
Definition W_memcpy_xb8 : bv 32 := 0x01089393.
Lemma F_memcpy_xb8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xb8)%Z) (bv 64)) : word) = Some W_memcpy_xb8.
Proof. vm_refl. Qed.
Lemma D_memcpy_xb8 : decode_any W_memcpy_xb8 = Some (ShiftImm ALU_SLL 7 17 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xbc = memcpy+0xbc: 0108d89b *)
Definition W_memcpy_xbc : bv 32 := 0x0108d89b.
Lemma F_memcpy_xbc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xbc)%Z) (bv 64)) : word) = Some W_memcpy_xbc.
Proof. vm_refl. Qed.
Lemma D_memcpy_xbc : decode_any W_memcpy_xbc = Some (ShiftImm32 ALU_SRL 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xc0 = memcpy+0xc0: 0103e833 *)
Definition W_memcpy_xc0 : bv 32 := 0x0103e833.
Lemma F_memcpy_xc0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xc0)%Z) (bv 64)) : word) = Some W_memcpy_xc0.
Proof. vm_refl. Qed.
Lemma D_memcpy_xc0 : decode_any W_memcpy_xc0 = Some (Op ALU_OR 16 7 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xc4 = memcpy+0xc4:          *)
Definition W_memcpy_xc4 : bv 32 := 0x01029393.
Lemma F_memcpy_xc4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xc4)%Z) (bv 64)) : word) = Some W_memcpy_xc4.
Proof. vm_refl. Qed.
Lemma D_memcpy_xc4 : decode_any W_memcpy_xc4 = Some (ShiftImm ALU_SLL 7 5 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xc8 = memcpy+0xc8: 0102d29b *)
Definition W_memcpy_xc8 : bv 32 := 0x0102d29b.
Lemma F_memcpy_xc8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xc8)%Z) (bv 64)) : word) = Some W_memcpy_xc8.
Proof. vm_refl. Qed.
Lemma D_memcpy_xc8 : decode_any W_memcpy_xc8 = Some (ShiftImm32 ALU_SRL 5 5 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xcc = memcpy+0xcc: 0113e8b3 *)
Definition W_memcpy_xcc : bv 32 := 0x0113e8b3.
Lemma F_memcpy_xcc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xcc)%Z) (bv 64)) : word) = Some W_memcpy_xcc.
Proof. vm_refl. Qed.
Lemma D_memcpy_xcc : decode_any W_memcpy_xcc = Some (Op ALU_OR 17 7 17, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xd0 = memcpy+0xd0:          *)
Definition W_memcpy_xd0 : bv 32 := 0x01031393.
Lemma F_memcpy_xd0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xd0)%Z) (bv 64)) : word) = Some W_memcpy_xd0.
Proof. vm_refl. Qed.
Lemma D_memcpy_xd0 : decode_any W_memcpy_xd0 = Some (ShiftImm ALU_SLL 7 6 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xd4 = memcpy+0xd4: 0103531b *)
Definition W_memcpy_xd4 : bv 32 := 0x0103531b.
Lemma F_memcpy_xd4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xd4)%Z) (bv 64)) : word) = Some W_memcpy_xd4.
Proof. vm_refl. Qed.
Lemma D_memcpy_xd4 : decode_any W_memcpy_xd4 = Some (ShiftImm32 ALU_SRL 6 6 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xd8 = memcpy+0xd8: 0053e2b3 *)
Definition W_memcpy_xd8 : bv 32 := 0x0053e2b3.
Lemma F_memcpy_xd8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xd8)%Z) (bv 64)) : word) = Some W_memcpy_xd8.
Proof. vm_refl. Qed.
Lemma D_memcpy_xd8 : decode_any W_memcpy_xd8 = Some (Op ALU_OR 5 7 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xdc = memcpy+0xdc:          *)
Definition W_memcpy_xdc : bv 32 := 0x01071393.
Lemma F_memcpy_xdc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xdc)%Z) (bv 64)) : word) = Some W_memcpy_xdc.
Proof. vm_refl. Qed.
Lemma D_memcpy_xdc : decode_any W_memcpy_xdc = Some (ShiftImm ALU_SLL 7 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xe0 = memcpy+0xe0: 0063e333 *)
Definition W_memcpy_xe0 : bv 32 := 0x0063e333.
Lemma F_memcpy_xe0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xe0)%Z) (bv 64)) : word) = Some W_memcpy_xe0.
Proof. vm_refl. Qed.
Lemma D_memcpy_xe0 : decode_any W_memcpy_xe0 = Some (Op ALU_OR 6 7 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xe4 = memcpy+0xe4: ff060613 *)
Definition W_memcpy_xe4 : bv 32 := 0xff060613.
Lemma F_memcpy_xe4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xe4)%Z) (bv 64)) : word) = Some W_memcpy_xe4.
Proof. vm_refl. Qed.
Lemma D_memcpy_xe4 : decode_any W_memcpy_xe4 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xe8 = memcpy+0xe8: 0106a023 *)
Definition W_memcpy_xe8 : bv 32 := 0x0106a023.
Lemma F_memcpy_xe8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xe8)%Z) (bv 64)) : word) = Some W_memcpy_xe8.
Proof. vm_refl. Qed.
Lemma D_memcpy_xe8 : decode_any W_memcpy_xe8 = Some (Store SZ4 13 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xec = memcpy+0xec: 0116a223 *)
Definition W_memcpy_xec : bv 32 := 0x0116a223.
Lemma F_memcpy_xec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xec)%Z) (bv 64)) : word) = Some W_memcpy_xec.
Proof. vm_refl. Qed.
Lemma D_memcpy_xec : decode_any W_memcpy_xec = Some (Store SZ4 13 17 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xf0 = memcpy+0xf0: 0056a423 *)
Definition W_memcpy_xf0 : bv 32 := 0x0056a423.
Lemma F_memcpy_xf0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xf0)%Z) (bv 64)) : word) = Some W_memcpy_xf0.
Proof. vm_refl. Qed.
Lemma D_memcpy_xf0 : decode_any W_memcpy_xf0 = Some (Store SZ4 13 5 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xf4 = memcpy+0xf4: 0066a623 *)
Definition W_memcpy_xf4 : bv 32 := 0x0066a623.
Lemma F_memcpy_xf4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xf4)%Z) (bv 64)) : word) = Some W_memcpy_xf4.
Proof. vm_refl. Qed.
Lemma D_memcpy_xf4 : decode_any W_memcpy_xf4 = Some (Store SZ4 13 6 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xf8 = memcpy+0xf8:          *)
Definition W_memcpy_xf8 : bv 32 := 0x01068693.
Lemma F_memcpy_xf8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xf8)%Z) (bv 64)) : word) = Some W_memcpy_xf8.
Proof. vm_refl. Qed.
Lemma D_memcpy_xf8 : decode_any W_memcpy_xf8 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0xfc = memcpy+0xfc:          *)
Definition W_memcpy_xfc : bv 32 := 0x01058593.
Lemma F_memcpy_xfc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0xfc)%Z) (bv 64)) : word) = Some W_memcpy_xfc.
Proof. vm_refl. Qed.
Lemma D_memcpy_xfc : decode_any W_memcpy_xfc = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x100 = memcpy+0x100: fac7e2e3 *)
Definition W_memcpy_x100 : bv 32 := 0xfac7e2e3.
Lemma F_memcpy_x100 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x100)%Z) (bv 64)) : word) = Some W_memcpy_x100.
Proof. vm_refl. Qed.
Lemma D_memcpy_x100 : decode_any W_memcpy_x100 = Some (Branch BC_LTU 15 12 8100, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x104 = memcpy+0x104: ff258593 *)
Definition W_memcpy_x104 : bv 32 := 0xff258593.
Lemma F_memcpy_x104 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x104)%Z) (bv 64)) : word) = Some W_memcpy_x104.
Proof. vm_refl. Qed.
Lemma D_memcpy_x104 : decode_any W_memcpy_x104 = Some (OpImm ALU_ADD 11 11 4082, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x108 = memcpy+0x108:          *)
Definition W_memcpy_x108 : bv 32 := 0x01000713.
Lemma F_memcpy_x108 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x108)%Z) (bv 64)) : word) = Some W_memcpy_x108.
Proof. vm_refl. Qed.
Lemma D_memcpy_x108 : decode_any W_memcpy_x108 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x10c = memcpy+0x10c: f4e66ae3 *)
Definition W_memcpy_x10c : bv 32 := 0xf4e66ae3.
Lemma F_memcpy_x10c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x10c)%Z) (bv 64)) : word) = Some W_memcpy_x10c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x10c : decode_any W_memcpy_x10c = Some (Branch BC_LTU 12 14 8020, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x110 = memcpy+0x110: 19c0006f *)
Definition W_memcpy_x110 : bv 32 := 0x19c0006f.
Lemma F_memcpy_x110 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x110)%Z) (bv 64)) : word) = Some W_memcpy_x110.
Proof. vm_refl. Qed.
Lemma D_memcpy_x110 : decode_any W_memcpy_x110 = Some (Jal 0 412, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x114 = memcpy+0x114: 00050693 *)
Definition W_memcpy_x114 : bv 32 := 0x00050693.
Lemma F_memcpy_x114 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x114)%Z) (bv 64)) : word) = Some W_memcpy_x114.
Proof. vm_refl. Qed.
Lemma D_memcpy_x114 : decode_any W_memcpy_x114 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x118 = memcpy+0x118:          *)
Definition W_memcpy_x118 : bv 32 := 0x00357793.
Lemma F_memcpy_x118 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x118)%Z) (bv 64)) : word) = Some W_memcpy_x118.
Proof. vm_refl. Qed.
Lemma D_memcpy_x118 : decode_any W_memcpy_x118 = Some (OpImm ALU_AND 15 10 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x11c = memcpy+0x11c: f2079ae3 *)
Definition W_memcpy_x11c : bv 32 := 0xf2079ae3.
Lemma F_memcpy_x11c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x11c)%Z) (bv 64)) : word) = Some W_memcpy_x11c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x11c : decode_any W_memcpy_x11c = Some (Branch BC_NE 15 0 7988, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x120 = memcpy+0x120:          *)
Definition W_memcpy_x120 : bv 32 := 0x01000713.
Lemma F_memcpy_x120 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x120)%Z) (bv 64)) : word) = Some W_memcpy_x120.
Proof. vm_refl. Qed.
Lemma D_memcpy_x120 : decode_any W_memcpy_x120 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x124 = memcpy+0x124: 02e66c63 *)
Definition W_memcpy_x124 : bv 32 := 0x02e66c63.
Lemma F_memcpy_x124 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x124)%Z) (bv 64)) : word) = Some W_memcpy_x124.
Proof. vm_refl. Qed.
Lemma D_memcpy_x124 : decode_any W_memcpy_x124 = Some (Branch BC_LTU 12 14 56, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x128 = memcpy+0x128: 00f00713 *)
Definition W_memcpy_x128 : bv 32 := 0x00f00713.
Lemma F_memcpy_x128 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x128)%Z) (bv 64)) : word) = Some W_memcpy_x128.
Proof. vm_refl. Qed.
Lemma D_memcpy_x128 : decode_any W_memcpy_x128 = Some (OpImm ALU_ADD 14 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x12c = memcpy+0x12c: 0005a783 *)
Definition W_memcpy_x12c : bv 32 := 0x0005a783.
Lemma F_memcpy_x12c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x12c)%Z) (bv 64)) : word) = Some W_memcpy_x12c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x12c : decode_any W_memcpy_x12c = Some (Load SZ4 true 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x130 = memcpy+0x130: 0045a803 *)
Definition W_memcpy_x130 : bv 32 := 0x0045a803.
Lemma F_memcpy_x130 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x130)%Z) (bv 64)) : word) = Some W_memcpy_x130.
Proof. vm_refl. Qed.
Lemma D_memcpy_x130 : decode_any W_memcpy_x130 = Some (Load SZ4 true 16 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x134 = memcpy+0x134: 0085a883 *)
Definition W_memcpy_x134 : bv 32 := 0x0085a883.
Lemma F_memcpy_x134 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x134)%Z) (bv 64)) : word) = Some W_memcpy_x134.
Proof. vm_refl. Qed.
Lemma D_memcpy_x134 : decode_any W_memcpy_x134 = Some (Load SZ4 true 17 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x138 = memcpy+0x138: 00c5a283 *)
Definition W_memcpy_x138 : bv 32 := 0x00c5a283.
Lemma F_memcpy_x138 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x138)%Z) (bv 64)) : word) = Some W_memcpy_x138.
Proof. vm_refl. Qed.
Lemma D_memcpy_x138 : decode_any W_memcpy_x138 = Some (Load SZ4 true 5 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x13c = memcpy+0x13c:          *)
Definition W_memcpy_x13c : bv 32 := 0x01058593.
Lemma F_memcpy_x13c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x13c)%Z) (bv 64)) : word) = Some W_memcpy_x13c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x13c : decode_any W_memcpy_x13c = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x140 = memcpy+0x140: ff060613 *)
Definition W_memcpy_x140 : bv 32 := 0xff060613.
Lemma F_memcpy_x140 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x140)%Z) (bv 64)) : word) = Some W_memcpy_x140.
Proof. vm_refl. Qed.
Lemma D_memcpy_x140 : decode_any W_memcpy_x140 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x144 = memcpy+0x144: 00f6a023 *)
Definition W_memcpy_x144 : bv 32 := 0x00f6a023.
Lemma F_memcpy_x144 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x144)%Z) (bv 64)) : word) = Some W_memcpy_x144.
Proof. vm_refl. Qed.
Lemma D_memcpy_x144 : decode_any W_memcpy_x144 = Some (Store SZ4 13 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x148 = memcpy+0x148: 0106a223 *)
Definition W_memcpy_x148 : bv 32 := 0x0106a223.
Lemma F_memcpy_x148 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x148)%Z) (bv 64)) : word) = Some W_memcpy_x148.
Proof. vm_refl. Qed.
Lemma D_memcpy_x148 : decode_any W_memcpy_x148 = Some (Store SZ4 13 16 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x14c = memcpy+0x14c: 0116a423 *)
Definition W_memcpy_x14c : bv 32 := 0x0116a423.
Lemma F_memcpy_x14c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x14c)%Z) (bv 64)) : word) = Some W_memcpy_x14c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x14c : decode_any W_memcpy_x14c = Some (Store SZ4 13 17 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x150 = memcpy+0x150: 0056a623 *)
Definition W_memcpy_x150 : bv 32 := 0x0056a623.
Lemma F_memcpy_x150 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x150)%Z) (bv 64)) : word) = Some W_memcpy_x150.
Proof. vm_refl. Qed.
Lemma D_memcpy_x150 : decode_any W_memcpy_x150 = Some (Store SZ4 13 5 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x154 = memcpy+0x154:          *)
Definition W_memcpy_x154 : bv 32 := 0x01068693.
Lemma F_memcpy_x154 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x154)%Z) (bv 64)) : word) = Some W_memcpy_x154.
Proof. vm_refl. Qed.
Lemma D_memcpy_x154 : decode_any W_memcpy_x154 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x158 = memcpy+0x158: fcc76ae3 *)
Definition W_memcpy_x158 : bv 32 := 0xfcc76ae3.
Lemma F_memcpy_x158 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x158)%Z) (bv 64)) : word) = Some W_memcpy_x158.
Proof. vm_refl. Qed.
Lemma D_memcpy_x158 : decode_any W_memcpy_x158 = Some (Branch BC_LTU 14 12 8148, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x15c = memcpy+0x15c:          *)
Definition W_memcpy_x15c : bv 32 := 0x00800713.
Lemma F_memcpy_x15c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x15c)%Z) (bv 64)) : word) = Some W_memcpy_x15c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x15c : decode_any W_memcpy_x15c = Some (OpImm ALU_ADD 14 0 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x160 = memcpy+0x160: 00e66e63 *)
Definition W_memcpy_x160 : bv 32 := 0x00e66e63.
Lemma F_memcpy_x160 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x160)%Z) (bv 64)) : word) = Some W_memcpy_x160.
Proof. vm_refl. Qed.
Lemma D_memcpy_x160 : decode_any W_memcpy_x160 = Some (Branch BC_LTU 12 14 28, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x164 = memcpy+0x164: 0005a703 *)
Definition W_memcpy_x164 : bv 32 := 0x0005a703.
Lemma F_memcpy_x164 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x164)%Z) (bv 64)) : word) = Some W_memcpy_x164.
Proof. vm_refl. Qed.
Lemma D_memcpy_x164 : decode_any W_memcpy_x164 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x168 = memcpy+0x168: 0045a783 *)
Definition W_memcpy_x168 : bv 32 := 0x0045a783.
Lemma F_memcpy_x168 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x168)%Z) (bv 64)) : word) = Some W_memcpy_x168.
Proof. vm_refl. Qed.
Lemma D_memcpy_x168 : decode_any W_memcpy_x168 = Some (Load SZ4 true 15 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x16c = memcpy+0x16c: 00e6a023 *)
Definition W_memcpy_x16c : bv 32 := 0x00e6a023.
Lemma F_memcpy_x16c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x16c)%Z) (bv 64)) : word) = Some W_memcpy_x16c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x16c : decode_any W_memcpy_x16c = Some (Store SZ4 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x170 = memcpy+0x170: 00f6a223 *)
Definition W_memcpy_x170 : bv 32 := 0x00f6a223.
Lemma F_memcpy_x170 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x170)%Z) (bv 64)) : word) = Some W_memcpy_x170.
Proof. vm_refl. Qed.
Lemma D_memcpy_x170 : decode_any W_memcpy_x170 = Some (Store SZ4 13 15 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x174 = memcpy+0x174:          *)
Definition W_memcpy_x174 : bv 32 := 0x00868693.
Lemma F_memcpy_x174 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x174)%Z) (bv 64)) : word) = Some W_memcpy_x174.
Proof. vm_refl. Qed.
Lemma D_memcpy_x174 : decode_any W_memcpy_x174 = Some (OpImm ALU_ADD 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x178 = memcpy+0x178:          *)
Definition W_memcpy_x178 : bv 32 := 0x00858593.
Lemma F_memcpy_x178 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x178)%Z) (bv 64)) : word) = Some W_memcpy_x178.
Proof. vm_refl. Qed.
Lemma D_memcpy_x178 : decode_any W_memcpy_x178 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x17c = memcpy+0x17c:          *)
Definition W_memcpy_x17c : bv 32 := 0x00467713.
Lemma F_memcpy_x17c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x17c)%Z) (bv 64)) : word) = Some W_memcpy_x17c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x17c : decode_any W_memcpy_x17c = Some (OpImm ALU_AND 14 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x180 = memcpy+0x180: 24070063 *)
Definition W_memcpy_x180 : bv 32 := 0x24070063.
Lemma F_memcpy_x180 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x180)%Z) (bv 64)) : word) = Some W_memcpy_x180.
Proof. vm_refl. Qed.
Lemma D_memcpy_x180 : decode_any W_memcpy_x180 = Some (Branch BC_EQ 14 0 576, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x184 = memcpy+0x184: 0005a703 *)
Definition W_memcpy_x184 : bv 32 := 0x0005a703.
Lemma F_memcpy_x184 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x184)%Z) (bv 64)) : word) = Some W_memcpy_x184.
Proof. vm_refl. Qed.
Lemma D_memcpy_x184 : decode_any W_memcpy_x184 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x188 = memcpy+0x188:          *)
Definition W_memcpy_x188 : bv 32 := 0x00458593.
Lemma F_memcpy_x188 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x188)%Z) (bv 64)) : word) = Some W_memcpy_x188.
Proof. vm_refl. Qed.
Lemma D_memcpy_x188 : decode_any W_memcpy_x188 = Some (OpImm ALU_ADD 11 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x18c = memcpy+0x18c: 00e6a023 *)
Definition W_memcpy_x18c : bv 32 := 0x00e6a023.
Lemma F_memcpy_x18c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x18c)%Z) (bv 64)) : word) = Some W_memcpy_x18c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x18c : decode_any W_memcpy_x18c = Some (Store SZ4 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x190 = memcpy+0x190:          *)
Definition W_memcpy_x190 : bv 32 := 0x00468693.
Lemma F_memcpy_x190 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x190)%Z) (bv 64)) : word) = Some W_memcpy_x190.
Proof. vm_refl. Qed.
Lemma D_memcpy_x190 : decode_any W_memcpy_x190 = Some (OpImm ALU_ADD 13 13 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x194 = memcpy+0x194: 22c0006f *)
Definition W_memcpy_x194 : bv 32 := 0x22c0006f.
Lemma F_memcpy_x194 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x194)%Z) (bv 64)) : word) = Some W_memcpy_x194.
Proof. vm_refl. Qed.
Lemma D_memcpy_x194 : decode_any W_memcpy_x194 = Some (Jal 0 556, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x198 = memcpy+0x198: 00e68023 *)
Definition W_memcpy_x198 : bv 32 := 0x00e68023.
Lemma F_memcpy_x198 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x198)%Z) (bv 64)) : word) = Some W_memcpy_x198.
Proof. vm_refl. Qed.
Lemma D_memcpy_x198 : decode_any W_memcpy_x198 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x19c = memcpy+0x19c:          *)
Definition W_memcpy_x19c : bv 32 := 0x00168693.
Lemma F_memcpy_x19c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x19c)%Z) (bv 64)) : word) = Some W_memcpy_x19c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x19c : decode_any W_memcpy_x19c = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1a0 = memcpy+0x1a0: fff60613 *)
Definition W_memcpy_x1a0 : bv 32 := 0xfff60613.
Lemma F_memcpy_x1a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1a0)%Z) (bv 64)) : word) = Some W_memcpy_x1a0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1a0 : decode_any W_memcpy_x1a0 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1a4 = memcpy+0x1a4:          *)
Definition W_memcpy_x1a4 : bv 32 := 0x01058593.
Lemma F_memcpy_x1a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1a4)%Z) (bv 64)) : word) = Some W_memcpy_x1a4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1a4 : decode_any W_memcpy_x1a4 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1a8 = memcpy+0x1a8:          *)
Definition W_memcpy_x1a8 : bv 32 := 0x01200793.
Lemma F_memcpy_x1a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1a8)%Z) (bv 64)) : word) = Some W_memcpy_x1a8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1a8 : decode_any W_memcpy_x1a8 = Some (OpImm ALU_ADD 15 0 18, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1ac = memcpy+0x1ac: 0087581b *)
Definition W_memcpy_x1ac : bv 32 := 0x0087581b.
Lemma F_memcpy_x1ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1ac)%Z) (bv 64)) : word) = Some W_memcpy_x1ac.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1ac : decode_any W_memcpy_x1ac = Some (ShiftImm32 ALU_SRL 16 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1b0 = memcpy+0x1b0: ff45a883 *)
Definition W_memcpy_x1b0 : bv 32 := 0xff45a883.
Lemma F_memcpy_x1b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1b0)%Z) (bv 64)) : word) = Some W_memcpy_x1b0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1b0 : decode_any W_memcpy_x1b0 = Some (Load SZ4 true 17 11 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1b4 = memcpy+0x1b4: ff85a283 *)
Definition W_memcpy_x1b4 : bv 32 := 0xff85a283.
Lemma F_memcpy_x1b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1b4)%Z) (bv 64)) : word) = Some W_memcpy_x1b4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1b4 : decode_any W_memcpy_x1b4 = Some (Load SZ4 true 5 11 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1b8 = memcpy+0x1b8: ffc5a303 *)
Definition W_memcpy_x1b8 : bv 32 := 0xffc5a303.
Lemma F_memcpy_x1b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1b8)%Z) (bv 64)) : word) = Some W_memcpy_x1b8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1b8 : decode_any W_memcpy_x1b8 = Some (Load SZ4 true 6 11 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1bc = memcpy+0x1bc: 0005a703 *)
Definition W_memcpy_x1bc : bv 32 := 0x0005a703.
Lemma F_memcpy_x1bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1bc)%Z) (bv 64)) : word) = Some W_memcpy_x1bc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1bc : decode_any W_memcpy_x1bc = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1c0 = memcpy+0x1c0:          *)
Definition W_memcpy_x1c0 : bv 32 := 0x01889393.
Lemma F_memcpy_x1c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1c0)%Z) (bv 64)) : word) = Some W_memcpy_x1c0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1c0 : decode_any W_memcpy_x1c0 = Some (ShiftImm ALU_SLL 7 17 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1c4 = memcpy+0x1c4: 0088d89b *)
Definition W_memcpy_x1c4 : bv 32 := 0x0088d89b.
Lemma F_memcpy_x1c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1c4)%Z) (bv 64)) : word) = Some W_memcpy_x1c4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1c4 : decode_any W_memcpy_x1c4 = Some (ShiftImm32 ALU_SRL 17 17 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1c8 = memcpy+0x1c8: 0103e833 *)
Definition W_memcpy_x1c8 : bv 32 := 0x0103e833.
Lemma F_memcpy_x1c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1c8)%Z) (bv 64)) : word) = Some W_memcpy_x1c8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1c8 : decode_any W_memcpy_x1c8 = Some (Op ALU_OR 16 7 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1cc = memcpy+0x1cc:          *)
Definition W_memcpy_x1cc : bv 32 := 0x01829393.
Lemma F_memcpy_x1cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1cc)%Z) (bv 64)) : word) = Some W_memcpy_x1cc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1cc : decode_any W_memcpy_x1cc = Some (ShiftImm ALU_SLL 7 5 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1d0 = memcpy+0x1d0: 0082d29b *)
Definition W_memcpy_x1d0 : bv 32 := 0x0082d29b.
Lemma F_memcpy_x1d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1d0)%Z) (bv 64)) : word) = Some W_memcpy_x1d0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1d0 : decode_any W_memcpy_x1d0 = Some (ShiftImm32 ALU_SRL 5 5 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1d4 = memcpy+0x1d4: 0113e8b3 *)
Definition W_memcpy_x1d4 : bv 32 := 0x0113e8b3.
Lemma F_memcpy_x1d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1d4)%Z) (bv 64)) : word) = Some W_memcpy_x1d4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1d4 : decode_any W_memcpy_x1d4 = Some (Op ALU_OR 17 7 17, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1d8 = memcpy+0x1d8:          *)
Definition W_memcpy_x1d8 : bv 32 := 0x01831393.
Lemma F_memcpy_x1d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1d8)%Z) (bv 64)) : word) = Some W_memcpy_x1d8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1d8 : decode_any W_memcpy_x1d8 = Some (ShiftImm ALU_SLL 7 6 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1dc = memcpy+0x1dc: 0083531b *)
Definition W_memcpy_x1dc : bv 32 := 0x0083531b.
Lemma F_memcpy_x1dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1dc)%Z) (bv 64)) : word) = Some W_memcpy_x1dc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1dc : decode_any W_memcpy_x1dc = Some (ShiftImm32 ALU_SRL 6 6 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1e0 = memcpy+0x1e0: 0053e2b3 *)
Definition W_memcpy_x1e0 : bv 32 := 0x0053e2b3.
Lemma F_memcpy_x1e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1e0)%Z) (bv 64)) : word) = Some W_memcpy_x1e0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1e0 : decode_any W_memcpy_x1e0 = Some (Op ALU_OR 5 7 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1e4 = memcpy+0x1e4:          *)
Definition W_memcpy_x1e4 : bv 32 := 0x01871393.
Lemma F_memcpy_x1e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1e4)%Z) (bv 64)) : word) = Some W_memcpy_x1e4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1e4 : decode_any W_memcpy_x1e4 = Some (ShiftImm ALU_SLL 7 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1e8 = memcpy+0x1e8: 0063e333 *)
Definition W_memcpy_x1e8 : bv 32 := 0x0063e333.
Lemma F_memcpy_x1e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1e8)%Z) (bv 64)) : word) = Some W_memcpy_x1e8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1e8 : decode_any W_memcpy_x1e8 = Some (Op ALU_OR 6 7 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1ec = memcpy+0x1ec: ff060613 *)
Definition W_memcpy_x1ec : bv 32 := 0xff060613.
Lemma F_memcpy_x1ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1ec)%Z) (bv 64)) : word) = Some W_memcpy_x1ec.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1ec : decode_any W_memcpy_x1ec = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1f0 = memcpy+0x1f0: 0106a023 *)
Definition W_memcpy_x1f0 : bv 32 := 0x0106a023.
Lemma F_memcpy_x1f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1f0)%Z) (bv 64)) : word) = Some W_memcpy_x1f0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1f0 : decode_any W_memcpy_x1f0 = Some (Store SZ4 13 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1f4 = memcpy+0x1f4: 0116a223 *)
Definition W_memcpy_x1f4 : bv 32 := 0x0116a223.
Lemma F_memcpy_x1f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1f4)%Z) (bv 64)) : word) = Some W_memcpy_x1f4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1f4 : decode_any W_memcpy_x1f4 = Some (Store SZ4 13 17 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1f8 = memcpy+0x1f8: 0056a423 *)
Definition W_memcpy_x1f8 : bv 32 := 0x0056a423.
Lemma F_memcpy_x1f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1f8)%Z) (bv 64)) : word) = Some W_memcpy_x1f8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1f8 : decode_any W_memcpy_x1f8 = Some (Store SZ4 13 5 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x1fc = memcpy+0x1fc: 0066a623 *)
Definition W_memcpy_x1fc : bv 32 := 0x0066a623.
Lemma F_memcpy_x1fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x1fc)%Z) (bv 64)) : word) = Some W_memcpy_x1fc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x1fc : decode_any W_memcpy_x1fc = Some (Store SZ4 13 6 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x200 = memcpy+0x200:          *)
Definition W_memcpy_x200 : bv 32 := 0x01068693.
Lemma F_memcpy_x200 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x200)%Z) (bv 64)) : word) = Some W_memcpy_x200.
Proof. vm_refl. Qed.
Lemma D_memcpy_x200 : decode_any W_memcpy_x200 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x204 = memcpy+0x204:          *)
Definition W_memcpy_x204 : bv 32 := 0x01058593.
Lemma F_memcpy_x204 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x204)%Z) (bv 64)) : word) = Some W_memcpy_x204.
Proof. vm_refl. Qed.
Lemma D_memcpy_x204 : decode_any W_memcpy_x204 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x208 = memcpy+0x208: fac7e2e3 *)
Definition W_memcpy_x208 : bv 32 := 0xfac7e2e3.
Lemma F_memcpy_x208 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x208)%Z) (bv 64)) : word) = Some W_memcpy_x208.
Proof. vm_refl. Qed.
Lemma D_memcpy_x208 : decode_any W_memcpy_x208 = Some (Branch BC_LTU 15 12 8100, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x20c = memcpy+0x20c: ff158593 *)
Definition W_memcpy_x20c : bv 32 := 0xff158593.
Lemma F_memcpy_x20c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x20c)%Z) (bv 64)) : word) = Some W_memcpy_x20c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x20c : decode_any W_memcpy_x20c = Some (OpImm ALU_ADD 11 11 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x210 = memcpy+0x210:          *)
Definition W_memcpy_x210 : bv 32 := 0x01000713.
Lemma F_memcpy_x210 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x210)%Z) (bv 64)) : word) = Some W_memcpy_x210.
Proof. vm_refl. Qed.
Lemma D_memcpy_x210 : decode_any W_memcpy_x210 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x214 = memcpy+0x214: e4e666e3 *)
Definition W_memcpy_x214 : bv 32 := 0xe4e666e3.
Lemma F_memcpy_x214 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x214)%Z) (bv 64)) : word) = Some W_memcpy_x214.
Proof. vm_refl. Qed.
Lemma D_memcpy_x214 : decode_any W_memcpy_x214 = Some (Branch BC_LTU 12 14 7756, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x218 = memcpy+0x218: 0940006f *)
Definition W_memcpy_x218 : bv 32 := 0x0940006f.
Lemma F_memcpy_x218 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x218)%Z) (bv 64)) : word) = Some W_memcpy_x218.
Proof. vm_refl. Qed.
Lemma D_memcpy_x218 : decode_any W_memcpy_x218 = Some (Jal 0 148, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x21c = memcpy+0x21c:          *)
Definition W_memcpy_x21c : bv 32 := 0x00875793.
Lemma F_memcpy_x21c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x21c)%Z) (bv 64)) : word) = Some W_memcpy_x21c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x21c : decode_any W_memcpy_x21c = Some (ShiftImm ALU_SRL 15 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x220 = memcpy+0x220:          *)
Definition W_memcpy_x220 : bv 32 := 0x01075813.
Lemma F_memcpy_x220 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x220)%Z) (bv 64)) : word) = Some W_memcpy_x220.
Proof. vm_refl. Qed.
Lemma D_memcpy_x220 : decode_any W_memcpy_x220 = Some (ShiftImm ALU_SRL 16 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x224 = memcpy+0x224: ffd60613 *)
Definition W_memcpy_x224 : bv 32 := 0xffd60613.
Lemma F_memcpy_x224 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x224)%Z) (bv 64)) : word) = Some W_memcpy_x224.
Proof. vm_refl. Qed.
Lemma D_memcpy_x224 : decode_any W_memcpy_x224 = Some (OpImm ALU_ADD 12 12 4093, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x228 = memcpy+0x228: 00e68023 *)
Definition W_memcpy_x228 : bv 32 := 0x00e68023.
Lemma F_memcpy_x228 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x228)%Z) (bv 64)) : word) = Some W_memcpy_x228.
Proof. vm_refl. Qed.
Lemma D_memcpy_x228 : decode_any W_memcpy_x228 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x22c = memcpy+0x22c: 00f680a3 *)
Definition W_memcpy_x22c : bv 32 := 0x00f680a3.
Lemma F_memcpy_x22c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x22c)%Z) (bv 64)) : word) = Some W_memcpy_x22c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x22c : decode_any W_memcpy_x22c = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x230 = memcpy+0x230:          *)
Definition W_memcpy_x230 : bv 32 := 0x01068123.
Lemma F_memcpy_x230 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x230)%Z) (bv 64)) : word) = Some W_memcpy_x230.
Proof. vm_refl. Qed.
Lemma D_memcpy_x230 : decode_any W_memcpy_x230 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x234 = memcpy+0x234:          *)
Definition W_memcpy_x234 : bv 32 := 0x00368693.
Lemma F_memcpy_x234 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x234)%Z) (bv 64)) : word) = Some W_memcpy_x234.
Proof. vm_refl. Qed.
Lemma D_memcpy_x234 : decode_any W_memcpy_x234 = Some (OpImm ALU_ADD 13 13 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x238 = memcpy+0x238:          *)
Definition W_memcpy_x238 : bv 32 := 0x01058593.
Lemma F_memcpy_x238 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x238)%Z) (bv 64)) : word) = Some W_memcpy_x238.
Proof. vm_refl. Qed.
Lemma D_memcpy_x238 : decode_any W_memcpy_x238 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x23c = memcpy+0x23c:          *)
Definition W_memcpy_x23c : bv 32 := 0x01000793.
Lemma F_memcpy_x23c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x23c)%Z) (bv 64)) : word) = Some W_memcpy_x23c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x23c : decode_any W_memcpy_x23c = Some (OpImm ALU_ADD 15 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x240 = memcpy+0x240: 0187581b *)
Definition W_memcpy_x240 : bv 32 := 0x0187581b.
Lemma F_memcpy_x240 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x240)%Z) (bv 64)) : word) = Some W_memcpy_x240.
Proof. vm_refl. Qed.
Lemma D_memcpy_x240 : decode_any W_memcpy_x240 = Some (ShiftImm32 ALU_SRL 16 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x244 = memcpy+0x244: ff45a883 *)
Definition W_memcpy_x244 : bv 32 := 0xff45a883.
Lemma F_memcpy_x244 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x244)%Z) (bv 64)) : word) = Some W_memcpy_x244.
Proof. vm_refl. Qed.
Lemma D_memcpy_x244 : decode_any W_memcpy_x244 = Some (Load SZ4 true 17 11 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x248 = memcpy+0x248: ff85a283 *)
Definition W_memcpy_x248 : bv 32 := 0xff85a283.
Lemma F_memcpy_x248 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x248)%Z) (bv 64)) : word) = Some W_memcpy_x248.
Proof. vm_refl. Qed.
Lemma D_memcpy_x248 : decode_any W_memcpy_x248 = Some (Load SZ4 true 5 11 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x24c = memcpy+0x24c: ffc5a303 *)
Definition W_memcpy_x24c : bv 32 := 0xffc5a303.
Lemma F_memcpy_x24c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x24c)%Z) (bv 64)) : word) = Some W_memcpy_x24c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x24c : decode_any W_memcpy_x24c = Some (Load SZ4 true 6 11 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x250 = memcpy+0x250: 0005a703 *)
Definition W_memcpy_x250 : bv 32 := 0x0005a703.
Lemma F_memcpy_x250 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x250)%Z) (bv 64)) : word) = Some W_memcpy_x250.
Proof. vm_refl. Qed.
Lemma D_memcpy_x250 : decode_any W_memcpy_x250 = Some (Load SZ4 true 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x254 = memcpy+0x254:          *)
Definition W_memcpy_x254 : bv 32 := 0x00889393.
Lemma F_memcpy_x254 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x254)%Z) (bv 64)) : word) = Some W_memcpy_x254.
Proof. vm_refl. Qed.
Lemma D_memcpy_x254 : decode_any W_memcpy_x254 = Some (ShiftImm ALU_SLL 7 17 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x258 = memcpy+0x258: 0188d89b *)
Definition W_memcpy_x258 : bv 32 := 0x0188d89b.
Lemma F_memcpy_x258 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x258)%Z) (bv 64)) : word) = Some W_memcpy_x258.
Proof. vm_refl. Qed.
Lemma D_memcpy_x258 : decode_any W_memcpy_x258 = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x25c = memcpy+0x25c: 0103e833 *)
Definition W_memcpy_x25c : bv 32 := 0x0103e833.
Lemma F_memcpy_x25c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x25c)%Z) (bv 64)) : word) = Some W_memcpy_x25c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x25c : decode_any W_memcpy_x25c = Some (Op ALU_OR 16 7 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x260 = memcpy+0x260:          *)
Definition W_memcpy_x260 : bv 32 := 0x00829393.
Lemma F_memcpy_x260 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x260)%Z) (bv 64)) : word) = Some W_memcpy_x260.
Proof. vm_refl. Qed.
Lemma D_memcpy_x260 : decode_any W_memcpy_x260 = Some (ShiftImm ALU_SLL 7 5 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x264 = memcpy+0x264: 0182d29b *)
Definition W_memcpy_x264 : bv 32 := 0x0182d29b.
Lemma F_memcpy_x264 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x264)%Z) (bv 64)) : word) = Some W_memcpy_x264.
Proof. vm_refl. Qed.
Lemma D_memcpy_x264 : decode_any W_memcpy_x264 = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x268 = memcpy+0x268: 0113e8b3 *)
Definition W_memcpy_x268 : bv 32 := 0x0113e8b3.
Lemma F_memcpy_x268 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x268)%Z) (bv 64)) : word) = Some W_memcpy_x268.
Proof. vm_refl. Qed.
Lemma D_memcpy_x268 : decode_any W_memcpy_x268 = Some (Op ALU_OR 17 7 17, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x26c = memcpy+0x26c:          *)
Definition W_memcpy_x26c : bv 32 := 0x00831393.
Lemma F_memcpy_x26c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x26c)%Z) (bv 64)) : word) = Some W_memcpy_x26c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x26c : decode_any W_memcpy_x26c = Some (ShiftImm ALU_SLL 7 6 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x270 = memcpy+0x270: 0183531b *)
Definition W_memcpy_x270 : bv 32 := 0x0183531b.
Lemma F_memcpy_x270 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x270)%Z) (bv 64)) : word) = Some W_memcpy_x270.
Proof. vm_refl. Qed.
Lemma D_memcpy_x270 : decode_any W_memcpy_x270 = Some (ShiftImm32 ALU_SRL 6 6 24, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x274 = memcpy+0x274: 0053e2b3 *)
Definition W_memcpy_x274 : bv 32 := 0x0053e2b3.
Lemma F_memcpy_x274 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x274)%Z) (bv 64)) : word) = Some W_memcpy_x274.
Proof. vm_refl. Qed.
Lemma D_memcpy_x274 : decode_any W_memcpy_x274 = Some (Op ALU_OR 5 7 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x278 = memcpy+0x278:          *)
Definition W_memcpy_x278 : bv 32 := 0x00871393.
Lemma F_memcpy_x278 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x278)%Z) (bv 64)) : word) = Some W_memcpy_x278.
Proof. vm_refl. Qed.
Lemma D_memcpy_x278 : decode_any W_memcpy_x278 = Some (ShiftImm ALU_SLL 7 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x27c = memcpy+0x27c: 0063e333 *)
Definition W_memcpy_x27c : bv 32 := 0x0063e333.
Lemma F_memcpy_x27c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x27c)%Z) (bv 64)) : word) = Some W_memcpy_x27c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x27c : decode_any W_memcpy_x27c = Some (Op ALU_OR 6 7 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x280 = memcpy+0x280: ff060613 *)
Definition W_memcpy_x280 : bv 32 := 0xff060613.
Lemma F_memcpy_x280 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x280)%Z) (bv 64)) : word) = Some W_memcpy_x280.
Proof. vm_refl. Qed.
Lemma D_memcpy_x280 : decode_any W_memcpy_x280 = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x284 = memcpy+0x284: 0106a023 *)
Definition W_memcpy_x284 : bv 32 := 0x0106a023.
Lemma F_memcpy_x284 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x284)%Z) (bv 64)) : word) = Some W_memcpy_x284.
Proof. vm_refl. Qed.
Lemma D_memcpy_x284 : decode_any W_memcpy_x284 = Some (Store SZ4 13 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x288 = memcpy+0x288: 0116a223 *)
Definition W_memcpy_x288 : bv 32 := 0x0116a223.
Lemma F_memcpy_x288 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x288)%Z) (bv 64)) : word) = Some W_memcpy_x288.
Proof. vm_refl. Qed.
Lemma D_memcpy_x288 : decode_any W_memcpy_x288 = Some (Store SZ4 13 17 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x28c = memcpy+0x28c: 0056a423 *)
Definition W_memcpy_x28c : bv 32 := 0x0056a423.
Lemma F_memcpy_x28c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x28c)%Z) (bv 64)) : word) = Some W_memcpy_x28c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x28c : decode_any W_memcpy_x28c = Some (Store SZ4 13 5 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x290 = memcpy+0x290: 0066a623 *)
Definition W_memcpy_x290 : bv 32 := 0x0066a623.
Lemma F_memcpy_x290 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x290)%Z) (bv 64)) : word) = Some W_memcpy_x290.
Proof. vm_refl. Qed.
Lemma D_memcpy_x290 : decode_any W_memcpy_x290 = Some (Store SZ4 13 6 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x294 = memcpy+0x294:          *)
Definition W_memcpy_x294 : bv 32 := 0x01068693.
Lemma F_memcpy_x294 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x294)%Z) (bv 64)) : word) = Some W_memcpy_x294.
Proof. vm_refl. Qed.
Lemma D_memcpy_x294 : decode_any W_memcpy_x294 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x298 = memcpy+0x298:          *)
Definition W_memcpy_x298 : bv 32 := 0x01058593.
Lemma F_memcpy_x298 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x298)%Z) (bv 64)) : word) = Some W_memcpy_x298.
Proof. vm_refl. Qed.
Lemma D_memcpy_x298 : decode_any W_memcpy_x298 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x29c = memcpy+0x29c: fac7e2e3 *)
Definition W_memcpy_x29c : bv 32 := 0xfac7e2e3.
Lemma F_memcpy_x29c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x29c)%Z) (bv 64)) : word) = Some W_memcpy_x29c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x29c : decode_any W_memcpy_x29c = Some (Branch BC_LTU 15 12 8100, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2a0 = memcpy+0x2a0: ff358593 *)
Definition W_memcpy_x2a0 : bv 32 := 0xff358593.
Lemma F_memcpy_x2a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2a0)%Z) (bv 64)) : word) = Some W_memcpy_x2a0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2a0 : decode_any W_memcpy_x2a0 = Some (OpImm ALU_ADD 11 11 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2a4 = memcpy+0x2a4:          *)
Definition W_memcpy_x2a4 : bv 32 := 0x01000713.
Lemma F_memcpy_x2a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2a4)%Z) (bv 64)) : word) = Some W_memcpy_x2a4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2a4 : decode_any W_memcpy_x2a4 = Some (OpImm ALU_ADD 14 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2a8 = memcpy+0x2a8: dae66ce3 *)
Definition W_memcpy_x2a8 : bv 32 := 0xdae66ce3.
Lemma F_memcpy_x2a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2a8)%Z) (bv 64)) : word) = Some W_memcpy_x2a8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2a8 : decode_any W_memcpy_x2a8 = Some (Branch BC_LTU 12 14 7608, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2ac = memcpy+0x2ac: 0005c703 *)
Definition W_memcpy_x2ac : bv 32 := 0x0005c703.
Lemma F_memcpy_x2ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2ac)%Z) (bv 64)) : word) = Some W_memcpy_x2ac.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2ac : decode_any W_memcpy_x2ac = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2b0 = memcpy+0x2b0: 0015c783 *)
Definition W_memcpy_x2b0 : bv 32 := 0x0015c783.
Lemma F_memcpy_x2b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2b0)%Z) (bv 64)) : word) = Some W_memcpy_x2b0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2b0 : decode_any W_memcpy_x2b0 = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2b4 = memcpy+0x2b4: 0025c803 *)
Definition W_memcpy_x2b4 : bv 32 := 0x0025c803.
Lemma F_memcpy_x2b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2b4)%Z) (bv 64)) : word) = Some W_memcpy_x2b4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2b4 : decode_any W_memcpy_x2b4 = Some (Load SZ1 false 16 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2b8 = memcpy+0x2b8: 0035c883 *)
Definition W_memcpy_x2b8 : bv 32 := 0x0035c883.
Lemma F_memcpy_x2b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2b8)%Z) (bv 64)) : word) = Some W_memcpy_x2b8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2b8 : decode_any W_memcpy_x2b8 = Some (Load SZ1 false 17 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2bc = memcpy+0x2bc: 0045c283 *)
Definition W_memcpy_x2bc : bv 32 := 0x0045c283.
Lemma F_memcpy_x2bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2bc)%Z) (bv 64)) : word) = Some W_memcpy_x2bc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2bc : decode_any W_memcpy_x2bc = Some (Load SZ1 false 5 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2c0 = memcpy+0x2c0: 0055c303 *)
Definition W_memcpy_x2c0 : bv 32 := 0x0055c303.
Lemma F_memcpy_x2c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2c0)%Z) (bv 64)) : word) = Some W_memcpy_x2c0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2c0 : decode_any W_memcpy_x2c0 = Some (Load SZ1 false 6 11 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2c4 = memcpy+0x2c4: 0065c383 *)
Definition W_memcpy_x2c4 : bv 32 := 0x0065c383.
Lemma F_memcpy_x2c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2c4)%Z) (bv 64)) : word) = Some W_memcpy_x2c4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2c4 : decode_any W_memcpy_x2c4 = Some (Load SZ1 false 7 11 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2c8 = memcpy+0x2c8: 0075ce03 *)
Definition W_memcpy_x2c8 : bv 32 := 0x0075ce03.
Lemma F_memcpy_x2c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2c8)%Z) (bv 64)) : word) = Some W_memcpy_x2c8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2c8 : decode_any W_memcpy_x2c8 = Some (Load SZ1 false 28 11 7, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2cc = memcpy+0x2cc: 00e68023 *)
Definition W_memcpy_x2cc : bv 32 := 0x00e68023.
Lemma F_memcpy_x2cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2cc)%Z) (bv 64)) : word) = Some W_memcpy_x2cc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2cc : decode_any W_memcpy_x2cc = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2d0 = memcpy+0x2d0: 00f680a3 *)
Definition W_memcpy_x2d0 : bv 32 := 0x00f680a3.
Lemma F_memcpy_x2d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2d0)%Z) (bv 64)) : word) = Some W_memcpy_x2d0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2d0 : decode_any W_memcpy_x2d0 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2d4 = memcpy+0x2d4:          *)
Definition W_memcpy_x2d4 : bv 32 := 0x01068123.
Lemma F_memcpy_x2d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2d4)%Z) (bv 64)) : word) = Some W_memcpy_x2d4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2d4 : decode_any W_memcpy_x2d4 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2d8 = memcpy+0x2d8: 011681a3 *)
Definition W_memcpy_x2d8 : bv 32 := 0x011681a3.
Lemma F_memcpy_x2d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2d8)%Z) (bv 64)) : word) = Some W_memcpy_x2d8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2d8 : decode_any W_memcpy_x2d8 = Some (Store SZ1 13 17 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2dc = memcpy+0x2dc: 0085c703 *)
Definition W_memcpy_x2dc : bv 32 := 0x0085c703.
Lemma F_memcpy_x2dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2dc)%Z) (bv 64)) : word) = Some W_memcpy_x2dc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2dc : decode_any W_memcpy_x2dc = Some (Load SZ1 false 14 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2e0 = memcpy+0x2e0: 0095c783 *)
Definition W_memcpy_x2e0 : bv 32 := 0x0095c783.
Lemma F_memcpy_x2e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2e0)%Z) (bv 64)) : word) = Some W_memcpy_x2e0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2e0 : decode_any W_memcpy_x2e0 = Some (Load SZ1 false 15 11 9, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2e4 = memcpy+0x2e4: 00a5c803 *)
Definition W_memcpy_x2e4 : bv 32 := 0x00a5c803.
Lemma F_memcpy_x2e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2e4)%Z) (bv 64)) : word) = Some W_memcpy_x2e4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2e4 : decode_any W_memcpy_x2e4 = Some (Load SZ1 false 16 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2e8 = memcpy+0x2e8: 00b5c883 *)
Definition W_memcpy_x2e8 : bv 32 := 0x00b5c883.
Lemma F_memcpy_x2e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2e8)%Z) (bv 64)) : word) = Some W_memcpy_x2e8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2e8 : decode_any W_memcpy_x2e8 = Some (Load SZ1 false 17 11 11, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2ec = memcpy+0x2ec:          *)
Definition W_memcpy_x2ec : bv 32 := 0x00568223.
Lemma F_memcpy_x2ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2ec)%Z) (bv 64)) : word) = Some W_memcpy_x2ec.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2ec : decode_any W_memcpy_x2ec = Some (Store SZ1 13 5 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2f0 = memcpy+0x2f0: 006682a3 *)
Definition W_memcpy_x2f0 : bv 32 := 0x006682a3.
Lemma F_memcpy_x2f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2f0)%Z) (bv 64)) : word) = Some W_memcpy_x2f0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2f0 : decode_any W_memcpy_x2f0 = Some (Store SZ1 13 6 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2f4 = memcpy+0x2f4:          *)
Definition W_memcpy_x2f4 : bv 32 := 0x00768323.
Lemma F_memcpy_x2f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2f4)%Z) (bv 64)) : word) = Some W_memcpy_x2f4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2f4 : decode_any W_memcpy_x2f4 = Some (Store SZ1 13 7 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2f8 = memcpy+0x2f8: 01c683a3 *)
Definition W_memcpy_x2f8 : bv 32 := 0x01c683a3.
Lemma F_memcpy_x2f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2f8)%Z) (bv 64)) : word) = Some W_memcpy_x2f8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2f8 : decode_any W_memcpy_x2f8 = Some (Store SZ1 13 28 7, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x2fc = memcpy+0x2fc: 00c5c283 *)
Definition W_memcpy_x2fc : bv 32 := 0x00c5c283.
Lemma F_memcpy_x2fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x2fc)%Z) (bv 64)) : word) = Some W_memcpy_x2fc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x2fc : decode_any W_memcpy_x2fc = Some (Load SZ1 false 5 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x300 = memcpy+0x300: 00d5c303 *)
Definition W_memcpy_x300 : bv 32 := 0x00d5c303.
Lemma F_memcpy_x300 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x300)%Z) (bv 64)) : word) = Some W_memcpy_x300.
Proof. vm_refl. Qed.
Lemma D_memcpy_x300 : decode_any W_memcpy_x300 = Some (Load SZ1 false 6 11 13, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x304 = memcpy+0x304: 00e5c383 *)
Definition W_memcpy_x304 : bv 32 := 0x00e5c383.
Lemma F_memcpy_x304 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x304)%Z) (bv 64)) : word) = Some W_memcpy_x304.
Proof. vm_refl. Qed.
Lemma D_memcpy_x304 : decode_any W_memcpy_x304 = Some (Load SZ1 false 7 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x308 = memcpy+0x308: 00f5ce03 *)
Definition W_memcpy_x308 : bv 32 := 0x00f5ce03.
Lemma F_memcpy_x308 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x308)%Z) (bv 64)) : word) = Some W_memcpy_x308.
Proof. vm_refl. Qed.
Lemma D_memcpy_x308 : decode_any W_memcpy_x308 = Some (Load SZ1 false 28 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x30c = memcpy+0x30c:          *)
Definition W_memcpy_x30c : bv 32 := 0x01058593.
Lemma F_memcpy_x30c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x30c)%Z) (bv 64)) : word) = Some W_memcpy_x30c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x30c : decode_any W_memcpy_x30c = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x310 = memcpy+0x310: 00e68423 *)
Definition W_memcpy_x310 : bv 32 := 0x00e68423.
Lemma F_memcpy_x310 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x310)%Z) (bv 64)) : word) = Some W_memcpy_x310.
Proof. vm_refl. Qed.
Lemma D_memcpy_x310 : decode_any W_memcpy_x310 = Some (Store SZ1 13 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x314 = memcpy+0x314: 00f684a3 *)
Definition W_memcpy_x314 : bv 32 := 0x00f684a3.
Lemma F_memcpy_x314 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x314)%Z) (bv 64)) : word) = Some W_memcpy_x314.
Proof. vm_refl. Qed.
Lemma D_memcpy_x314 : decode_any W_memcpy_x314 = Some (Store SZ1 13 15 9, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x318 = memcpy+0x318:          *)
Definition W_memcpy_x318 : bv 32 := 0x01068523.
Lemma F_memcpy_x318 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x318)%Z) (bv 64)) : word) = Some W_memcpy_x318.
Proof. vm_refl. Qed.
Lemma D_memcpy_x318 : decode_any W_memcpy_x318 = Some (Store SZ1 13 16 10, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x31c = memcpy+0x31c: 011685a3 *)
Definition W_memcpy_x31c : bv 32 := 0x011685a3.
Lemma F_memcpy_x31c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x31c)%Z) (bv 64)) : word) = Some W_memcpy_x31c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x31c : decode_any W_memcpy_x31c = Some (Store SZ1 13 17 11, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x320 = memcpy+0x320:          *)
Definition W_memcpy_x320 : bv 32 := 0x01068713.
Lemma F_memcpy_x320 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x320)%Z) (bv 64)) : word) = Some W_memcpy_x320.
Proof. vm_refl. Qed.
Lemma D_memcpy_x320 : decode_any W_memcpy_x320 = Some (OpImm ALU_ADD 14 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x324 = memcpy+0x324:          *)
Definition W_memcpy_x324 : bv 32 := 0x00568623.
Lemma F_memcpy_x324 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x324)%Z) (bv 64)) : word) = Some W_memcpy_x324.
Proof. vm_refl. Qed.
Lemma D_memcpy_x324 : decode_any W_memcpy_x324 = Some (Store SZ1 13 5 12, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x328 = memcpy+0x328: 006686a3 *)
Definition W_memcpy_x328 : bv 32 := 0x006686a3.
Lemma F_memcpy_x328 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x328)%Z) (bv 64)) : word) = Some W_memcpy_x328.
Proof. vm_refl. Qed.
Lemma D_memcpy_x328 : decode_any W_memcpy_x328 = Some (Store SZ1 13 6 13, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x32c = memcpy+0x32c:          *)
Definition W_memcpy_x32c : bv 32 := 0x00768723.
Lemma F_memcpy_x32c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x32c)%Z) (bv 64)) : word) = Some W_memcpy_x32c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x32c : decode_any W_memcpy_x32c = Some (Store SZ1 13 7 14, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x330 = memcpy+0x330: 01c687a3 *)
Definition W_memcpy_x330 : bv 32 := 0x01c687a3.
Lemma F_memcpy_x330 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x330)%Z) (bv 64)) : word) = Some W_memcpy_x330.
Proof. vm_refl. Qed.
Lemma D_memcpy_x330 : decode_any W_memcpy_x330 = Some (Store SZ1 13 28 15, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x334 = memcpy+0x334:          *)
Definition W_memcpy_x334 : bv 32 := 0x00070693.
Lemma F_memcpy_x334 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x334)%Z) (bv 64)) : word) = Some W_memcpy_x334.
Proof. vm_refl. Qed.
Lemma D_memcpy_x334 : decode_any W_memcpy_x334 = Some (OpImm ALU_ADD 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x338 = memcpy+0x338:          *)
Definition W_memcpy_x338 : bv 32 := 0x00867713.
Lemma F_memcpy_x338 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x338)%Z) (bv 64)) : word) = Some W_memcpy_x338.
Proof. vm_refl. Qed.
Lemma D_memcpy_x338 : decode_any W_memcpy_x338 = Some (OpImm ALU_AND 14 12 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x33c = memcpy+0x33c: d20706e3 *)
Definition W_memcpy_x33c : bv 32 := 0xd20706e3.
Lemma F_memcpy_x33c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x33c)%Z) (bv 64)) : word) = Some W_memcpy_x33c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x33c : decode_any W_memcpy_x33c = Some (Branch BC_EQ 14 0 7468, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x340 = memcpy+0x340: 0005c703 *)
Definition W_memcpy_x340 : bv 32 := 0x0005c703.
Lemma F_memcpy_x340 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x340)%Z) (bv 64)) : word) = Some W_memcpy_x340.
Proof. vm_refl. Qed.
Lemma D_memcpy_x340 : decode_any W_memcpy_x340 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x344 = memcpy+0x344: 0015c783 *)
Definition W_memcpy_x344 : bv 32 := 0x0015c783.
Lemma F_memcpy_x344 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x344)%Z) (bv 64)) : word) = Some W_memcpy_x344.
Proof. vm_refl. Qed.
Lemma D_memcpy_x344 : decode_any W_memcpy_x344 = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x348 = memcpy+0x348: 0025c803 *)
Definition W_memcpy_x348 : bv 32 := 0x0025c803.
Lemma F_memcpy_x348 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x348)%Z) (bv 64)) : word) = Some W_memcpy_x348.
Proof. vm_refl. Qed.
Lemma D_memcpy_x348 : decode_any W_memcpy_x348 = Some (Load SZ1 false 16 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x34c = memcpy+0x34c: 0035c883 *)
Definition W_memcpy_x34c : bv 32 := 0x0035c883.
Lemma F_memcpy_x34c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x34c)%Z) (bv 64)) : word) = Some W_memcpy_x34c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x34c : decode_any W_memcpy_x34c = Some (Load SZ1 false 17 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x350 = memcpy+0x350: 0045c283 *)
Definition W_memcpy_x350 : bv 32 := 0x0045c283.
Lemma F_memcpy_x350 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x350)%Z) (bv 64)) : word) = Some W_memcpy_x350.
Proof. vm_refl. Qed.
Lemma D_memcpy_x350 : decode_any W_memcpy_x350 = Some (Load SZ1 false 5 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x354 = memcpy+0x354: 0055c303 *)
Definition W_memcpy_x354 : bv 32 := 0x0055c303.
Lemma F_memcpy_x354 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x354)%Z) (bv 64)) : word) = Some W_memcpy_x354.
Proof. vm_refl. Qed.
Lemma D_memcpy_x354 : decode_any W_memcpy_x354 = Some (Load SZ1 false 6 11 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x358 = memcpy+0x358: 0065c383 *)
Definition W_memcpy_x358 : bv 32 := 0x0065c383.
Lemma F_memcpy_x358 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x358)%Z) (bv 64)) : word) = Some W_memcpy_x358.
Proof. vm_refl. Qed.
Lemma D_memcpy_x358 : decode_any W_memcpy_x358 = Some (Load SZ1 false 7 11 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x35c = memcpy+0x35c: 0075ce03 *)
Definition W_memcpy_x35c : bv 32 := 0x0075ce03.
Lemma F_memcpy_x35c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x35c)%Z) (bv 64)) : word) = Some W_memcpy_x35c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x35c : decode_any W_memcpy_x35c = Some (Load SZ1 false 28 11 7, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x360 = memcpy+0x360:          *)
Definition W_memcpy_x360 : bv 32 := 0x00858593.
Lemma F_memcpy_x360 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x360)%Z) (bv 64)) : word) = Some W_memcpy_x360.
Proof. vm_refl. Qed.
Lemma D_memcpy_x360 : decode_any W_memcpy_x360 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x364 = memcpy+0x364: 00e68023 *)
Definition W_memcpy_x364 : bv 32 := 0x00e68023.
Lemma F_memcpy_x364 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x364)%Z) (bv 64)) : word) = Some W_memcpy_x364.
Proof. vm_refl. Qed.
Lemma D_memcpy_x364 : decode_any W_memcpy_x364 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x368 = memcpy+0x368: 00f680a3 *)
Definition W_memcpy_x368 : bv 32 := 0x00f680a3.
Lemma F_memcpy_x368 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x368)%Z) (bv 64)) : word) = Some W_memcpy_x368.
Proof. vm_refl. Qed.
Lemma D_memcpy_x368 : decode_any W_memcpy_x368 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x36c = memcpy+0x36c:          *)
Definition W_memcpy_x36c : bv 32 := 0x01068123.
Lemma F_memcpy_x36c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x36c)%Z) (bv 64)) : word) = Some W_memcpy_x36c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x36c : decode_any W_memcpy_x36c = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x370 = memcpy+0x370: 011681a3 *)
Definition W_memcpy_x370 : bv 32 := 0x011681a3.
Lemma F_memcpy_x370 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x370)%Z) (bv 64)) : word) = Some W_memcpy_x370.
Proof. vm_refl. Qed.
Lemma D_memcpy_x370 : decode_any W_memcpy_x370 = Some (Store SZ1 13 17 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x374 = memcpy+0x374:          *)
Definition W_memcpy_x374 : bv 32 := 0x00868713.
Lemma F_memcpy_x374 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x374)%Z) (bv 64)) : word) = Some W_memcpy_x374.
Proof. vm_refl. Qed.
Lemma D_memcpy_x374 : decode_any W_memcpy_x374 = Some (OpImm ALU_ADD 14 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x378 = memcpy+0x378:          *)
Definition W_memcpy_x378 : bv 32 := 0x00568223.
Lemma F_memcpy_x378 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x378)%Z) (bv 64)) : word) = Some W_memcpy_x378.
Proof. vm_refl. Qed.
Lemma D_memcpy_x378 : decode_any W_memcpy_x378 = Some (Store SZ1 13 5 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x37c = memcpy+0x37c: 006682a3 *)
Definition W_memcpy_x37c : bv 32 := 0x006682a3.
Lemma F_memcpy_x37c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x37c)%Z) (bv 64)) : word) = Some W_memcpy_x37c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x37c : decode_any W_memcpy_x37c = Some (Store SZ1 13 6 5, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x380 = memcpy+0x380:          *)
Definition W_memcpy_x380 : bv 32 := 0x00768323.
Lemma F_memcpy_x380 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x380)%Z) (bv 64)) : word) = Some W_memcpy_x380.
Proof. vm_refl. Qed.
Lemma D_memcpy_x380 : decode_any W_memcpy_x380 = Some (Store SZ1 13 7 6, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x384 = memcpy+0x384: 01c683a3 *)
Definition W_memcpy_x384 : bv 32 := 0x01c683a3.
Lemma F_memcpy_x384 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x384)%Z) (bv 64)) : word) = Some W_memcpy_x384.
Proof. vm_refl. Qed.
Lemma D_memcpy_x384 : decode_any W_memcpy_x384 = Some (Store SZ1 13 28 7, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x388 = memcpy+0x388:          *)
Definition W_memcpy_x388 : bv 32 := 0x00070693.
Lemma F_memcpy_x388 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x388)%Z) (bv 64)) : word) = Some W_memcpy_x388.
Proof. vm_refl. Qed.
Lemma D_memcpy_x388 : decode_any W_memcpy_x388 = Some (OpImm ALU_ADD 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x38c = memcpy+0x38c:          *)
Definition W_memcpy_x38c : bv 32 := 0x00467713.
Lemma F_memcpy_x38c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x38c)%Z) (bv 64)) : word) = Some W_memcpy_x38c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x38c : decode_any W_memcpy_x38c = Some (OpImm ALU_AND 14 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x390 = memcpy+0x390:          *)
Definition W_memcpy_x390 : bv 32 := 0x02070863.
Lemma F_memcpy_x390 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x390)%Z) (bv 64)) : word) = Some W_memcpy_x390.
Proof. vm_refl. Qed.
Lemma D_memcpy_x390 : decode_any W_memcpy_x390 = Some (Branch BC_EQ 14 0 48, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x394 = memcpy+0x394: 0005c703 *)
Definition W_memcpy_x394 : bv 32 := 0x0005c703.
Lemma F_memcpy_x394 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x394)%Z) (bv 64)) : word) = Some W_memcpy_x394.
Proof. vm_refl. Qed.
Lemma D_memcpy_x394 : decode_any W_memcpy_x394 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x398 = memcpy+0x398: 0015c783 *)
Definition W_memcpy_x398 : bv 32 := 0x0015c783.
Lemma F_memcpy_x398 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x398)%Z) (bv 64)) : word) = Some W_memcpy_x398.
Proof. vm_refl. Qed.
Lemma D_memcpy_x398 : decode_any W_memcpy_x398 = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x39c = memcpy+0x39c: 0025c803 *)
Definition W_memcpy_x39c : bv 32 := 0x0025c803.
Lemma F_memcpy_x39c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x39c)%Z) (bv 64)) : word) = Some W_memcpy_x39c.
Proof. vm_refl. Qed.
Lemma D_memcpy_x39c : decode_any W_memcpy_x39c = Some (Load SZ1 false 16 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3a0 = memcpy+0x3a0: 0035c883 *)
Definition W_memcpy_x3a0 : bv 32 := 0x0035c883.
Lemma F_memcpy_x3a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3a0)%Z) (bv 64)) : word) = Some W_memcpy_x3a0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3a0 : decode_any W_memcpy_x3a0 = Some (Load SZ1 false 17 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3a4 = memcpy+0x3a4:          *)
Definition W_memcpy_x3a4 : bv 32 := 0x00458593.
Lemma F_memcpy_x3a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3a4)%Z) (bv 64)) : word) = Some W_memcpy_x3a4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3a4 : decode_any W_memcpy_x3a4 = Some (OpImm ALU_ADD 11 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3a8 = memcpy+0x3a8:          *)
Definition W_memcpy_x3a8 : bv 32 := 0x00468293.
Lemma F_memcpy_x3a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3a8)%Z) (bv 64)) : word) = Some W_memcpy_x3a8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3a8 : decode_any W_memcpy_x3a8 = Some (OpImm ALU_ADD 5 13 4, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3ac = memcpy+0x3ac: 00e68023 *)
Definition W_memcpy_x3ac : bv 32 := 0x00e68023.
Lemma F_memcpy_x3ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3ac)%Z) (bv 64)) : word) = Some W_memcpy_x3ac.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3ac : decode_any W_memcpy_x3ac = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3b0 = memcpy+0x3b0: 00f680a3 *)
Definition W_memcpy_x3b0 : bv 32 := 0x00f680a3.
Lemma F_memcpy_x3b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3b0)%Z) (bv 64)) : word) = Some W_memcpy_x3b0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3b0 : decode_any W_memcpy_x3b0 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3b4 = memcpy+0x3b4:          *)
Definition W_memcpy_x3b4 : bv 32 := 0x01068123.
Lemma F_memcpy_x3b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3b4)%Z) (bv 64)) : word) = Some W_memcpy_x3b4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3b4 : decode_any W_memcpy_x3b4 = Some (Store SZ1 13 16 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3b8 = memcpy+0x3b8: 011681a3 *)
Definition W_memcpy_x3b8 : bv 32 := 0x011681a3.
Lemma F_memcpy_x3b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3b8)%Z) (bv 64)) : word) = Some W_memcpy_x3b8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3b8 : decode_any W_memcpy_x3b8 = Some (Store SZ1 13 17 3, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3bc = memcpy+0x3bc: 00028693 *)
Definition W_memcpy_x3bc : bv 32 := 0x00028693.
Lemma F_memcpy_x3bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3bc)%Z) (bv 64)) : word) = Some W_memcpy_x3bc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3bc : decode_any W_memcpy_x3bc = Some (OpImm ALU_ADD 13 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3c0 = memcpy+0x3c0:          *)
Definition W_memcpy_x3c0 : bv 32 := 0x00267713.
Lemma F_memcpy_x3c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3c0)%Z) (bv 64)) : word) = Some W_memcpy_x3c0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3c0 : decode_any W_memcpy_x3c0 = Some (OpImm ALU_AND 14 12 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3c4 = memcpy+0x3c4:          *)
Definition W_memcpy_x3c4 : bv 32 := 0x00071863.
Lemma F_memcpy_x3c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3c4)%Z) (bv 64)) : word) = Some W_memcpy_x3c4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3c4 : decode_any W_memcpy_x3c4 = Some (Branch BC_NE 14 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3c8 = memcpy+0x3c8:          *)
Definition W_memcpy_x3c8 : bv 32 := 0x00167613.
Lemma F_memcpy_x3c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3c8)%Z) (bv 64)) : word) = Some W_memcpy_x3c8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3c8 : decode_any W_memcpy_x3c8 = Some (OpImm ALU_AND 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3cc = memcpy+0x3cc:          *)
Definition W_memcpy_x3cc : bv 32 := 0x02061663.
Lemma F_memcpy_x3cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3cc)%Z) (bv 64)) : word) = Some W_memcpy_x3cc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3cc : decode_any W_memcpy_x3cc = Some (Branch BC_NE 12 0 44, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3d0 = memcpy+0x3d0: 00008067 *)
Definition W_memcpy_x3d0 : bv 32 := 0x00008067.
Lemma F_memcpy_x3d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3d0)%Z) (bv 64)) : word) = Some W_memcpy_x3d0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3d0 : decode_any W_memcpy_x3d0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3d4 = memcpy+0x3d4: 0005c703 *)
Definition W_memcpy_x3d4 : bv 32 := 0x0005c703.
Lemma F_memcpy_x3d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3d4)%Z) (bv 64)) : word) = Some W_memcpy_x3d4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3d4 : decode_any W_memcpy_x3d4 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3d8 = memcpy+0x3d8: 0015c783 *)
Definition W_memcpy_x3d8 : bv 32 := 0x0015c783.
Lemma F_memcpy_x3d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3d8)%Z) (bv 64)) : word) = Some W_memcpy_x3d8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3d8 : decode_any W_memcpy_x3d8 = Some (Load SZ1 false 15 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3dc = memcpy+0x3dc:          *)
Definition W_memcpy_x3dc : bv 32 := 0x00258593.
Lemma F_memcpy_x3dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3dc)%Z) (bv 64)) : word) = Some W_memcpy_x3dc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3dc : decode_any W_memcpy_x3dc = Some (OpImm ALU_ADD 11 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3e0 = memcpy+0x3e0:          *)
Definition W_memcpy_x3e0 : bv 32 := 0x00268813.
Lemma F_memcpy_x3e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3e0)%Z) (bv 64)) : word) = Some W_memcpy_x3e0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3e0 : decode_any W_memcpy_x3e0 = Some (OpImm ALU_ADD 16 13 2, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3e4 = memcpy+0x3e4: 00e68023 *)
Definition W_memcpy_x3e4 : bv 32 := 0x00e68023.
Lemma F_memcpy_x3e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3e4)%Z) (bv 64)) : word) = Some W_memcpy_x3e4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3e4 : decode_any W_memcpy_x3e4 = Some (Store SZ1 13 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3e8 = memcpy+0x3e8: 00f680a3 *)
Definition W_memcpy_x3e8 : bv 32 := 0x00f680a3.
Lemma F_memcpy_x3e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3e8)%Z) (bv 64)) : word) = Some W_memcpy_x3e8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3e8 : decode_any W_memcpy_x3e8 = Some (Store SZ1 13 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3ec = memcpy+0x3ec:          *)
Definition W_memcpy_x3ec : bv 32 := 0x00080693.
Lemma F_memcpy_x3ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3ec)%Z) (bv 64)) : word) = Some W_memcpy_x3ec.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3ec : decode_any W_memcpy_x3ec = Some (OpImm ALU_ADD 13 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3f0 = memcpy+0x3f0:          *)
Definition W_memcpy_x3f0 : bv 32 := 0x00167613.
Lemma F_memcpy_x3f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3f0)%Z) (bv 64)) : word) = Some W_memcpy_x3f0.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3f0 : decode_any W_memcpy_x3f0 = Some (OpImm ALU_AND 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3f4 = memcpy+0x3f4: fc060ee3 *)
Definition W_memcpy_x3f4 : bv 32 := 0xfc060ee3.
Lemma F_memcpy_x3f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3f4)%Z) (bv 64)) : word) = Some W_memcpy_x3f4.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3f4 : decode_any W_memcpy_x3f4 = Some (Branch BC_EQ 12 0 8156, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3f8 = memcpy+0x3f8: 0005c583 *)
Definition W_memcpy_x3f8 : bv 32 := 0x0005c583.
Lemma F_memcpy_x3f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3f8)%Z) (bv 64)) : word) = Some W_memcpy_x3f8.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3f8 : decode_any W_memcpy_x3f8 = Some (Load SZ1 false 11 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x3fc = memcpy+0x3fc: 00b68023 *)
Definition W_memcpy_x3fc : bv 32 := 0x00b68023.
Lemma F_memcpy_x3fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x3fc)%Z) (bv 64)) : word) = Some W_memcpy_x3fc.
Proof. vm_refl. Qed.
Lemma D_memcpy_x3fc : decode_any W_memcpy_x3fc = Some (Store SZ1 13 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_memcpy + 0x400 = memcpy+0x400: 00008067 *)
Definition W_memcpy_x400 : bv 32 := 0x00008067.
Lemma F_memcpy_x400 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_memcpy + 0x400)%Z) (bv 64)) : word) = Some W_memcpy_x400.
Proof. vm_refl. Qed.
Lemma D_memcpy_x400 : decode_any W_memcpy_x400 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

